use crate::ast::{
    CtorMeta, Declaration, DenseIdMap, ExprFacts, FamilyMeta, NameTable, Node, RecInfo, StructInfo,
    TermTag, SPINE_LIMIT,
};
use crate::bignat::BigNat;
use crate::error::{KResult, Verdict};
use crate::level::{LevelStore, LEVEL_ZERO};
use crate::name::NamePool;
use crate::tables::Memo64;
use crate::value::{Store, Tables, ValId};
use std::collections::{HashMap, HashSet};
use std::ops::Deref;
use std::sync::Arc;

pub const DECLARATION_FUEL: i64 = 400_000_000;
pub const ALPHA_ADAPTIVE_STEPS: i64 = 2_000_000;
pub const VALUE_RETENTION: usize = 30_000_000;
pub const PROBE_BUDGET: i64 = 16_384;
pub const CHEAP_PROBE_BUDGET: i64 = 1_024;

/// Constant head classification for O(1) WHNF dispatch without touching memo tables.
pub const HC_INERT: u8 = 0; // Axiom, Inductive, Theorem, Opaque, normal Ctor
pub const HC_DEF: u8 = 1; // Definition with body != 0 (not a native Nat op)
pub const HC_REC: u8 = 2; // Recursor, Quot.lift, Quot.ind
pub const HC_NAT_ZERO: u8 = 3; // Nat.zero
pub const HC_NAT_SUCC: u8 = 4; // Nat.succ
pub const HC_NAT_OP: u8 = 5; // Certified native binary Nat op (may also unfold)

#[derive(Clone, Copy, Debug)]
pub struct PendingDecl {
    pub seq: u32,
    pub kind: crate::decl::DeclKind,
    pub name_id: u32,
    pub params_start: u32,
    pub params_len: u32,
    pub params_id: u32,
    pub ty: u32,
    pub body: u32, // 0 for axiom
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum NatOp {
    Add = 1,
    Sub = 2,
    Mul = 3,
    Pow = 4,
    Div = 5,
    Mod = 6,
    Gcd = 7,
    Beq = 8,
    Ble = 9,
    Land = 10,
    Lor = 11,
    Xor = 12,
    ShiftLeft = 13,
    ShiftRight = 14,
}

#[derive(Clone, Debug)]
pub enum CachedNat {
    Small(u64),
    Big(BigNat),
}

#[derive(Clone, Copy, Debug)]
pub struct AlphaNodeEntry {
    pub shape: u32,
    pub slot_start: u32,
    pub slot_len: u16,
}

#[derive(Clone, Copy, Debug)]
pub struct AlphaResultSpan {
    pub start: u32,
    pub len: u16,
    pub val: ValId,
}

#[derive(Clone, Copy, Debug)]
pub struct AlphaShapeSpan {
    pub start: u32,
    pub len: u16,
}

/// Zero-allocation, SipHash-free alpha-equivalence memoization cache using flat arenas and
/// open-addressing `SpineSlot` hash tables with multiply-xorshift hashing.
pub struct AlphaCache {
    pub node_map: Memo64, // (node_id + 1) -> (entry_idx + 1)
    pub node_entries: Vec<AlphaNodeEntry>,
    pub slot_pool: Vec<u32>,

    pub shape_slots: Vec<crate::tables::SpineSlot>,
    pub shape_mask: usize,
    pub shape_count: usize,
    pub shape_spans: Vec<AlphaShapeSpan>, // 1-based (index 0 dummy)
    pub shape_keys: Vec<u32>,

    pub result_slots: Vec<crate::tables::SpineSlot>,
    pub result_mask: usize,
    pub result_count: usize,
    pub result_spans: Vec<AlphaResultSpan>, // 1-based (index 0 dummy)
    pub result_keys: Vec<u32>,

    pub key_stack: Vec<u32>,
    pub build_stack: Vec<(u32, bool)>,
    pub build_slots: Vec<u32>,
    pub build_key: Vec<u32>,
}

impl AlphaCache {
    pub fn new() -> Self {
        let s_cap = 1 << 10;
        let r_cap = 1 << 10;
        Self {
            node_map: Memo64::new(1 << 10),
            node_entries: Vec::new(),
            slot_pool: Vec::new(),
            shape_slots: vec![crate::tables::SpineSlot::default(); s_cap],
            shape_mask: s_cap - 1,
            shape_count: 0,
            shape_spans: vec![AlphaShapeSpan { start: 0, len: 0 }],
            shape_keys: Vec::new(),
            result_slots: vec![crate::tables::SpineSlot::default(); r_cap],
            result_mask: r_cap - 1,
            result_count: 0,
            result_spans: vec![AlphaResultSpan {
                start: 0,
                len: 0,
                val: 0,
            }],
            result_keys: Vec::new(),
            key_stack: Vec::with_capacity(256),
            build_stack: Vec::new(),
            build_slots: Vec::new(),
            build_key: Vec::new(),
        }
    }

    pub fn clear_results(&mut self) {
        if self.result_count == 0 {
            return;
        }
        self.result_slots.fill(crate::tables::SpineSlot::default());
        self.result_count = 0;
        self.result_spans.truncate(1);
        self.result_keys.clear();
        self.key_stack.clear();
    }

    #[inline]
    pub fn nodes_len(&self) -> usize {
        self.node_entries.len()
    }

    #[inline]
    pub fn results_len(&self) -> usize {
        self.result_count
    }
}

/// Compiled post-order DAG instruction for fast non-recursive derived-rule instantiation
/// (inspired by Grégoire & Leroy ICFP 2002 / Boespflug PADL 2010 compiled reduction).
#[derive(Clone, Copy, Debug)]
pub enum TemplateOp {
    Const {
        dst: u16,
        val: ValId,
    },
    Slot {
        dst: u16,
        slot: u16,
    },
    ConstApp {
        dst: u16,
        head: ValId,
        args_start: u32,
        args_len: u16,
    },
    Apply {
        dst: u16,
        head_reg: u16,
        args_start: u32,
        args_len: u16,
    },
    Proj {
        dst: u16,
        type_name: u32,
        field_idx: u32,
        src_reg: u16,
    },
    Binder {
        dst: u16,
        flags: u8,
        body: u32,
        dom_reg: u16,
        env_reg: u16,
        sub: u32,
    },
    Delayed {
        dst: u16,
        expr: u32,
        env_reg: u16,
        sub: u32,
    },
    ConstEnv {
        dst: u16,
        env: crate::value::EnvId,
    },
    PushEnv {
        dst: u16,
        tail_reg: u16,
        head_reg: u16,
    },
}

/// Symbolic hot-rule derivation structures (sound partial evaluation + decision-tree compilation).
#[derive(Clone, Copy, Debug)]
pub enum DeriveNode {
    /// Compiled leaf:
    /// - If `ops_len == 0 && direct != VAL_NONE`: closed constant value `direct`.
    /// - If `ops_len == 0 && direct == VAL_NONE && (out_reg & 0x8000) != 0`: direct slot `out_reg & 0x7fff`.
    /// - If `ops_len == 0 && direct == VAL_NONE && out_reg == 0`: unusable leaf.
    /// - If `ops_len > 0`: execute `ops[ops_start..ops_start+ops_len]`, return `vregs[out_reg]`.
    Leaf {
        direct: ValId,
        ops_start: u32,
        ops_len: u16,
        out_reg: u16,
        nvregs: u16,
        neregs: u16,
    },
    Split {
        slot: u16,
        branch_start: u32,
        branch_len: u16,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct DeriveBranch {
    pub ctor: u32,
    pub levels: u32,
    pub nargs: u16,
    pub node: u32, // index into DeriveTable.nodes
}

#[derive(Clone, Copy, Debug)]
pub struct DeriveRule {
    pub arity: u16,
    pub root: u32,
}

/// Encoded in `Memo64` value:
/// - `0`: unseen
/// - `1`: Never
/// - `2..=1023`: Count(v - 1)
/// - `>= 1024`: Rule(v - 1024)
pub const HOT_NEVER: u64 = 1;
pub const HOT_RULE_BASE: u64 = 1024;

pub struct DeriveTable {
    pub hot: Memo64,
    pub rules: Vec<DeriveRule>,
    pub nodes: Vec<DeriveNode>,
    pub branches: Vec<DeriveBranch>,
    pub ops: Vec<TemplateOp>,
    pub op_args: Vec<u16>,
    pub num_derived: u32,
    pub fires: u64,
}

impl DeriveTable {
    pub fn new() -> Self {
        Self {
            hot: Memo64::new(512),
            rules: Vec::new(),
            nodes: Vec::new(),
            branches: Vec::new(),
            ops: Vec::new(),
            op_args: Vec::new(),
            num_derived: 0,
            fires: 0,
        }
    }

    pub fn clear(&mut self) {
        self.hot.clear();
        self.rules.clear();
        self.nodes.clear();
        self.branches.clear();
        self.ops.clear();
        self.op_args.clear();
        self.num_derived = 0;
    }
}

/// Compact stored-hash open-addressing content interner for canonical `ExprId` slabs
/// (used only in Incremental mode; `None` in Cold Batch mode for zero Arena overhead).
pub struct ExprInterner {
    slots: Vec<crate::tables::SpineSlot>,
    mask: usize,
    count: usize,
}

impl ExprInterner {
    pub fn new(cap: usize) -> Self {
        let cap = cap.next_power_of_two().max(1 << 12);
        Self {
            slots: crate::tables::alloc_zeroed_vec(cap),
            mask: cap - 1,
            count: 0,
        }
    }

    #[inline(always)]
    fn hash_node(n: &Node) -> u32 {
        let mut h = ((n.tag as u64) << 32) ^ (n.a as u64);
        h = (h ^ ((n.b as u64).wrapping_mul(0x9e3779b97f4a7c15))).wrapping_mul(0x517cc1b727220a95);
        h = (h ^ ((n.c as u64).wrapping_mul(0xbf58476d1ce4e5b9))).wrapping_mul(0x94d049bb133111eb);
        (h ^ (h >> 32)) as u32
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let mask = new_cap - 1;
        let mut next: Vec<crate::tables::SpineSlot> = crate::tables::alloc_zeroed_vec(new_cap);
        for &s in &self.slots {
            if s.val == 0 {
                continue;
            }
            let mut idx = (s.tag as usize) & mask;
            while next[idx].val != 0 {
                idx = (idx + 1) & mask;
            }
            next[idx] = s;
        }
        self.slots = next;
        self.mask = mask;
    }

    /// Look up `(tag, a, b, c)` in `nodes`; returns `Ok(existing_id)` on hit or
    /// `Err((slot_idx, tag_hash))` on miss so caller inserts without a second probe.
    #[inline]
    pub fn find(&mut self, nodes: &[Node], n: &Node) -> Result<u32, (usize, u32)> {
        if (self.count + 1) * 3 >= self.slots.len() * 2 {
            self.grow();
        }
        let tag = Self::hash_node(n);
        let mask = self.mask;
        let mut idx = (tag as usize) & mask;
        loop {
            let s = unsafe { *self.slots.get_unchecked(idx) };
            if s.val == 0 {
                return Err((idx, tag));
            }
            if s.tag == tag {
                let existing = unsafe { *nodes.get_unchecked(s.val as usize) };
                if existing.tag == n.tag
                    && existing.a == n.a
                    && existing.b == n.b
                    && existing.c == n.c
                {
                    return Ok(s.val);
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    pub fn insert_at(&mut self, idx: usize, tag: u32, id: u32) {
        unsafe {
            *self.slots.get_unchecked_mut(idx) = crate::tables::SpineSlot { tag, val: id };
        }
        self.count += 1;
    }
}

/// Immutable-after-parse AST & declaration environment shared read-only across parallel workers.
pub struct SharedEnv {
    pub names: NamePool,

    // Flat 1-based AST storage (index 0 is dummy sentinel)
    pub nodes: Vec<Node>,
    pub fact_masks: Vec<u64>,
    pub deep_supports: HashMap<u32, u32>, // only populated for rare nodes with support >= 255
    pub literals: Vec<String>,            // 1-based (index 0 dummy)

    // Optional content-addressed interners (`None` in Cold Batch Core -> zero Arena overhead!)
    pub expr_intern: Option<ExprInterner>,
    pub lit_intern: Option<HashMap<String, u32>>,

    // Environment declarations (flat NameTable indexed by NamePool ID)
    pub decls: NameTable<Declaration>,
    pub head_class: Vec<u8>,
    pub recursors: NameTable<RecInfo>,
    pub structures: NameTable<StructInfo>,
    pub constructors: NameTable<CtorMeta>,
    pub families: NameTable<FamilyMeta>,
    pub unsafe_names: HashSet<u32>,

    // Certified primitives (0 = not yet declared/validated)
    pub nat_ty: u32,
    pub nat_seq: u32,
    pub nat_zero: u32,
    pub nat_succ: u32,
    pub bool_ty: u32,
    pub bool_false: u32,
    pub bool_true: u32,
    pub quot_ty: u32,
    pub quot_mk: u32,
    pub quot_lift: u32,
    pub quot_ind: u32,
    pub native_nat_ops: NameTable<NatOp>,
    pub ite_const: u32,
    pub ite_seq: u32,
    pub dec_is_true: u32,
    pub dec_is_false: u32,
}

impl SharedEnv {
    pub fn new() -> Self {
        let mut nodes = Vec::with_capacity(4096);
        nodes.push(Node::new(TermTag::Bound, 0, 0, 0)); // dummy 0
        let mut fact_masks = Vec::with_capacity(4096);
        fact_masks.push(0); // dummy 0
        let mut literals = Vec::with_capacity(256);
        literals.push(String::new());
        Self {
            names: NamePool::new(),
            nodes,
            fact_masks,
            deep_supports: HashMap::new(),
            literals,
            expr_intern: None,
            lit_intern: None,
            decls: NameTable::new(),
            head_class: Vec::with_capacity(4096),
            recursors: NameTable::new(),
            structures: NameTable::new(),
            constructors: NameTable::new(),
            families: NameTable::new(),
            unsafe_names: HashSet::new(),
            nat_ty: 0,
            nat_seq: u32::MAX,
            nat_zero: 0,
            nat_succ: 0,
            bool_ty: 0,
            bool_false: 0,
            bool_true: 0,
            quot_ty: 0,
            quot_mk: 0,
            quot_lift: 0,
            quot_ind: 0,
            native_nat_ops: NameTable::new(),
            ite_const: 0,
            ite_seq: u32::MAX,
            dec_is_true: 0,
            dec_is_false: 0,
        }
    }

    pub fn new_content_addressed() -> Self {
        let mut sh = Self::new();
        sh.expr_intern = Some(ExprInterner::new(1 << 14));
        sh.lit_intern = Some(HashMap::with_capacity(256));
        sh
    }

    /// Clear all declaration registrations and certified primitive handles while preserving
    /// immutable content-addressed `NamePool`, `Expr` slab, `LitPool`, and interners.
    pub fn clear_declarations(&mut self) {
        self.decls.clear();
        self.head_class.clear();
        self.recursors.clear();
        self.structures.clear();
        self.constructors.clear();
        self.families.clear();
        self.unsafe_names.clear();
        self.nat_ty = 0;
        self.nat_seq = u32::MAX;
        self.nat_zero = 0;
        self.nat_succ = 0;
        self.bool_ty = 0;
        self.bool_false = 0;
        self.bool_true = 0;
        self.quot_ty = 0;
        self.quot_mk = 0;
        self.quot_lift = 0;
        self.quot_ind = 0;
        self.native_nat_ops.clear();
        self.ite_const = 0;
        self.ite_seq = u32::MAX;
        self.dec_is_true = 0;
        self.dec_is_false = 0;
    }
}

impl Default for SharedEnv {
    fn default() -> Self {
        Self::new()
    }
}

/// Central Lean 4 kernel state (also serves as an isolated worker when checking in parallel).
pub struct Kernel {
    pub shared: Arc<SharedEnv>,
    pub levels: LevelStore,

    // Export ID -> internal ID mappings (used during Phase-1 parse)
    pub name_ids: DenseIdMap,
    pub exp_names: Vec<u32>, // export index -> NamePool ID (index 0 = anonymous = 0)
    pub level_ids: DenseIdMap,
    pub exp_levels: Vec<u32>, // export index -> LevelStore ID (index 0 = LEVEL_ZERO = 0)
    pub term_ids: DenseIdMap,
    pub exp_terms: Vec<u32>, // populated only in content-addressed Incremental mode (empty in Cold Batch!)

    pub nat_lit_cache: Vec<Option<CachedNat>>,
    pub string_ops: Option<[u32; 6]>, // [String, Char, List.nil, List.cons, Char.ofNat, String.ofList]
    pub deferred_decline: Option<String>,

    // Durable value store & memo tables
    pub store: Store,
    pub tables: Tables,

    // Isolated scratch store & tables for inductive/quotient validation
    pub scratch_store: Store,
    pub scratch_tables: Tables,

    // Reusable evaluation/inference stacks
    pub val_stack: Vec<ValId>,
    pub expr_stack: Vec<u32>,
    pub succ_stack: Vec<ValId>,
    /// Canonical binder key stack `pack_u64(dom, let_val_opt)` in lockstep with `self.depth`.
    /// Enables canonical `(type_id, let_val_opt_id, same_key_local_depth)` local identity.
    pub binder_keys: Vec<u64>,

    // Current declaration parameters & state
    pub cur_params_id: u32,
    pub cur_params: Vec<u32>,
    pub cur_seq: u32, // Only decls with `d.seq < cur_seq` are visible (u32::MAX in Phase 1 / -j 1)
    pub next_seq: u32, // Monotonic 1-based declaration sequence counter
    pub threads: usize,
    pub file_size: usize,
    pub pending_decls: Vec<PendingDecl>,
    pub pending_params: Vec<u32>,

    pub depth: u32,
    pub env_epoch: u32,
    pub decl_epoch: u32,
    pub fuel: i64,
    pub probe_fuel: i64, // < 0 when not inside a bounded probe
    pub probe_exhausted: bool,
    pub nomemo: bool,
    pub deriving: bool,
    pub alpha_on: bool,
    pub projection_retry: bool,
    pub same_fuel: u32,
    pub rec_depth: u32,

    // Auxiliary caches
    pub dep_windows: HashMap<(u32, u32), u64>,
    pub typeformers: Memo64, // (name << 32 | count) -> 1
    pub alpha: AlphaCache,
    pub derive: DeriveTable,
    pub ite_active: u32,

    // Scratch param buffer for fast declaration parsing
    pub param_buf: Vec<u32>,
    pub decl_count: u64,
    pub is_scratch: bool,
    pub widened: bool,
    pub retention_limit: usize,
}

impl Deref for Kernel {
    type Target = SharedEnv;
    #[inline(always)]
    fn deref(&self) -> &SharedEnv {
        &self.shared
    }
}

impl Kernel {
    pub fn new(threads: usize) -> Self {
        Self::with_shared(Arc::new(SharedEnv::new()), threads)
    }

    /// Create a kernel with content-addressed `Expr` & literal interning enabled
    /// (used by the Persistent Incremental Layer outside the TCB).
    pub fn new_content_addressed(threads: usize) -> Self {
        Self::with_shared(Arc::new(SharedEnv::new_content_addressed()), threads)
    }

    fn with_shared(shared: Arc<SharedEnv>, threads: usize) -> Self {
        let mut name_ids = DenseIdMap::new();
        name_ids.register(0, 0);
        let mut level_ids = DenseIdMap::new();
        level_ids.register(0, 0);
        let mut nat_lit_cache = Vec::with_capacity(256);
        nat_lit_cache.push(None);

        Self {
            shared,
            levels: LevelStore::new(),
            name_ids,
            exp_names: vec![0],
            level_ids,
            exp_levels: vec![LEVEL_ZERO],
            term_ids: DenseIdMap::new(),
            exp_terms: Vec::new(),
            nat_lit_cache,
            string_ops: None,
            deferred_decline: None,
            store: Store::new(1 << 12),
            tables: Tables::new(true),
            scratch_store: Store::new(1 << 9),
            scratch_tables: Tables::new(false),
            val_stack: Vec::with_capacity(1024),
            expr_stack: Vec::with_capacity(1024),
            succ_stack: Vec::with_capacity(256),
            binder_keys: Vec::with_capacity(64),
            cur_params_id: 0,
            cur_params: Vec::new(),
            cur_seq: u32::MAX,
            next_seq: 1,
            threads: threads.max(1),
            file_size: 0,
            pending_decls: Vec::new(),
            pending_params: Vec::new(),
            depth: 0,
            env_epoch: 1,
            decl_epoch: 1,
            fuel: ALPHA_ADAPTIVE_STEPS,
            probe_fuel: -1,
            probe_exhausted: false,
            nomemo: false,
            deriving: false,
            alpha_on: false,
            projection_retry: false,
            same_fuel: 512,
            rec_depth: 0,
            dep_windows: HashMap::new(),
            typeformers: Memo64::new(1 << 10),
            alpha: AlphaCache::new(),
            derive: DeriveTable::new(),
            ite_active: 0,
            param_buf: Vec::with_capacity(16),
            decl_count: 0,
            is_scratch: false,
            widened: false,
            retention_limit: VALUE_RETENTION,
        }
    }

    /// Reset per-export integer ID maps for a fresh `ReloadDiff` stream while preserving
    /// immutable content-addressed `NamePool`, `LevelStore`, `ExprInterner`, and `LitPool` slabs.
    pub fn reset_export_maps(&mut self) {
        self.name_ids = DenseIdMap::new();
        self.name_ids.register(0, 0);
        self.exp_names.clear();
        self.exp_names.push(0);
        self.level_ids = DenseIdMap::new();
        self.level_ids.register(0, 0);
        self.exp_levels.clear();
        self.exp_levels.push(LEVEL_ZERO);
        self.term_ids = DenseIdMap::new();
        self.exp_terms.clear();
    }

    /// Create an isolated Phase-2 verification worker sharing the read-only `SharedEnv`.
    pub fn spawn_worker(shared: Arc<SharedEnv>, levels: LevelStore, size_hint: usize) -> Self {
        let lit_len = shared.literals.len();
        let mut w = Self {
            shared,
            levels,
            name_ids: DenseIdMap::new(),
            exp_names: Vec::new(),
            level_ids: DenseIdMap::new(),
            exp_levels: Vec::new(),
            term_ids: DenseIdMap::new(),
            exp_terms: Vec::new(),
            nat_lit_cache: vec![None; lit_len],
            string_ops: None,
            deferred_decline: None,
            store: Store::new(1 << 12),
            tables: Tables::new(true),
            scratch_store: Store::new(16),
            scratch_tables: Tables::new(false),
            val_stack: Vec::with_capacity(1024),
            expr_stack: Vec::with_capacity(1024),
            succ_stack: Vec::with_capacity(256),
            binder_keys: Vec::with_capacity(64),
            cur_params_id: 0,
            cur_params: Vec::new(),
            cur_seq: u32::MAX,
            next_seq: 1,
            threads: 1,
            file_size: size_hint,
            pending_decls: Vec::new(),
            pending_params: Vec::new(),
            depth: 0,
            env_epoch: 1,
            decl_epoch: 1,
            fuel: ALPHA_ADAPTIVE_STEPS,
            probe_fuel: -1,
            probe_exhausted: false,
            nomemo: false,
            deriving: false,
            alpha_on: false,
            projection_retry: false,
            same_fuel: 512,
            rec_depth: 0,
            dep_windows: HashMap::new(),
            typeformers: Memo64::new(1 << 10),
            alpha: AlphaCache::new(),
            derive: DeriveTable::new(),
            ite_active: 0,
            param_buf: Vec::new(),
            decl_count: 0,
            is_scratch: false,
            widened: false,
            retention_limit: VALUE_RETENTION,
        };
        w.reserve_worker_tables(size_hint, true);
        w
    }

    /// Mutable access to `SharedEnv` during single-threaded Phase-1 parsing/registration.
    #[inline(always)]
    pub fn shared_mut(&mut self) -> &mut SharedEnv {
        debug_assert_eq!(Arc::strong_count(&self.shared), 1);
        unsafe { &mut *(Arc::as_ptr(&self.shared) as *mut SharedEnv) }
    }

    #[inline(always)]
    pub fn alloc_seq(&mut self) -> u32 {
        let s = self.next_seq;
        self.next_seq = s + 1;
        s
    }

    #[inline(always)]
    pub fn get_decl(&self, name: u32) -> Option<Declaration> {
        let d = *self.decls.get(name)?;
        if d.seq < self.cur_seq {
            Some(d)
        } else {
            None
        }
    }

    pub fn free_phase1_maps(&mut self) {
        self.name_ids = DenseIdMap::new();
        self.exp_names = Vec::new();
        self.level_ids = DenseIdMap::new();
        self.exp_levels = Vec::new();
        self.term_ids = DenseIdMap::new();
    }

    pub fn reserve_worker_tables(&mut self, size_hint: usize, parallel: bool) {
        if parallel {
            let ret = std::env::var("HYPERLEAN_WORKER_RETENTION")
                .ok()
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(800_000);
            self.retention_limit = ret;
            if size_hint >= (256 << 10) {
                let v_hint = (ret / 2).clamp(1 << 12, 1 << 21);
                self.store.reserve_vals(v_hint);
                self.store.envs.reserve(v_hint);
                self.store.args.reserve(v_hint * 2);
                if self.tables.reserve_for_worker(ret) {
                    self.widened = true;
                }
            }
            return;
        }
        if size_hint >= (64 << 10) {
            let v_hint = (size_hint / 52).clamp(1 << 12, 1 << 24);
            self.store.reserve_vals(v_hint);
            self.store.envs.reserve(v_hint);
            self.store.args.reserve(v_hint * 2);
        }
        if self.tables.reserve_for_file_size(size_hint) {
            self.widened = true;
        }
    }

    pub fn reserve_for_file_size(&mut self, size: usize) {
        self.file_size = size;
        let hint = (size / 52).clamp(1024, 1 << 27);
        {
            let sh = self.shared_mut();
            sh.nodes.reserve(hint);
            sh.fact_masks.reserve(hint);
        }
        let n_hint = (size / 512).clamp(1024, 1 << 23);
        self.exp_names.reserve(n_hint);
        if self.threads == 1 {
            self.reserve_worker_tables(size, false);
        } else {
            self.pending_decls.reserve((size / 4096).clamp(64, 1 << 20));
        }
    }

    #[inline(always)]
    pub fn node(&self, id: u32) -> Node {
        unsafe { *self.nodes.get_unchecked(id as usize) }
    }

    #[inline(always)]
    pub fn fact_mask(&self, id: u32) -> u64 {
        unsafe { *self.fact_masks.get_unchecked(id as usize) }
    }

    #[inline(always)]
    pub fn fact_support(&self, id: u32) -> u32 {
        let s = self.node(id).support_sat;
        if s < u8::MAX {
            s as u32
        } else {
            self.deep_support_cold(id)
        }
    }

    #[cold]
    #[inline(never)]
    pub fn deep_support_cold(&self, id: u32) -> u32 {
        self.deep_supports
            .get(&id)
            .copied()
            .unwrap_or(u8::MAX as u32)
    }

    #[inline(always)]
    pub fn fact(&self, id: u32) -> ExprFacts {
        let n = self.node(id);
        let support = if n.support_sat < u8::MAX {
            n.support_sat as u32
        } else {
            self.deep_support_cold(id)
        };
        ExprFacts {
            mask: self.fact_mask(id),
            support,
            level_dep: n.is_level_dep(),
        }
    }

    #[inline(always)]
    pub fn lookup_exp_name(&self, raw: u32) -> KResult<u32> {
        match self.name_ids.lookup(raw) {
            Some(idx) => Ok(unsafe { *self.exp_names.get_unchecked(idx as usize) }),
            None => Err(Verdict::reject(format!("unknown name export ID {raw}"))),
        }
    }

    #[inline(always)]
    pub fn lookup_exp_level(&self, raw: u32) -> KResult<u32> {
        match self.level_ids.lookup(raw) {
            Some(idx) => Ok(unsafe { *self.exp_levels.get_unchecked(idx as usize) }),
            None => Err(Verdict::reject(format!("unknown level export ID {raw}"))),
        }
    }

    #[inline(always)]
    pub fn lookup_exp_term(&self, raw: u32) -> KResult<u32> {
        match self.term_ids.lookup(raw) {
            Some(idx) => {
                if self.exp_terms.is_empty() {
                    Ok(idx + 1) // 1-based NodeId (Cold Batch zero-overhead path)
                } else {
                    Ok(unsafe { *self.exp_terms.get_unchecked(idx as usize) })
                }
            }
            None => Err(Verdict::reject(format!("unknown expr export ID {raw}"))),
        }
    }

    /// Intern a `NatLit` or `StrLit` payload (deduplicated when `lit_intern` is enabled).
    #[inline]
    pub fn intern_literal(&mut self, s: String) -> u32 {
        if self.lit_intern.is_some() {
            return self.intern_literal_dedup(s);
        }
        let idx = self.literals.len() as u32;
        self.shared_mut().literals.push(s);
        self.nat_lit_cache.push(None);
        idx
    }

    #[cold]
    #[inline(never)]
    fn intern_literal_dedup(&mut self, s: String) -> u32 {
        let sh = self.shared_mut();
        if let Some(map) = sh.lit_intern.as_mut() {
            if let Some(&id) = map.get(&s) {
                return id;
            }
            let idx = sh.literals.len() as u32;
            map.insert(s.clone(), idx);
            sh.literals.push(s);
            self.nat_lit_cache.push(None);
            idx
        } else {
            let idx = sh.literals.len() as u32;
            sh.literals.push(s);
            self.nat_lit_cache.push(None);
            idx
        }
    }

    #[inline(always)]
    pub fn register_exp_name(&mut self, raw: u32, name_id: u32) -> KResult<()> {
        let idx = self.exp_names.len() as u32;
        if !self.name_ids.register(raw, idx) {
            return Err(Verdict::reject(format!("duplicate name export ID {raw}")));
        }
        self.exp_names.push(name_id);
        Ok(())
    }

    #[inline(always)]
    pub fn register_exp_level(&mut self, raw: u32, level_id: u32) -> KResult<()> {
        let idx = self.exp_levels.len() as u32;
        if !self.level_ids.register(raw, idx) {
            return Err(Verdict::reject(format!("duplicate level export ID {raw}")));
        }
        self.exp_levels.push(level_id);
        Ok(())
    }

    #[inline(always)]
    pub fn head_class(&self, name: u32) -> u8 {
        let idx = name as usize;
        if idx < self.head_class.len() {
            unsafe { *self.head_class.get_unchecked(idx) }
        } else {
            HC_INERT
        }
    }

    #[inline]
    pub fn set_head_class(&mut self, name: u32, cls: u8) {
        let sh = self.shared_mut();
        let idx = name as usize;
        if idx >= sh.head_class.len() {
            sh.head_class.resize(idx + 1, HC_INERT);
        }
        sh.head_class[idx] = cls;
    }

    #[inline(always)]
    fn push_node_pair(&mut self, node: Node, mask: u64) -> u32 {
        let sh = self.shared_mut();
        let len = sh.nodes.len();
        if len == sh.nodes.capacity() || len == sh.fact_masks.capacity() {
            Self::grow_node_pair(sh);
        }
        unsafe {
            *sh.nodes.as_mut_ptr().add(len) = node;
            sh.nodes.set_len(len + 1);
            *sh.fact_masks.as_mut_ptr().add(len) = mask;
            sh.fact_masks.set_len(len + 1);
        }
        len as u32
    }

    #[cold]
    #[inline(never)]
    fn record_deep_support(&mut self, id: u32, sup: u32) {
        self.shared_mut().deep_supports.insert(id, sup);
    }

    #[cold]
    #[inline(never)]
    fn grow_node_pair(sh: &mut SharedEnv) {
        let new_cap = (sh.nodes.capacity().max(sh.fact_masks.capacity()) * 2).max(4096);
        let len = sh.nodes.len();
        sh.nodes.reserve(new_cap - len);
        sh.fact_masks.reserve(new_cap - len);
    }

    #[cold]
    #[inline(never)]
    fn register_interned_node(
        &mut self,
        raw: u32,
        node: Node,
        mask: u64,
        deep_sup: u32,
    ) -> KResult<()> {
        let exp_idx = self.exp_terms.len() as u32;
        if !self.term_ids.register(raw, exp_idx) {
            return Err(Verdict::reject(format!("duplicate expr export ID {raw}")));
        }
        let sh = self.shared_mut();
        let interner = sh.expr_intern.as_mut().expect("expr_intern active");
        let canon_id = match interner.find(&sh.nodes, &node) {
            Ok(existing) => existing,
            Err((slot, tag)) => {
                let len = sh.nodes.len();
                if len == sh.nodes.capacity() || len == sh.fact_masks.capacity() {
                    Self::grow_node_pair(sh);
                }
                unsafe {
                    *sh.nodes.as_mut_ptr().add(len) = node;
                    sh.nodes.set_len(len + 1);
                    *sh.fact_masks.as_mut_ptr().add(len) = mask;
                    sh.fact_masks.set_len(len + 1);
                }
                let id = len as u32;
                sh.expr_intern
                    .as_mut()
                    .expect("expr_intern active")
                    .insert_at(slot, tag, id);
                if node.support_sat == u8::MAX {
                    sh.deep_supports.insert(id, deep_sup);
                }
                id
            }
        };
        self.exp_terms.push(canon_id);
        Ok(())
    }

    /// Add an App node directly (hottest path during NDJSON import!).
    #[inline(always)]
    pub fn add_app_node(&mut self, raw: u32, fn_id: u32, arg_id: u32) -> KResult<()> {
        let arg_node = self.node(arg_id);
        let bound = if arg_node.tag == TermTag::Bound {
            arg_node.a + 1
        } else {
            0
        };
        let fn_node = self.node(fn_id);
        if fn_node.tag == TermTag::App && fn_node.uses < 2 {
            unsafe {
                self.shared_mut()
                    .nodes
                    .get_unchecked_mut(fn_id as usize)
                    .uses = fn_node.uses + 1;
            }
        }
        let prefix = fn_node.short_spine_len();
        let slen = (prefix + 1).min(SPINE_LIMIT);
        let mask = self.fact_mask(fn_id) | self.fact_mask(arg_id);
        let support_sat = fn_node.support_sat.max(arg_node.support_sat);
        let level_flag = (fn_node.flags | arg_node.flags) & crate::ast::FLAG_LEVELDEP;
        let flags = (slen << 3)
            | level_flag
            | (if support_sat == 0 {
                crate::ast::FLAG_CLOSED
            } else {
                0
            })
            | (if (mask & 1) != 0 {
                crate::ast::FLAG_READSZERO
            } else {
                0
            });
        let node = Node {
            tag: TermTag::App,
            flags,
            uses: 0,
            support_sat,
            a: fn_id,
            b: arg_id,
            c: bound,
        };
        if self.expr_intern.is_some() {
            let deep = if support_sat == u8::MAX {
                self.fact_support(fn_id).max(self.fact_support(arg_id))
            } else {
                0
            };
            return self.register_interned_node(raw, node, mask, deep);
        }
        let idx = (self.nodes.len() - 1) as u32;
        if !self.term_ids.register(raw, idx) {
            return Err(Verdict::reject(format!("duplicate expr export ID {raw}")));
        }
        let id = self.push_node_pair(node, mask);
        if support_sat == u8::MAX {
            let deep = self.fact_support(fn_id).max(self.fact_support(arg_id));
            self.record_deep_support(id, deep);
        }
        Ok(())
    }

    #[inline]
    pub fn add_node(&mut self, raw: u32, mut node: Node) -> KResult<()> {
        let facts = match node.tag {
            TermTag::App => return self.add_app_node(raw, node.a, node.b),
            TermTag::Lam | TermTag::Pi => {
                let df = self.fact(node.a);
                let bf = self.fact(node.b);
                ExprFacts {
                    mask: df.mask | bf.under_binder(),
                    support: df.support.max(bf.support.saturating_sub(1)),
                    level_dep: df.level_dep | bf.level_dep,
                }
            }
            TermTag::Let => {
                let tf = self.fact(node.a);
                let vf = self.fact(node.b);
                let bf = self.fact(node.c);
                ExprFacts {
                    mask: tf.mask | vf.mask | bf.under_binder(),
                    support: tf.support.max(vf.support).max(bf.support.saturating_sub(1)),
                    level_dep: tf.level_dep | vf.level_dep | bf.level_dep,
                }
            }
            TermTag::Bound => {
                let idx = node.a;
                ExprFacts {
                    mask: if idx < 64 { 1u64 << idx } else { 0 },
                    support: idx + 1,
                    level_dep: false,
                }
            }
            TermTag::Sort => ExprFacts {
                mask: 0,
                support: 0,
                level_dep: self.levels.has_param(node.a),
            },
            TermTag::Const => ExprFacts {
                mask: 0,
                support: 0,
                level_dep: self.levels.list_has_param(node.b),
            },
            TermTag::Proj => self.fact(node.c),
            TermTag::Annot => self.fact(node.a),
            TermTag::NatLit | TermTag::StrLit => ExprFacts::default(),
        };
        node.flags |= facts.to_flags();
        node.support_sat = facts.support.min(u8::MAX as u32) as u8;
        if self.expr_intern.is_some() {
            return self.register_interned_node(raw, node, facts.mask, facts.support);
        }
        let idx = (self.nodes.len() - 1) as u32;
        if !self.term_ids.register(raw, idx) {
            return Err(Verdict::reject(format!("duplicate expr export ID {raw}")));
        }
        let id = self.push_node_pair(node, facts.mask);
        if node.support_sat == u8::MAX {
            self.record_deep_support(id, facts.support);
        }
        Ok(())
    }

    #[inline(always)]
    pub fn tick(&mut self) -> KResult<()> {
        self.fuel -= 1;
        if self.fuel <= 0 {
            self.out_of_fuel()?;
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn out_of_fuel(&mut self) -> KResult<()> {
        if self.probe_fuel >= 0 {
            self.probe_exhausted = true;
            return Err(Verdict::decline("__probe__"));
        }
        if !self.alpha_on {
            self.alpha_on = true;
            if self.ite_const != 0 && self.ite_seq < self.cur_seq {
                self.ite_active = self.ite_const;
            }
            self.fuel = DECLARATION_FUEL - ALPHA_ADAPTIVE_STEPS;
            return Ok(());
        }
        Err(Verdict::decline("conversion step limit"))
    }

    #[inline(always)]
    pub fn is_taken(&self, name_id: u32) -> bool {
        self.decls.contains(name_id)
            || (!self.unsafe_names.is_empty() && self.unsafe_names.contains(&name_id))
    }

    pub fn reset_durable_values(&mut self) {
        self.tables.clear();
        self.store.clear();
        self.alpha.clear_results();
        self.derive.clear();
    }

    /// Advance per-declaration negative `is_def_eq` epoch in O(1) without zeroing hash tables.
    #[inline(always)]
    pub fn advance_decl_epoch(&mut self) {
        let next = self.decl_epoch.wrapping_add(1);
        if next == 0 {
            self.tables.verdicts.clear();
            self.tables.failures.clear();
            self.decl_epoch = 1;
        } else {
            self.decl_epoch = next;
        }
    }

    /// Bump `env_epoch` and completely flush all ephemeral `Whnf`/`DefEq`/`Type`/`Derive` caches
    /// (called by the Incremental Layer whenever any `Def`, `Inductive`, `Quot`, or signature changes).
    pub fn flush_ephemeral_caches(&mut self) {
        self.env_epoch = self.env_epoch.wrapping_add(1).max(1);
        self.decl_epoch = 1;
        self.reset_durable_values();
        self.string_ops = None;
        self.typeformers.clear();
        self.dep_windows.clear();
    }

    /// Execute closure inside isolated scratch store & tables (for inductive/quotient checking).
    pub fn with_scratch<R>(&mut self, f: impl FnOnce(&mut Self) -> KResult<R>) -> KResult<R> {
        std::mem::swap(&mut self.store, &mut self.scratch_store);
        std::mem::swap(&mut self.tables, &mut self.scratch_tables);
        let prev_scratch = self.is_scratch;
        let prev_deriving = self.deriving;
        self.is_scratch = true;
        self.deriving = true; // disable rule derivation in scratch store
        let res = f(self);
        self.is_scratch = prev_scratch;
        self.deriving = prev_deriving;
        self.tables.recycle();
        self.store.clear();
        std::mem::swap(&mut self.store, &mut self.scratch_store);
        std::mem::swap(&mut self.tables, &mut self.scratch_tables);
        res
    }

    pub fn format_stats(&self) -> String {
        format!(
            "stats: decls={} threads={} nodes={} vals={} envs={} args={} bignats={} spines={}/{} evals={}/{} checked={}/{} verdicts={}/{} closures={}/{} alpha_n={} alpha_r={} derived={} fires={} vstack_cap={}",
            self.decl_count,
            self.threads,
            self.nodes.len(),
            self.store.recs.len(),
            self.store.envs.len(),
            self.store.args.len(),
            self.store.bignats.len(),
            self.tables.spines.count,
            self.tables.spines.slots.len(),
            self.tables.evals.count,
            self.tables.evals.entries.len(),
            self.tables.checked.count,
            self.tables.checked.entries.len(),
            self.tables.verdicts.count,
            self.tables.verdicts.entries.len(),
            self.tables.closures.count,
            self.tables.closures.slots.len(),
            self.alpha.nodes_len(),
            self.alpha.results_len(),
            self.derive.num_derived,
            self.derive.fires,
            self.val_stack.capacity(),
        )
    }
}

/// Helper to make a `ScopeWindow` key from two u32s.
#[inline(always)]
pub fn pack_u64(a: u32, b: u32) -> u64 {
    ((a as u64) << 32) | (b as u64)
}

#[inline(always)]
pub fn ordered_pair(a: u32, b: u32) -> u64 {
    if a <= b {
        pack_u64(a, b)
    } else {
        pack_u64(b, a)
    }
}
