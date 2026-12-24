use crate::ast::{
    CtorMeta, Declaration, DenseIdMap, ExprFacts, FamilyMeta, IndexedNameTable, NameTable, Node,
    RecInfo, StructInfo, TermTag, SPINE_LIMIT,
};
use crate::bignat::BigNat;
use crate::error::{unlikely, ErrToken, FResult, KResult, Verdict};
use crate::level::{LevelStore, LEVEL_ZERO};
use crate::name::NamePool;
use crate::tables::Memo64;
use crate::value::{Store, Tables, ValId};
use std::collections::{HashMap, HashSet};
use std::ops::Deref;
use std::sync::Arc;

pub const DECLARATION_FUEL: i64 = 400_000_000;
pub const ALPHA_ADAPTIVE_STEPS: i64 = 2_000_000;
pub const VALUE_RETENTION: usize = 8_000_000;
pub const PROBE_BUDGET: i64 = 16_384;
pub const CHEAP_PROBE_BUDGET: i64 = 1_024;

/// Cached check for `HYPERLEAN_STATS` env var (zero syscall overhead on hot paths).
#[inline(always)]
pub fn stats_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("HYPERLEAN_STATS").is_some())
}

/// Constant head classification for O(1) WHNF dispatch without touching memo tables.
pub const HC_INERT: u8 = 0; // Axiom, Inductive, Theorem, Opaque, normal Ctor
pub const HC_DEF: u8 = 1; // Definition with body != 0 (not a native Nat op)
pub const HC_REC: u8 = 2; // Recursor, Quot.lift, Quot.ind
pub const HC_NAT_ZERO: u8 = 3; // Nat.zero
pub const HC_NAT_SUCC: u8 = 4; // Nat.succ
pub const HC_NAT_OP: u8 = 5; // Certified native binary Nat op (may also unfold)

/// Static sort stratification tag (high 2 bits = kind, low 6 bits = Pi arity `k <= 63`).
/// Enables O(1) `is_prop` and `definitely_non_proof` without walking `d.ty` or calling `value_type`.
pub const SC_UNKNOWN: u8 = 0;
pub const SC_SORT_PROP: u8 = 0x40; // d.ty = Pi^k -> Sort(0)
pub const SC_SORT_NONPROP: u8 = 0x80; // d.ty = Pi^k -> Sort(u) with u definitely nonzero
pub const SC_TERM_NONPROP: u8 = 0xC0; // d.ty = Pi^k -> App^m(Const(tc), ..) with tc : SC_SORT_NONPROP|m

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
    ByteArraySize = 15,
    ByteArrayGetAsNat = 16,
}

/// Heap stack frame for iterative O(1)-C-stack evaluation of deeply nested `Nat` binary op trees.
#[derive(Clone, Copy, Debug)]
pub struct NatOpFrame {
    pub node: ValId,
    pub lhs_val: ValId,
    pub rhs: ValId,
    pub op: NatOp,
    pub alias_start: u32,
}

/// Heap stack frame for iterative O(1)-C-stack projection chains with alias preservation.
#[derive(Clone, Copy, Debug)]
pub struct ProjFrame {
    pub proj: ValId,
    pub alias_start: u32,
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
    pub probes: u32,
    pub hits: u32,
    pub disabled: bool,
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
            probes: 0,
            hits: 0,
            disabled: false,
        }
    }

    #[inline(always)]
    pub fn reset_probe_stats(&mut self) {
        self.probes = 0;
        self.hits = 0;
        self.disabled = false;
    }

    pub fn clear_results(&mut self) {
        self.reset_probe_stats();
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
        dst: u8,
        val: ValId,
    },
    Slot {
        dst: u8,
        slot: u8,
    },
    ConstApp {
        dst: u8,
        args_len: u16,
        head: ValId,
        args_start: u32,
    },
    Apply {
        dst: u8,
        head_reg: u8,
        args_len: u16,
        args_start: u32,
    },
    Proj {
        dst: u8,
        src_reg: u8,
        type_name: u32,
        field_idx: u32,
    },
    Binder {
        dst: u8,
        flags: u8,
        dom_reg: u8,
        env_reg: u8,
        body: u32,
        sub: u32,
    },
    Delayed {
        dst: u8,
        env_reg: u8,
        expr: u32,
        sub: u32,
    },
    ConstEnv {
        dst: u8,
        env: crate::value::EnvId,
    },
    PushEnv {
        dst: u8,
        tail_reg: u8,
        head_reg: u8,
    },
}

const _: () = assert!(std::mem::size_of::<TemplateOp>() <= 16);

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
    pub self_head: ValId,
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
    pub op_args: Vec<u8>,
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
    pub byte_literals: Vec<Vec<u8>>,      // 1-based (index 0 dummy)
    pub export_version: (u32, u32),       // (3, 1) or (3, 2)

    // Optional content-addressed interners (`None` in Cold Batch Core -> zero Arena overhead!)
    pub expr_intern: Option<ExprInterner>,
    pub lit_intern: Option<HashMap<String, u32>>,
    pub byte_lit_intern: Option<HashMap<Vec<u8>, u32>>,

    // Environment declarations (flat NameTable for hot decls; compact IndexedNameTable for sparse inductive meta)
    pub decls: NameTable<Declaration>,
    pub head_class: Vec<u8>,
    pub sort_class: Vec<u8>,
    pub recursors: IndexedNameTable<RecInfo>,
    pub structures: IndexedNameTable<StructInfo>,
    pub constructors: IndexedNameTable<CtorMeta>,
    pub families: IndexedNameTable<FamilyMeta>,
    pub unsafe_names: HashSet<u32>,

    // Certified primitives (0 = not yet declared/validated)
    pub nat_ty: u32,
    pub nat_seq: u32,
    pub nat_zero: u32,
    pub nat_succ: u32,
    pub bool_ty: u32,
    pub bool_false: u32,
    pub bool_true: u32,
    pub string_ty: u32,
    pub string_seq: u32,
    pub byte_array_ty: u32,
    pub byte_array_seq: u32,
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
        let mut byte_literals = Vec::with_capacity(64);
        byte_literals.push(Vec::new());
        Self {
            names: NamePool::new(),
            nodes,
            fact_masks,
            deep_supports: HashMap::new(),
            literals,
            byte_literals,
            export_version: (3, 1),
            expr_intern: None,
            lit_intern: None,
            byte_lit_intern: None,
            decls: NameTable::new(),
            head_class: Vec::with_capacity(4096),
            sort_class: Vec::with_capacity(4096),
            recursors: IndexedNameTable::new(),
            structures: IndexedNameTable::new(),
            constructors: IndexedNameTable::new(),
            families: IndexedNameTable::new(),
            unsafe_names: HashSet::new(),
            nat_ty: 0,
            nat_seq: u32::MAX,
            nat_zero: 0,
            nat_succ: 0,
            bool_ty: 0,
            bool_false: 0,
            bool_true: 0,
            string_ty: 0,
            string_seq: u32::MAX,
            byte_array_ty: 0,
            byte_array_seq: u32::MAX,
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
        sh.byte_lit_intern = Some(HashMap::with_capacity(64));
        sh
    }

    /// Clear all declaration registrations and certified primitive handles while preserving
    /// immutable content-addressed `NamePool`, `Expr` slab, `LitPool`, and interners.
    pub fn clear_declarations(&mut self) {
        self.decls.clear();
        self.head_class.clear();
        self.sort_class.clear();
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
        self.string_ty = 0;
        self.string_seq = u32::MAX;
        self.byte_array_ty = 0;
        self.byte_array_seq = u32::MAX;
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
/// Hot scalars and core pointers are packed in the first two cache lines (`#[repr(C)]`) for
/// compact `disp8` x86-64 addressing; large cold subsystems live behind `Box` at the tail.
#[repr(C)]
pub struct Kernel {
    // Hot execution state (first cache line: offsets 0..64)
    pub fuel: i64,
    pub probe_fuel: i64, // < 0 when not inside a bounded probe
    pub depth: u32,
    pub cur_seq: u32, // Only decls with `d.seq < cur_seq` are visible (u32::MAX in Phase 1 / -j 1)
    pub decl_epoch: u32,
    pub neg_verdict_epoch: u32,
    pub fail_epoch: u32,
    pub env_epoch: u32,
    pub rec_depth: u32,
    pub same_fuel: u32,
    pub ite_active: u32,
    pub cur_params_id: u32,
    pub next_seq: u32, // Monotonic 1-based declaration sequence counter
    pub nomemo: bool,
    pub no_proof_irrel: bool,
    pub deriving: bool,
    pub alpha_on: bool,
    pub probe_exhausted: bool,
    pub projection_retry: bool,
    pub is_scratch: bool,
    pub widened: bool,
    pub defer_decls: bool,

    // Hot environment, stacks, value store & memo tables
    pub shared: Arc<SharedEnv>,
    pub val_stack: Vec<ValId>,
    pub expr_stack: Vec<u32>,
    pub store: Store,
    pub tables: Tables,
    pub levels: LevelStore,

    pub succ_stack: Vec<ValId>,
    pub nat_stack: Vec<NatOpFrame>,
    pub nat_aliases: Vec<ValId>,
    pub proj_stack: Vec<ProjFrame>,
    pub proj_aliases: Vec<ValId>,
    /// Thread OS stack bottom + headroom margin for graceful `Verdict::decline` before guard page.
    pub stack_limit: usize,
    /// Canonical binder key stack `pack_u64(dom, let_val_opt)` in lockstep with `self.depth`.
    /// Enables canonical `(type_id, let_val_opt_id, same_key_local_depth)` local identity.
    pub binder_keys: Vec<u64>,
    pub cur_params: Vec<u32>,
    pub nat_lit_cache: Vec<Option<CachedNat>>,
    pub string_ops: Option<[u32; 6]>, // [String, Char, List.nil, List.cons, Char.ofNat, String.ofList]
    pub byte_array_data_ops: Option<[u32; 5]>, // [UInt8, Array.mk, List.nil, List.cons, UInt8.ofNat]
    pub typeformers: Memo64,                   // (name << 32 | count) -> 1 | 2

    pub threads: usize,
    pub file_size: usize,
    pub decl_count: u64,
    pub retention_limit: usize,

    // Phase-1 export parsing & deferral buffers
    pub name_ids: DenseIdMap,
    pub exp_names: Vec<u32>, // export index -> NamePool ID (index 0 = anonymous = 0)
    pub level_ids: DenseIdMap,
    pub exp_levels: Vec<u32>, // export index -> LevelStore ID (index 0 = LEVEL_ZERO = 0)
    pub term_ids: DenseIdMap,
    pub exp_terms: Vec<u32>, // populated only in content-addressed Incremental mode (empty in Cold Batch!)
    pub pending_decls: Vec<PendingDecl>,
    pub pending_params: Vec<u32>,
    pub param_buf: Vec<u32>,
    pub deferred_decline: Option<String>,
    pub deferred_decline_seq: u32,
    pub unresolved_consts: Vec<u32>,
    pub has_forward_const: bool,
    pub str_prelude_ready: bool,

    // Boxed cold subsystems & error channel (kept out of hot Kernel offsets)
    pub scratch_store: Box<Store>,
    pub scratch_tables: Box<Tables>,
    pub alpha: Box<AlphaCache>,
    pub derive: Box<DeriveTable>,
    pub dep_windows: Box<HashMap<(u32, u32), u64>>,
    pub last_err: Option<Verdict>,
    pub max_decl_fuel: i64,
    pub deadline: Option<std::time::Instant>,
    pub stack_fallback: bool,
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
            fuel: ALPHA_ADAPTIVE_STEPS,
            probe_fuel: -1,
            depth: 0,
            cur_seq: u32::MAX,
            decl_epoch: 1,
            neg_verdict_epoch: 0,
            fail_epoch: 0,
            env_epoch: 1,
            rec_depth: 0,
            same_fuel: 512,
            ite_active: 0,
            cur_params_id: 0,
            next_seq: 1,
            nomemo: false,
            no_proof_irrel: false,
            deriving: false,
            alpha_on: false,
            probe_exhausted: false,
            projection_retry: false,
            is_scratch: false,
            widened: false,
            defer_decls: false,
            shared,
            val_stack: Vec::with_capacity(1024),
            expr_stack: Vec::with_capacity(1024),
            store: Store::new(1 << 12),
            tables: Tables::new(true),
            levels: LevelStore::new(),
            succ_stack: Vec::with_capacity(256),
            nat_stack: Vec::with_capacity(256),
            nat_aliases: Vec::with_capacity(64),
            proj_stack: Vec::with_capacity(64),
            proj_aliases: Vec::with_capacity(64),
            stack_limit: crate::sys::current_thread_stack_limit(),
            binder_keys: Vec::with_capacity(64),
            cur_params: Vec::new(),
            nat_lit_cache,
            string_ops: None,
            byte_array_data_ops: None,
            typeformers: Memo64::new(1 << 10),
            threads: threads.max(1),
            file_size: 0,
            decl_count: 0,
            retention_limit: VALUE_RETENTION,
            name_ids,
            exp_names: vec![0],
            level_ids,
            exp_levels: vec![LEVEL_ZERO],
            term_ids: DenseIdMap::new(),
            exp_terms: Vec::new(),
            pending_decls: Vec::new(),
            pending_params: Vec::new(),
            param_buf: Vec::with_capacity(16),
            deferred_decline: None,
            deferred_decline_seq: u32::MAX,
            unresolved_consts: Vec::new(),
            has_forward_const: false,
            str_prelude_ready: false,
            scratch_store: Box::new(Store::new(1 << 9)),
            scratch_tables: Box::new(Tables::new(false)),
            alpha: Box::new(AlphaCache::new()),
            derive: Box::new(DeriveTable::new()),
            dep_windows: Box::new(HashMap::new()),
            last_err: None,
            max_decl_fuel: DECLARATION_FUEL,
            deadline: None,
            stack_fallback: false,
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
        self.deferred_decline_seq = u32::MAX;
        self.unresolved_consts.clear();
        self.has_forward_const = false;
        self.str_prelude_ready = false;
    }

    /// Create an isolated Phase-2 verification worker sharing the read-only `SharedEnv`.
    pub fn spawn_worker(
        shared: Arc<SharedEnv>,
        levels: LevelStore,
        size_hint: usize,
        nthreads: usize,
    ) -> Self {
        let lit_len = shared.literals.len();
        let mut w = Self {
            fuel: ALPHA_ADAPTIVE_STEPS,
            probe_fuel: -1,
            depth: 0,
            cur_seq: u32::MAX,
            decl_epoch: 1,
            neg_verdict_epoch: 0,
            fail_epoch: 0,
            env_epoch: 1,
            rec_depth: 0,
            same_fuel: 512,
            ite_active: 0,
            cur_params_id: 0,
            next_seq: 1,
            nomemo: false,
            no_proof_irrel: false,
            deriving: false,
            alpha_on: false,
            probe_exhausted: false,
            projection_retry: false,
            is_scratch: false,
            widened: false,
            defer_decls: false,
            shared,
            val_stack: Vec::with_capacity(1024),
            expr_stack: Vec::with_capacity(1024),
            store: Store::new(1 << 12),
            tables: Tables::new(true),
            levels,
            succ_stack: Vec::with_capacity(256),
            nat_stack: Vec::with_capacity(256),
            nat_aliases: Vec::with_capacity(64),
            proj_stack: Vec::with_capacity(64),
            proj_aliases: Vec::with_capacity(64),
            stack_limit: crate::sys::current_thread_stack_limit(),
            binder_keys: Vec::with_capacity(64),
            cur_params: Vec::new(),
            nat_lit_cache: vec![None; lit_len],
            string_ops: None,
            byte_array_data_ops: None,
            typeformers: Memo64::new(1 << 10),
            threads: 1,
            file_size: size_hint,
            decl_count: 0,
            retention_limit: VALUE_RETENTION,
            name_ids: DenseIdMap::new(),
            exp_names: Vec::new(),
            level_ids: DenseIdMap::new(),
            exp_levels: Vec::new(),
            term_ids: DenseIdMap::new(),
            exp_terms: Vec::new(),
            pending_decls: Vec::new(),
            pending_params: Vec::new(),
            param_buf: Vec::new(),
            deferred_decline: None,
            deferred_decline_seq: u32::MAX,
            unresolved_consts: Vec::new(),
            has_forward_const: false,
            str_prelude_ready: false,
            scratch_store: Box::new(Store::new(16)),
            scratch_tables: Box::new(Tables::new(false)),
            alpha: Box::new(AlphaCache::new()),
            derive: Box::new(DeriveTable::new()),
            dep_windows: Box::new(HashMap::new()),
            last_err: None,
            max_decl_fuel: DECLARATION_FUEL,
            deadline: None,
            stack_fallback: false,
        };
        w.reserve_worker_tables(size_hint, true, nthreads);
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
        self.unresolved_consts = Vec::new();
    }

    /// Verify all previously parsed `Const`/`Proj` names are already declared before a deferred
    /// declaration is registered; if not, mark `has_forward_const` so Phase 2 enforces strict
    /// forward `d.seq < cur_seq` ordering.
    #[inline(always)]
    pub fn note_deferred_decl_boundary(&mut self) {
        if !self.has_forward_const && !self.unresolved_consts.is_empty() {
            let decls = &self.shared.decls;
            self.unresolved_consts.retain(|&n| !decls.contains(n));
            if !self.unresolved_consts.is_empty() {
                self.has_forward_const = true;
                self.unresolved_consts.clear();
            }
        }
    }

    pub fn reserve_worker_tables(&mut self, size_hint: usize, parallel: bool, nthreads: usize) {
        if parallel {
            let default_ret = if nthreads <= 2 {
                900_000
            } else {
                (1_800_000 / nthreads).clamp(250_000, 900_000)
            };
            let ret = std::env::var("HYPERLEAN_WORKER_RETENTION")
                .ok()
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(default_ret);
            self.retention_limit = ret;
            if size_hint >= (256 << 10) {
                let init_ret = if size_hint < (64 << 20) {
                    (size_hint / 48).clamp(64_000, ret)
                } else {
                    ret
                };
                let v_hint = (init_ret / 2).clamp(1 << 12, 1 << 21);
                self.store.reserve_vals(v_hint);
                self.store.envs.reserve(v_hint);
                self.store.args.reserve(v_hint * 2);
                if self.tables.reserve_for_worker(init_ret) {
                    self.widened = true;
                }
            }
            return;
        }
        let ret = std::env::var("HYPERLEAN_RETENTION")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(1_550_000);
        self.retention_limit = ret;
        if size_hint >= (64 << 10) {
            if ret >= 10_000_000 {
                let capped = size_hint.min(384 << 20);
                let v_hint = (capped / 52).clamp(1 << 12, 1 << 22);
                self.store.reserve_vals(v_hint);
                self.store.envs.reserve(v_hint);
                self.store.args.reserve(v_hint * 2);
                if self.tables.reserve_for_file_size(capped) {
                    self.widened = true;
                }
            } else {
                let init_ret = if size_hint < (64 << 20) {
                    (size_hint / 48).clamp(64_000, ret)
                } else {
                    ret
                };
                let v_hint = (init_ret / 2).clamp(1 << 12, 1 << 21);
                self.store.reserve_vals(v_hint);
                self.store.envs.reserve(v_hint);
                self.store.args.reserve(v_hint * 2);
                if self.tables.reserve_for_worker(init_ret) {
                    self.widened = true;
                }
            }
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
        self.shared_mut().names.reserve(n_hint);
        if !self.defer_decls && self.threads == 1 {
            self.reserve_worker_tables(size, false, 1);
        } else {
            self.pending_decls.reserve((size / 4096).clamp(64, 1 << 20));
        }
    }

    #[cold]
    #[inline(never)]
    fn err_unknown_name(raw: u32) -> Verdict {
        Verdict::reject(format!("unknown name export ID {raw}"))
    }

    #[cold]
    #[inline(never)]
    fn err_unknown_level(raw: u32) -> Verdict {
        Verdict::reject(format!("unknown level export ID {raw}"))
    }

    #[cold]
    #[inline(never)]
    fn err_unknown_term(raw: u32) -> Verdict {
        Verdict::reject(format!("unknown expr export ID {raw}"))
    }

    #[cold]
    #[inline(never)]
    fn err_dup_name(raw: u32) -> Verdict {
        Verdict::reject(format!("duplicate name export ID {raw}"))
    }

    #[cold]
    #[inline(never)]
    fn err_dup_level(raw: u32) -> Verdict {
        Verdict::reject(format!("duplicate level export ID {raw}"))
    }

    #[cold]
    #[inline(never)]
    fn err_dup_term(raw: u32) -> Verdict {
        Verdict::reject(format!("duplicate expr export ID {raw}"))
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
            None => Err(Self::err_unknown_name(raw)),
        }
    }

    #[inline(always)]
    pub fn lookup_exp_level(&self, raw: u32) -> KResult<u32> {
        match self.level_ids.lookup(raw) {
            Some(idx) => Ok(unsafe { *self.exp_levels.get_unchecked(idx as usize) }),
            None => Err(Self::err_unknown_level(raw)),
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
            None => Err(Self::err_unknown_term(raw)),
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

    /// Intern a `ByteArrayLit` payload (deduplicated when `byte_lit_intern` is enabled).
    #[inline]
    pub fn intern_byte_literal(&mut self, bytes: Vec<u8>) -> u32 {
        if self.byte_lit_intern.is_some() {
            return self.intern_byte_literal_dedup(bytes);
        }
        let sh = self.shared_mut();
        let idx = sh.byte_literals.len() as u32;
        sh.byte_literals.push(bytes);
        idx
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn intern_byte_literal_dedup(&mut self, bytes: Vec<u8>) -> u32 {
        let sh = self.shared_mut();
        if let Some(map) = sh.byte_lit_intern.as_mut() {
            if let Some(&id) = map.get(&bytes) {
                return id;
            }
            let idx = sh.byte_literals.len() as u32;
            map.insert(bytes.clone(), idx);
            sh.byte_literals.push(bytes);
            idx
        } else {
            let idx = sh.byte_literals.len() as u32;
            sh.byte_literals.push(bytes);
            idx
        }
    }

    #[inline(always)]
    pub fn register_exp_name(&mut self, raw: u32, name_id: u32) -> KResult<()> {
        let idx = self.exp_names.len() as u32;
        if !self.name_ids.register(raw, idx) {
            return Err(Self::err_dup_name(raw));
        }
        self.exp_names.push(name_id);
        Ok(())
    }

    #[inline(always)]
    pub fn register_exp_level(&mut self, raw: u32, level_id: u32) -> KResult<()> {
        let idx = self.exp_levels.len() as u32;
        if !self.level_ids.register(raw, idx) {
            return Err(Self::err_dup_level(raw));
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
    pub fn sort_class(&self, name: u32) -> u8 {
        let idx = name as usize;
        if idx < self.sort_class.len() {
            unsafe { *self.sort_class.get_unchecked(idx) }
        } else {
            SC_UNKNOWN
        }
    }

    #[inline]
    pub fn set_sort_class(&mut self, name: u32, cls: u8) {
        let sh = self.shared_mut();
        let idx = name as usize;
        if idx >= sh.sort_class.len() {
            sh.sort_class.resize(idx + 1, SC_UNKNOWN);
        }
        sh.sort_class[idx] = cls;
    }

    /// Statically classify a declaration's type `ty` into `SC_* | arity` for O(1) `is_prop`
    /// and `definitely_non_proof`.
    #[inline]
    pub fn classify_and_set_sort_class(&mut self, name: u32, mut ty: u32) {
        let mut k = 0u32;
        loop {
            let n = self.node(ty);
            if n.tag != TermTag::Pi {
                break;
            }
            k += 1;
            if k > 63 {
                return;
            }
            ty = n.b;
        }
        let end = self.node(ty);
        let cls = if end.tag == TermTag::Sort {
            if end.a == LEVEL_ZERO {
                SC_SORT_PROP | (k as u8)
            } else if self.levels.is_definitely_nonzero(end.a) {
                SC_SORT_NONPROP | (k as u8)
            } else {
                SC_UNKNOWN
            }
        } else {
            let mut m = 0u32;
            let mut cur = end;
            while cur.tag == TermTag::App {
                m += 1;
                cur = self.node(cur.a);
            }
            if cur.tag == TermTag::Const {
                let sc = self.sort_class(cur.a);
                if (sc & 0xC0) == SC_SORT_NONPROP && (sc & 0x3F) as u32 == m {
                    SC_TERM_NONPROP | (k as u8)
                } else {
                    SC_UNKNOWN
                }
            } else {
                SC_UNKNOWN
            }
        };
        if cls != SC_UNKNOWN {
            self.set_sort_class(name, cls);
        }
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
    pub(crate) fn grow_node_pair(sh: &mut SharedEnv) {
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
            return Err(Self::err_dup_term(raw));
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
            TermTag::Const => {
                if (self.defer_decls || self.threads > 1)
                    && !self.has_forward_const
                    && !self.decls.contains(node.a)
                {
                    self.unresolved_consts.push(node.a);
                }
                ExprFacts {
                    mask: 0,
                    support: 0,
                    level_dep: self.levels.list_has_param(node.b),
                }
            }
            TermTag::Proj => {
                if (self.defer_decls || self.threads > 1)
                    && !self.has_forward_const
                    && !self.decls.contains(node.a)
                {
                    self.unresolved_consts.push(node.a);
                }
                self.fact(node.c)
            }
            TermTag::Annot => self.fact(node.a),
            TermTag::NatLit => {
                if (self.defer_decls || self.threads > 1)
                    && !self.has_forward_const
                    && self.nat_ty == 0
                {
                    self.has_forward_const = true;
                }
                ExprFacts::default()
            }
            TermTag::StrLit => {
                if (self.defer_decls || self.threads > 1)
                    && !self.has_forward_const
                    && !self.str_prelude_ready
                {
                    let ok = if self.export_version >= (3, 2) {
                        self.string_ty != 0
                    } else {
                        self.nat_ty != 0
                            && self.string_ty != 0
                            && [
                                &[b"String".as_slice()][..],
                                &[b"Char"],
                                &[b"List"],
                                &[b"List", b"nil"],
                                &[b"List", b"cons"],
                                &[b"Char", b"ofNat"],
                                &[b"String", b"ofList"],
                            ]
                            .iter()
                            .all(|p| {
                                self.names
                                    .lookup_path(p)
                                    .is_some_and(|id| self.decls.contains(id))
                            })
                    };
                    if ok {
                        self.str_prelude_ready = true;
                    } else {
                        self.has_forward_const = true;
                    }
                }
                ExprFacts::default()
            }
            TermTag::ByteArrayLit => {
                if (self.defer_decls || self.threads > 1)
                    && !self.has_forward_const
                    && self.byte_array_ty == 0
                {
                    self.has_forward_const = true;
                }
                ExprFacts::default()
            }
        };
        node.flags |= facts.to_flags();
        node.support_sat = facts.support.min(u8::MAX as u32) as u8;
        if self.expr_intern.is_some() {
            return self.register_interned_node(raw, node, facts.mask, facts.support);
        }
        let idx = (self.nodes.len() - 1) as u32;
        if !self.term_ids.register(raw, idx) {
            return Err(Self::err_dup_term(raw));
        }
        let id = self.push_node_pair(node, facts.mask);
        if node.support_sat == u8::MAX {
            self.record_deep_support(id, facts.support);
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub fn fail(&mut self, v: Verdict) -> ErrToken {
        self.last_err = Some(v);
        ErrToken
    }

    #[cold]
    #[inline(never)]
    pub fn reject(&mut self, msg: impl Into<String>) -> ErrToken {
        self.fail(Verdict::reject(msg))
    }

    #[cold]
    #[inline(never)]
    pub fn decline(&mut self, msg: impl Into<String>) -> ErrToken {
        self.fail(Verdict::decline(msg))
    }

    #[cold]
    #[inline(never)]
    pub fn err_free_bvar(&mut self) -> ErrToken {
        self.reject("free de Bruijn index")
    }

    #[cold]
    #[inline(never)]
    pub fn take_err(&mut self) -> Verdict {
        self.last_err
            .take()
            .unwrap_or_else(|| Verdict::reject("internal kernel error"))
    }

    #[inline(always)]
    pub fn finish_fast<T>(&mut self, r: FResult<T>) -> KResult<T> {
        match r {
            Ok(v) => Ok(v),
            Err(ErrToken) => Err(self.take_err()),
        }
    }

    #[inline(always)]
    pub fn tick(&mut self) -> FResult<()> {
        self.fuel -= 1;
        if unlikely(self.fuel <= 0) {
            self.out_of_fuel()?;
        }
        Ok(())
    }

    #[inline]
    pub fn refresh_stack_limit(&mut self) {
        self.stack_limit = crate::sys::current_thread_stack_limit();
    }

    /// Cheap stack headroom check (~2 cycles, branch-predicted not-taken) to return a graceful
    /// `Verdict::decline` instead of `SIGABRT` on adversarial mutual recursion.
    #[inline(always)]
    pub fn check_stack(&mut self) -> FResult<()> {
        let limit = self.stack_limit;
        if limit != 0 {
            let marker = 0u8;
            let sp = std::hint::black_box(&marker as *const u8 as usize);
            if unlikely(sp < limit) {
                return self.stack_limit_hit();
            }
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn stack_limit_hit(&mut self) -> FResult<()> {
        if self.probe_fuel >= 0 {
            self.probe_exhausted = true;
            return Err(ErrToken);
        }
        Err(self.decline("stack limit exceeded"))
    }

    #[inline(always)]
    pub fn is_stack_at_limit(&self) -> bool {
        let limit = self.stack_limit;
        if limit != 0 {
            let marker = 0u8;
            let sp = std::hint::black_box(&marker as *const u8 as usize);
            return unlikely(sp < limit);
        }
        false
    }

    pub fn set_max_steps(&mut self, steps: i64) {
        self.max_decl_fuel = steps.max(1);
    }

    pub fn set_timeout_ms(&mut self, ms: u64) {
        self.deadline = Some(std::time::Instant::now() + std::time::Duration::from_millis(ms));
    }

    #[inline]
    pub fn check_deadline(&self) -> KResult<()> {
        if let Some(dl) = self.deadline {
            if std::time::Instant::now() >= dl {
                return Err(Verdict::decline("timeout exceeded"));
            }
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn out_of_fuel(&mut self) -> FResult<()> {
        if self.probe_fuel >= 0 {
            self.probe_exhausted = true;
            return Err(ErrToken);
        }
        if let Some(dl) = self.deadline {
            if std::time::Instant::now() >= dl {
                return Err(self.decline("timeout exceeded"));
            }
        }
        if !self.alpha_on && !self.alpha.disabled && self.max_decl_fuel > ALPHA_ADAPTIVE_STEPS {
            self.alpha_on = true;
            if self.ite_const != 0 && self.ite_seq < self.cur_seq {
                self.ite_active = self.ite_const;
            }
            self.fuel = self.max_decl_fuel - ALPHA_ADAPTIVE_STEPS;
            return Ok(());
        }
        Err(self.decline("conversion step limit"))
    }

    #[inline(always)]
    pub fn is_taken(&self, name_id: u32) -> bool {
        self.decls.contains(name_id)
            || (!self.unsafe_names.is_empty() && self.unsafe_names.contains(&name_id))
    }

    pub fn reset_durable_values(&mut self) {
        if !self.is_scratch && self.retention_limit < 10_000_000 {
            let ret = self.retention_limit;
            self.tables.clear_and_cap(ret);
            let max_vals = (ret * 5).clamp(1 << 21, 1 << 23);
            let keep_vals = (ret / 2).clamp(1 << 12, 1 << 20);
            self.store.clear_and_cap(max_vals, keep_vals);
        } else {
            self.tables.recycle();
            self.store.clear();
        }
        self.alpha.clear_results();
        self.derive.clear();
        self.neg_verdict_epoch = 0;
        self.fail_epoch = 0;
    }

    /// Advance per-declaration negative `is_def_eq` epoch in O(1) without zeroing hash tables.
    #[inline(always)]
    pub fn advance_decl_epoch(&mut self) {
        let next = self.decl_epoch.wrapping_add(1);
        if next == 0 {
            self.tables.verdicts.clear();
            self.tables.failures.clear();
            self.decl_epoch = 1;
            self.neg_verdict_epoch = 0;
            self.fail_epoch = 0;
        } else {
            self.decl_epoch = next;
        }
    }

    /// Bump `env_epoch` and completely flush all ephemeral `Whnf`/`DefEq`/`Type`/`Derive` caches
    /// (called by the Incremental Layer whenever any `Def`, `Inductive`, `Quot`, or signature changes).
    pub fn flush_ephemeral_caches(&mut self) {
        self.env_epoch = self.env_epoch.wrapping_add(1).max(1);
        self.decl_epoch = 1;
        self.neg_verdict_epoch = 0;
        self.fail_epoch = 0;
        self.reset_durable_values();
        self.string_ops = None;
        self.byte_array_data_ops = None;
        self.typeformers.clear();
        self.dep_windows.clear();
    }

    /// Execute closure inside isolated scratch store & tables (for inductive/quotient checking).
    /// Note: `self.is_scratch = true` disables rule derivation (`src/reduce.rs`) without setting
    /// `self.deriving = true` (which intentionally suppresses structure eta, K-reduction, and
    /// open-term Nat unfolding during symbolic rule derivation).
    /// Also isolates `alpha_on`, verdict/failure epochs, and binder depth/keys so zero `ValId`-keyed
    /// state can leak between `self.store` and `self.scratch_store`.
    pub fn with_scratch<R>(&mut self, f: impl FnOnce(&mut Self) -> KResult<R>) -> KResult<R> {
        std::mem::swap(&mut self.store, &mut *self.scratch_store);
        std::mem::swap(&mut self.tables, &mut *self.scratch_tables);
        let prev_scratch = self.is_scratch;
        let prev_alpha_on = self.alpha_on;
        let prev_decl_epoch = self.decl_epoch;
        let prev_neg_epoch = self.neg_verdict_epoch;
        let prev_fail_epoch = self.fail_epoch;
        let prev_depth = self.depth;
        let saved_binder_keys = if self.binder_keys.is_empty() {
            Vec::new()
        } else {
            std::mem::take(&mut self.binder_keys)
        };
        self.is_scratch = true;
        self.alpha_on = false;
        self.decl_epoch = 1;
        self.neg_verdict_epoch = 0;
        self.fail_epoch = 0;
        self.depth = 0;
        let res = f(self);
        self.is_scratch = prev_scratch;
        self.alpha_on = prev_alpha_on;
        self.decl_epoch = prev_decl_epoch;
        self.neg_verdict_epoch = prev_neg_epoch;
        self.fail_epoch = prev_fail_epoch;
        self.depth = prev_depth;
        self.binder_keys = saved_binder_keys;
        self.tables.recycle();
        self.store.clear();
        std::mem::swap(&mut self.store, &mut *self.scratch_store);
        std::mem::swap(&mut self.tables, &mut *self.scratch_tables);
        res
    }

    pub fn format_stats(&self) -> String {
        let mut ops: Vec<String> = self
            .native_nat_ops
            .iter()
            .map(|(id, _)| self.names.format_name(id))
            .collect();
        ops.sort();
        format!(
            "stats: decls={} threads={} nodes={} vals={} envs={} args={} bignats={} spines={}/{} evals={}/{} checked={}/{} verdicts={}/{} closures={}/{} alpha_n={} alpha_r={} derived={} fires={} vstack_cap={} nat_ops=[{}]",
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
            ops.join(","),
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
