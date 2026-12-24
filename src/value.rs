use crate::bignat::BigNat;
use crate::tables::{Memo64, Memo96, ScopeWindow, SpineTable, TrimWindow};

/// Semantic Value ID (1-based; 0 = NONE, 1 = UNUSED sentinel).
pub type ValId = u32;
pub const VAL_NONE: ValId = 0;
pub const VAL_UNUSED: ValId = 1;

/// Semantic Environment ID (0 = EMPTY).
pub type EnvId = u32;
pub const ENV_EMPTY: EnvId = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ValKind {
    Unused = 0,
    Sort = 1,
    Nat = 2,
    BigNat = 3,
    Str = 4,
    Const = 5,
    Var = 6,
    Proj = 7,
    App = 8,
    Binder = 9,
    Delayed = 10,
    ByteArray = 11,
}

pub const META_OPEN: u32 = 1 << 28;
pub const META_PI: u32 = 1 << 29;
pub const META_TYPED: u32 = 1 << 30;
pub const META_LET_VAR: u32 = 1 << 31; // Var with let-value (stored in `c`)
pub const D_MASK: u32 = 0x00ff_ffff; // 24 bits for `d` (sub / field_idx / nargs)

/// Ultra-compact 16-byte Value Record (4 per 64-byte cache line!).
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct ValRec {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d_meta: u32,
}

impl ValRec {
    #[inline(always)]
    pub fn pack(kind: ValKind, flags: u32, a: u32, b: u32, c: u32, d: u32) -> Self {
        debug_assert!(d <= D_MASK);
        Self {
            a,
            b,
            c,
            d_meta: ((kind as u32) << 24) | flags | (d & D_MASK),
        }
    }

    #[inline(always)]
    pub fn kind(self) -> ValKind {
        unsafe { std::mem::transmute(((self.d_meta >> 24) & 0x0f) as u8) }
    }

    #[inline(always)]
    pub fn is_open(self) -> bool {
        (self.d_meta & META_OPEN) != 0
    }

    #[inline(always)]
    pub fn is_pi(self) -> bool {
        (self.d_meta & META_PI) != 0
    }

    #[inline(always)]
    pub fn is_typed(self) -> bool {
        (self.d_meta & META_TYPED) != 0
    }

    #[inline(always)]
    pub fn has_let_val(self) -> bool {
        (self.d_meta & META_LET_VAR) != 0
    }

    #[inline(always)]
    pub fn d(self) -> u32 {
        self.d_meta & D_MASK
    }

    #[inline(always)]
    pub fn nat_u64(self) -> u64 {
        (self.a as u64) | ((self.b as u64) << 32)
    }
}

/// 16-byte linked Environment node with skip-2 link for fast bitmask agreement & lookup!
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct EnvRec {
    pub head: ValId,
    pub tail: EnvId,
    pub skip: EnvId,    // tail.tail (skip 2 entries in 1 hop!)
    pub size_open: u32, // low 31 bits = size, bit 31 = open
}

impl EnvRec {
    #[inline(always)]
    pub fn size(self) -> u32 {
        self.size_open & 0x7fff_ffff
    }

    #[inline(always)]
    pub fn is_open(self) -> bool {
        (self.size_open & 0x8000_0000) != 0
    }
}

const _: () = assert!(std::mem::size_of::<ValRec>() == 16);
const _: () = assert!(std::mem::size_of::<EnvRec>() == 16);
const _: () = assert!(std::mem::offset_of!(EnvRec, head) == 0);
const _: () = assert!(std::mem::offset_of!(EnvRec, tail) == 4);
const _: () = assert!(std::mem::offset_of!(EnvRec, skip) == 8);
const _: () = assert!(std::mem::offset_of!(EnvRec, size_open) == 12);

pub const UNFOLD_NONE: u32 = 0;
pub const UNFOLD_NO: u32 = u32::MAX;

/// 16-byte per-value memo block (4 per 64-byte cache line), kept separate from `ValRec`
/// so hot structural traversals (`rec(v)`, `val_kind`, `val_is_open`) pack 4 records per cache line
/// while `push_val` only touches 2 Vecs instead of 5!
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct ValMemo {
    pub whnf: ValId,
    pub core: ValId, // Also stores forced value for Delayed!
    pub ty: ValId,
    pub unfold: u32, // 0 = unknown, u32::MAX = cannot unfold, else ValId
}

/// Chunked slab arena for storing `BigNat` limb slices with zero realloc copies.
const BIGNAT_SLAB_WORDS: usize = 8 << 20; // 64 MiB per slab

#[derive(Clone, Copy, Debug)]
struct BigNatSpan {
    slab: u32,
    start: u32,
    len: u32,
}

pub struct BigNatArena {
    slabs: Vec<Vec<u64>>,
    spans: Vec<BigNatSpan>,
}

impl BigNatArena {
    pub fn new() -> Self {
        Self {
            slabs: Vec::new(),
            spans: Vec::new(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    pub fn clear(&mut self) {
        self.slabs.clear();
        self.spans.clear();
    }

    #[inline(always)]
    pub fn limbs(&self, idx: usize) -> &[u64] {
        let sp = unsafe { *self.spans.get_unchecked(idx) };
        let slab = unsafe { self.slabs.get_unchecked(sp.slab as usize) };
        let s = sp.start as usize;
        unsafe { slab.get_unchecked(s..s + sp.len as usize) }
    }

    pub fn push(&mut self, bn: &BigNat) -> u32 {
        let n = bn.limbs.len();
        let need_new = match self.slabs.last() {
            None => true,
            Some(last) => last.len() + n > last.capacity(),
        };
        if need_new {
            let cap = n.max(BIGNAT_SLAB_WORDS);
            let slab = Vec::with_capacity(cap);
            self.slabs.push(slab);
        }
        let slab_idx = (self.slabs.len() - 1) as u32;
        let slab = self.slabs.last_mut().unwrap();
        let start = slab.len() as u32;
        slab.extend_from_slice(&bn.limbs);
        let id = self.spans.len() as u32;
        self.spans.push(BigNatSpan {
            slab: slab_idx,
            start,
            len: n as u32,
        });
        id
    }
}

/// Two-array SoA semantic value & environment store (`recs` 16B + `memos` 16B) plus
/// compact 4B/val Union-Find equivalence-class parent links (`uf_parent`, 0 = root)
/// for O(α(n)) transitive definitional equality and congruence closure.
/// Index 0 in `recs` is NONE sentinel; index 1 is UNUSED sentinel.
/// Index 0 in `envs` is EMPTY sentinel.
pub struct Store {
    pub recs: Vec<ValRec>,
    pub memos: Vec<ValMemo>,
    pub uf_parent: Vec<ValId>,
    pub args: Vec<ValId>,
    pub envs: Vec<EnvRec>,
    pub bignats: BigNatArena,
}

impl Store {
    pub fn new(cap: usize) -> Self {
        let mut s = Self {
            recs: Vec::with_capacity(cap),
            memos: Vec::with_capacity(cap),
            uf_parent: Vec::with_capacity(cap),
            args: Vec::with_capacity(cap * 2),
            envs: Vec::with_capacity(cap / 2 + 64),
            bignats: BigNatArena::new(),
        };
        s.init_sentinels();
        s
    }

    fn init_sentinels(&mut self) {
        // Val 0 = NONE
        self.recs.push(ValRec::default());
        self.memos.push(ValMemo::default());
        self.uf_parent.push(0);
        // Val 1 = UNUSED
        self.recs.push(ValRec::pack(ValKind::Unused, 0, 0, 0, 0, 0));
        self.memos.push(ValMemo {
            whnf: VAL_UNUSED,
            core: VAL_UNUSED,
            ty: 0,
            unfold: UNFOLD_NO,
        });
        self.uf_parent.push(0);
        // Env 0 = EMPTY
        self.envs.push(EnvRec::default());
    }

    pub fn clear(&mut self) {
        self.recs.clear();
        self.memos.clear();
        self.uf_parent.clear();
        self.args.clear();
        self.envs.clear();
        self.bignats.clear();
        self.init_sentinels();
    }

    pub fn clear_and_cap(&mut self, max_vals: usize, keep_vals: usize) {
        if self.recs.capacity() > max_vals {
            self.recs = Vec::new();
            self.memos = Vec::new();
            self.uf_parent = Vec::new();
            self.recs = Vec::with_capacity(keep_vals);
            self.memos = Vec::with_capacity(keep_vals);
            self.uf_parent = Vec::with_capacity(keep_vals);
        } else {
            self.recs.clear();
            self.memos.clear();
            self.uf_parent.clear();
        }
        if self.args.capacity() > max_vals.saturating_mul(4) {
            self.args = Vec::new();
            self.args = Vec::with_capacity(keep_vals.saturating_mul(2));
        } else {
            self.args.clear();
        }
        if self.envs.capacity() > max_vals {
            self.envs = Vec::new();
            self.envs = Vec::with_capacity(keep_vals);
        } else {
            self.envs.clear();
        }
        self.bignats.clear();
        self.init_sentinels();
    }

    #[inline(always)]
    pub fn push_val(&mut self, rec: ValRec) -> ValId {
        let len = self.recs.len();
        if len == self.recs.capacity() {
            self.grow_vals();
        }
        unsafe {
            self.recs.as_mut_ptr().add(len).write(rec);
            self.recs.set_len(len + 1);
            self.memos.as_mut_ptr().add(len).write(ValMemo::default());
            self.memos.set_len(len + 1);
            self.uf_parent.as_mut_ptr().add(len).write(0);
            self.uf_parent.set_len(len + 1);
        }
        len as ValId
    }

    #[cold]
    #[inline(never)]
    fn grow_vals(&mut self) {
        let add = self.recs.capacity().max(1024);
        self.recs.reserve(add);
        let target_cap = self.recs.capacity();
        let need_memos = target_cap.saturating_sub(self.memos.len());
        self.memos.reserve(need_memos);
        let need_uf = target_cap.saturating_sub(self.uf_parent.len());
        self.uf_parent.reserve(need_uf);
    }

    pub fn reserve_vals(&mut self, add: usize) {
        self.recs.reserve(add);
        let target_cap = self.recs.capacity();
        let need_memos = target_cap.saturating_sub(self.memos.len());
        self.memos.reserve(need_memos);
        let need_uf = target_cap.saturating_sub(self.uf_parent.len());
        self.uf_parent.reserve(need_uf);
    }

    /// Find canonical E-class representative for `v` with Tarjan path halving.
    #[inline(always)]
    pub fn uf_find(&mut self, v: ValId) -> ValId {
        let p = unsafe { *self.uf_parent.get_unchecked(v as usize) };
        if p == 0 {
            return v;
        }
        self.uf_find_slow(v, p)
    }

    #[inline(never)]
    fn uf_find_slow(&mut self, mut v: ValId, mut p: ValId) -> ValId {
        loop {
            let gp = unsafe { *self.uf_parent.get_unchecked(p as usize) };
            if gp == 0 {
                return p;
            }
            unsafe {
                *self.uf_parent.get_unchecked_mut(v as usize) = gp;
            }
            v = gp;
            p = unsafe { *self.uf_parent.get_unchecked(v as usize) };
            if p == 0 {
                return v;
            }
        }
    }

    /// Merge `a`'s E-class into `b`'s E-class, keeping `b`'s root as representative.
    #[inline(always)]
    pub fn uf_union_into(&mut self, a: ValId, b: ValId) {
        let ra = self.uf_find(a);
        let rb = self.uf_find(b);
        if ra != rb {
            unsafe {
                *self.uf_parent.get_unchecked_mut(ra as usize) = rb;
            }
        }
    }

    #[inline(always)]
    pub fn push_env_rec(&mut self, rec: EnvRec) -> EnvId {
        let len = self.envs.len();
        if len == self.envs.capacity() {
            self.grow_envs();
        }
        unsafe {
            self.envs.as_mut_ptr().add(len).write(rec);
            self.envs.set_len(len + 1);
        }
        len as EnvId
    }

    #[cold]
    #[inline(never)]
    fn grow_envs(&mut self) {
        let add = self.envs.capacity().max(1024);
        self.envs.reserve(add);
    }

    #[inline(always)]
    pub fn rec(&self, v: ValId) -> ValRec {
        unsafe { *self.recs.get_unchecked(v as usize) }
    }

    #[inline(always)]
    pub fn env_rec(&self, e: EnvId) -> EnvRec {
        unsafe { *self.envs.get_unchecked(e as usize) }
    }

    #[inline(always)]
    pub fn app_args(&self, v: ValId) -> &[ValId] {
        let r = self.rec(v);
        let start = r.b as usize;
        let len = r.d() as usize;
        unsafe { self.args.get_unchecked(start..start + len) }
    }

    #[inline(always)]
    pub fn app_arg(&self, v: ValId, idx: usize) -> ValId {
        let r = self.rec(v);
        unsafe { *self.args.get_unchecked(r.b as usize + idx) }
    }

    #[inline(always)]
    pub fn get_whnf(&self, v: ValId) -> ValId {
        unsafe { self.memos.get_unchecked(v as usize).whnf }
    }

    #[inline(always)]
    pub fn set_whnf(&mut self, v: ValId, res: ValId) {
        unsafe {
            self.memos.get_unchecked_mut(v as usize).whnf = res;
        }
    }

    #[inline(always)]
    pub fn get_core(&self, v: ValId) -> ValId {
        unsafe { self.memos.get_unchecked(v as usize).core }
    }

    #[inline(always)]
    pub fn set_core(&mut self, v: ValId, res: ValId) {
        unsafe {
            self.memos.get_unchecked_mut(v as usize).core = res;
        }
    }

    #[inline(always)]
    pub fn get_ty(&self, v: ValId) -> ValId {
        unsafe { self.memos.get_unchecked(v as usize).ty }
    }

    #[inline(always)]
    pub fn set_ty(&mut self, v: ValId, res: ValId) {
        unsafe {
            self.memos.get_unchecked_mut(v as usize).ty = res;
        }
    }

    #[inline(always)]
    pub fn get_unfold(&self, v: ValId) -> u32 {
        unsafe { self.memos.get_unchecked(v as usize).unfold }
    }

    #[inline(always)]
    pub fn set_unfold(&mut self, v: ValId, res: u32) {
        unsafe {
            self.memos.get_unchecked_mut(v as usize).unfold = res;
        }
    }
}

/// Complete set of memoization & hash-consing tables paired with a `Store`.
/// We keep one durable `(Store, Tables)` pair across declarations and one isolated
/// scratch `(Store, Tables)` pair for inductive/quotient validation.
pub struct Tables {
    // Hash-consing tables
    pub sorts: Memo64,  // level_id -> ValId
    pub nats: Memo64,   // u64 -> ValId
    pub consts: Memo64, // (name << 32 | levels) -> ValId
    pub projs: Memo96,  // ((src << 32 | name), idx) -> ValId
    pub envs: Memo64,   // (head << 32 | tail) -> EnvId (75% load, 1-miss inline hit!)
    pub spines: SpineTable,
    pub rules: Memo96, // ((rec_name << 32 | ctor_name), levels) -> ValId

    // Semantic memo tables
    pub evals: Memo96,    // ((node_id << 32 | sub), env) -> ValId
    pub checked: Memo96,  // ((node_id << 32 | sub), env) -> ValId
    pub inferred: Memo96, // ((node_id << 32 | sub), env) -> ValId
    pub verdicts: Memo64, // (min(a,b) << 32 | max(a,b)) -> 1 (false) or 2 (true)
    pub failures: Memo64, // (min(a,b) << 32 | max(a,b)) -> 1
    pub unit_like_cache: Memo64, // ValId -> 1 (false) | 2 (true)

    // Direct-mapped zero-probing hot windows
    pub agrees: ScopeWindow, // eval open App: (node_id << 32 | sub) -> (last_env << 32 | val)
    pub infer_agrees: ScopeWindow, // infer/check open App: (node_id << 32 | sub | check<<63) -> (last_env << 32 | ty)
    pub heads: ScopeWindow,        // (node_id << 32 | sub) -> const_val
    pub insts: ScopeWindow, // (binder_val << 32 | arg_val) -> (1 << 32) | val (or 1 << 32 for first-use!)
    pub trims: TrimWindow,  // (mask, env) -> trimmed_env

    // Binder/Delayed interning (exact 4-field open addressing, 8-byte slots)
    pub closures: SpineTable,
    // BigNat content hash-consing (8-byte slots)
    pub bignat_intern: SpineTable,
    // Exact interning of canonical binder locals: ((dom << 32 | let_val_opt), same_key_local_depth) -> ValId
    pub binder_locals: Memo96,
    // Fast last-domain history per same_key_local_depth (0..256): (dom << 32 | val)
    pub local_history: [u64; 256],
}

impl Tables {
    pub fn new(durable: bool) -> Self {
        if durable {
            Self {
                sorts: Memo64::new(1 << 7),
                nats: Memo64::new(1 << 8),
                consts: Memo64::new(1 << 11),
                projs: Memo96::new(1 << 8),
                envs: Memo64::new(1 << 11),
                spines: SpineTable::new(1 << 12),
                rules: Memo96::new(1 << 8),
                evals: Memo96::new(1 << 12),
                checked: Memo96::new(1 << 12),
                inferred: Memo96::new(1 << 11),
                verdicts: Memo64::new(1 << 11),
                failures: Memo64::new(1 << 8),
                unit_like_cache: Memo64::new(1 << 10),
                agrees: ScopeWindow::new(1 << 12),
                infer_agrees: ScopeWindow::new(1 << 12),
                heads: ScopeWindow::new(1 << 11),
                insts: ScopeWindow::new(1 << 12),
                trims: TrimWindow::new(1 << 10),
                closures: SpineTable::new(1 << 11),
                bignat_intern: SpineTable::new(1 << 6),
                binder_locals: Memo96::new(1 << 10),
                local_history: [0; 256],
            }
        } else {
            // Tiny L1-sized scratch tables: recycling after each inductive takes nanoseconds!
            Self {
                sorts: Memo64::new(16),
                nats: Memo64::new(16),
                consts: Memo64::new(32),
                projs: Memo96::new(16),
                envs: Memo64::new(32),
                spines: SpineTable::new(64),
                rules: Memo96::new(16),
                evals: Memo96::new(64),
                checked: Memo96::new(64),
                inferred: Memo96::new(32),
                verdicts: Memo64::new(32),
                failures: Memo64::new(16),
                unit_like_cache: Memo64::new(16),
                agrees: ScopeWindow::new(32),
                infer_agrees: ScopeWindow::new(32),
                heads: ScopeWindow::new(32),
                insts: ScopeWindow::new(32),
                trims: TrimWindow::new(32),
                closures: SpineTable::new(32),
                bignat_intern: SpineTable::new(16),
                binder_locals: Memo96::new(32),
                local_history: [0; 256],
            }
        }
    }

    pub fn retained(&self) -> usize {
        self.spines.count
            + self.evals.count
            + self.envs.count
            + self.checked.count
            + self.inferred.count
            + self.verdicts.count
            + self.closures.count
    }

    pub fn clear(&mut self) {
        self.sorts.clear();
        self.nats.clear();
        self.consts.clear();
        self.projs.clear();
        self.envs.clear();
        self.spines.clear();
        self.rules.clear();
        self.evals.clear();
        self.checked.clear();
        self.inferred.clear();
        self.verdicts.clear();
        self.failures.clear();
        self.unit_like_cache.clear();
        self.agrees.clear();
        self.infer_agrees.clear();
        self.heads.clear();
        self.insts.clear();
        self.trims.clear();
        self.closures.clear();
        self.bignat_intern.clear();
        self.binder_locals.clear();
        self.local_history.fill(0);
    }

    pub fn recycle(&mut self) {
        self.sorts.recycle();
        self.nats.recycle();
        self.consts.recycle();
        self.projs.recycle();
        self.envs.recycle();
        self.spines.recycle();
        self.rules.recycle();
        self.evals.recycle();
        self.checked.recycle();
        self.inferred.recycle();
        self.verdicts.recycle();
        self.failures.recycle();
        self.unit_like_cache.recycle();
        self.agrees.clear();
        self.infer_agrees.clear();
        self.heads.clear();
        self.insts.clear();
        self.trims.clear();
        self.closures.recycle();
        self.bignat_intern.recycle();
        self.binder_locals.recycle();
        self.local_history.fill(0);
    }

    pub fn clear_and_cap(&mut self, retention_limit: usize) {
        let envs_cap = ((retention_limit * 2) / 3)
            .next_power_of_two()
            .clamp(1 << 14, 1 << 20);
        let spines_cap = (retention_limit / 2)
            .next_power_of_two()
            .clamp(1 << 14, 1 << 21);
        let mid_cap = (retention_limit / 4)
            .next_power_of_two()
            .clamp(1 << 13, 1 << 20);
        let small_cap = (retention_limit / 8)
            .next_power_of_two()
            .clamp(1 << 12, 1 << 19);
        self.sorts.recycle_capped(1 << 12);
        self.nats.recycle_capped(1 << 14);
        self.consts
            .recycle_capped((small_cap >> 2).clamp(1 << 12, 1 << 17));
        self.projs.recycle_capped(1 << 14);
        self.envs.recycle_capped(envs_cap);
        self.spines.recycle_capped(spines_cap);
        self.rules.recycle_capped(1 << 14);
        self.evals.recycle_capped(mid_cap);
        self.checked.recycle_capped(small_cap);
        self.inferred.recycle_capped(small_cap >> 1);
        self.verdicts.recycle_capped(1 << 12);
        self.failures.recycle_capped(1 << 12);
        self.unit_like_cache.recycle_capped(1 << 12);
        self.agrees.clear();
        self.infer_agrees.clear();
        self.heads.clear();
        self.insts.clear();
        self.trims.clear();
        self.closures.recycle_capped(mid_cap);
        self.bignat_intern.recycle_capped(1 << 12);
        self.binder_locals.recycle_capped(small_cap);
        self.local_history.fill(0);
    }

    pub fn widen_windows(&mut self) {
        if self.agrees.entries.len() < (1 << 19) {
            self.agrees.resize_clear(1 << 19);
            self.infer_agrees.resize_clear(1 << 19);
            self.heads.resize_clear(1 << 18);
            self.insts.resize_clear(1 << 19);
            self.trims.resize_clear(1 << 16);
        }
    }

    /// Pre-size durable tables proportionally to input NDJSON file size to avoid
    /// repeated geometric doubling rehashes and direct-mapped cache evictions.
    pub fn reserve_for_file_size(&mut self, size: usize) -> bool {
        if size < (256 << 10) {
            return false;
        }
        let n = (size / 48).next_power_of_two();
        self.envs.reserve_empty(n.clamp(1 << 14, 1 << 24));
        self.spines.reserve_empty(n.clamp(1 << 14, 1 << 24));
        self.evals.reserve_empty((n >> 1).clamp(1 << 14, 1 << 23));
        self.closures
            .reserve_empty((n >> 1).clamp(1 << 14, 1 << 23));
        self.checked.reserve_empty((n >> 2).clamp(1 << 13, 1 << 21));
        self.verdicts.reserve_empty(1 << 12);
        self.inferred
            .reserve_empty((n >> 3).clamp(1 << 12, 1 << 20));
        self.consts.reserve_empty((n >> 4).clamp(1 << 12, 1 << 19));
        if size >= (64 << 20) {
            self.agrees.resize_clear(1 << 21);
            self.infer_agrees.resize_clear(1 << 21);
            self.heads.resize_clear(1 << 20);
            self.insts.resize_clear(1 << 21);
            self.trims.resize_clear(1 << 16);
            return true;
        }
        if size >= (8 << 20) {
            self.widen_windows();
            return true;
        }
        false
    }

    /// Compact L3-friendly table reservation for parallel workers (avoids thrashing shared L3 cache
    /// and eliminates massive concurrent 4KB page-fault contention).
    pub fn reserve_for_worker(&mut self, retention_limit: usize) -> bool {
        if retention_limit < 64_000 {
            return false;
        }
        // `retained()` counts spines + evals + envs + checked + inferred + verdicts + closures.
        // Sizing with headroom keeps every table strictly below its grow threshold until reset,
        // eliminating mid-cycle 4x reallocs and `recycle_capped` munmap/mmap page-fault churn.
        let envs_cap = ((retention_limit * 2) / 3)
            .next_power_of_two()
            .clamp(1 << 14, 1 << 20);
        let spines_cap = (retention_limit / 2)
            .next_power_of_two()
            .clamp(1 << 14, 1 << 21);
        let mid_cap = (retention_limit / 4)
            .next_power_of_two()
            .clamp(1 << 13, 1 << 20);
        let small_cap = (retention_limit / 8)
            .next_power_of_two()
            .clamp(1 << 12, 1 << 19);
        self.envs.reserve_empty(envs_cap);
        self.spines.reserve_empty(spines_cap);
        self.evals.reserve_empty(mid_cap);
        self.closures.reserve_empty(mid_cap);
        self.verdicts.reserve_empty(1 << 12);
        self.checked.reserve_empty(small_cap);
        self.inferred.reserve_empty(small_cap >> 1);
        self.consts
            .reserve_empty((small_cap >> 2).clamp(1 << 12, 1 << 17));
        self.agrees.resize_clear(1 << 17);
        self.infer_agrees.resize_clear(1 << 17);
        self.heads.resize_clear(1 << 16);
        self.insts.resize_clear(1 << 17);
        self.trims.resize_clear(1 << 15);
        true
    }
}
