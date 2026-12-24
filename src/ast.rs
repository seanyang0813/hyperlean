use std::collections::HashMap;

/// Content-addressed canonical slab IDs (never raw `lean4export` integers).
pub type NameId = u32;
pub type LevelId = u32;
pub type ExprId = u32;
pub type LitId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TermTag {
    Bound = 0,
    Sort = 1,
    Const = 2,
    App = 3,
    Lam = 4,
    Pi = 5,
    Let = 6,
    Proj = 7,
    NatLit = 8,
    StrLit = 9,
    Annot = 10,
    ByteArrayLit = 11,
}

pub const FLAG_CLOSED: u8 = 0x01;
pub const FLAG_LEVELDEP: u8 = 0x02;
pub const FLAG_READSZERO: u8 = 0x04;
pub const SPINE_LIMIT: u8 = 0x1f;

/// Compact 16-byte AST node (4 per 64-byte cache line), indexed directly by dense NodeId (1-based; 0 = invalid).
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Node {
    pub tag: TermTag,
    /// Bits 0..2: CLOSED | LEVELDEP | READSZERO.
    /// Bits 3..7: short application spine length (saturated at 31).
    pub flags: u8,
    /// Number of function-position references to this App prefix (saturated at 2).
    pub uses: u8,
    /// Free de Bruijn variable support saturated at `u8::MAX` (255 => exact value in `SharedEnv::deep_supports`).
    pub support_sat: u8,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

impl Node {
    #[inline(always)]
    pub fn new(tag: TermTag, a: u32, b: u32, c: u32) -> Self {
        Self {
            tag,
            flags: 0,
            uses: 0,
            support_sat: 0,
            a,
            b,
            c,
        }
    }

    #[inline(always)]
    pub fn is_closed(self) -> bool {
        (self.flags & FLAG_CLOSED) != 0
    }

    #[inline(always)]
    pub fn is_level_dep(self) -> bool {
        (self.flags & FLAG_LEVELDEP) != 0
    }

    #[inline(always)]
    pub fn reads_zero(self) -> bool {
        (self.flags & FLAG_READSZERO) != 0
    }

    #[inline(always)]
    pub fn short_spine_len(self) -> u8 {
        self.flags >> 3
    }
}

/// Cold per-expression facts (16 bytes), kept separate from `Node` so hot traversals stay compact.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct ExprFacts {
    pub mask: u64,
    pub support: u32,
    pub level_dep: bool,
}

impl ExprFacts {
    #[inline(always)]
    pub fn under_binder(self) -> u64 {
        (self.mask >> 1) | (((self.support > 64) as u64) << 63)
    }

    #[inline(always)]
    pub fn to_flags(self) -> u8 {
        (if self.support == 0 { FLAG_CLOSED } else { 0 })
            | (if self.level_dep { FLAG_LEVELDEP } else { 0 })
            | (if (self.mask & 1) != 0 {
                FLAG_READSZERO
            } else {
                0
            })
    }
}

/// Unfolding hint height: 0 = opaque, regular(h) => h + 1, abbrev => u32::MAX.
pub const HINT_OPAQUE: u32 = 0;
pub const HINT_ABBREV: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
pub struct Declaration {
    pub params_id: u32, // interned name list ID in LevelStore
    pub ty: u32,        // NodeId (1-based)
    pub body: u32,      // NodeId (1-based), 0 if opaque/axiom/thm/ctor/ind/rec/quot
    pub height: u32,    // 0 = opaque, 1..u32::MAX-1 = regular(h)+1, u32::MAX = abbrev
    pub seq: u32,       // 1-based declaration sequence number for parallel visibility
}

#[derive(Clone, Debug)]
pub struct ComputationRule {
    pub ctor_id: u32,
    pub nfields: u32,
    pub rhs: u32, // NodeId
    pub ctor_params: u32,
    pub minor: u32,
    /// When each recursive call simply recurses on a direct field at same params & motives,
    /// store `(0-based field_idx, target_rec_name)` pairs for direct minor application (fast path).
    pub direct_rec_fields: Option<Vec<(u32, u32)>>,
}

#[derive(Clone, Debug)]
pub struct RecInfo {
    pub nparams: u32,
    pub nmotives: u32,
    pub nindices: u32,
    pub nminors: u32,
    pub k: bool,
    pub has_large_elim: bool,
    pub major_family: u32,
    pub rules: Vec<ComputationRule>,
}

impl RecInfo {
    #[inline(always)]
    pub fn find_rule(&self, ctor_id: u32) -> Option<&ComputationRule> {
        // Almost all inductives have 1..8 constructors; linear scan beats HashMap.
        self.rules.iter().find(|r| r.ctor_id == ctor_id)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct StructInfo {
    pub ctor: u32,
    pub nparams: u32,
    pub nindices: u32,
    pub nfields: u32,
    pub indexed: bool,
    pub recursive: bool,
    /// A Prop structure that eliminates into every sort (all fields are proofs/params).
    pub proof_eta: bool,
    /// Export format 3.2.0 explicit `hasProjections` flag (always true for 1-ctor in 3.1.0).
    pub has_projections: bool,
    /// Export format 3.2.0 explicit `hasEta` flag (`!recursive && !indexed` in 3.1.0).
    pub has_eta: bool,
    /// True when declared with explicit export format 3.2.0 feature flags.
    pub flagged: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct CtorMeta {
    pub family: u32,
    pub nparams: u32,
    pub nfields: u32,
    /// True when the inductive family's sort is provably nonzero (`Type u`, never `Prop`).
    pub non_prop: bool,
}

#[derive(Clone, Debug)]
pub struct FamilyMeta {
    pub nparams: u32,
    pub nindices: u32,
    pub ctors: Vec<u32>,
    pub all: Vec<u32>,
}

/// Direct flat-array lookup table indexed by dense NameId (`u32`).
/// Zero hashing on every delta/recursor/constructor/structure lookup!
pub struct NameTable<T> {
    slots: Vec<Option<T>>,
}

impl<T> NameTable<T> {
    pub fn new() -> Self {
        Self {
            slots: Vec::with_capacity(4096),
        }
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> Option<&T> {
        let i = id as usize;
        if i < self.slots.len() {
            unsafe { self.slots.get_unchecked(i).as_ref() }
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn contains(&self, id: u32) -> bool {
        self.get(id).is_some()
    }

    #[inline]
    pub fn insert(&mut self, id: u32, val: T) {
        let i = id as usize;
        if i >= self.slots.len() {
            let new_len = (i + 1).max(self.slots.len() * 2).max(64);
            self.slots.resize_with(new_len, || None);
        }
        unsafe {
            *self.slots.get_unchecked_mut(i) = Some(val);
        }
    }

    pub fn clear(&mut self) {
        self.slots.clear();
    }

    pub fn iter(&self) -> impl Iterator<Item = (u32, &T)> {
        self.slots
            .iter()
            .enumerate()
            .filter_map(|(i, v)| v.as_ref().map(|x| (i as u32, x)))
    }
}

/// Compact sparse lookup table indexed by dense NameId (`u32`), storing only 4 bytes (`u32`) per
/// NameId (`0` = empty, `idx + 1` into dense `items: Vec<T>`). Eliminates ~100 MiB of sparse `None`
/// padding for `RecInfo`/`StructInfo`/`CtorMeta`/`FamilyMeta` on large files like `big-proof`.
pub struct IndexedNameTable<T> {
    indices: Vec<u32>,
    items: Vec<T>,
}

impl<T> IndexedNameTable<T> {
    pub fn new() -> Self {
        Self {
            indices: Vec::with_capacity(4096),
            items: Vec::with_capacity(256),
        }
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> Option<&T> {
        let i = id as usize;
        if i < self.indices.len() {
            let slot = unsafe { *self.indices.get_unchecked(i) };
            if slot != 0 {
                return Some(unsafe { self.items.get_unchecked((slot - 1) as usize) });
            }
        }
        None
    }

    #[inline(always)]
    pub fn contains(&self, id: u32) -> bool {
        let i = id as usize;
        i < self.indices.len() && unsafe { *self.indices.get_unchecked(i) } != 0
    }

    #[inline]
    pub fn insert(&mut self, id: u32, val: T) {
        let i = id as usize;
        if i >= self.indices.len() {
            let new_len = (i + 1).max(self.indices.len() * 2).max(64);
            self.indices.resize(new_len, 0);
        }
        let cur = unsafe { *self.indices.get_unchecked(i) };
        if cur != 0 {
            self.items[(cur - 1) as usize] = val;
        } else {
            let idx = self.items.len() as u32 + 1;
            self.items.push(val);
            unsafe {
                *self.indices.get_unchecked_mut(i) = idx;
            }
        }
    }

    pub fn clear(&mut self) {
        self.indices.clear();
        self.items.clear();
    }
}

/// Dense-first ID mapping for export IDs (`in`, `il`, `ie`).
/// Sequential IDs `0, 1, 2, ...` hit the `key < first_gap` fast path with ZERO HashMap lookups!
#[derive(Clone)]
pub struct DenseIdMap {
    pub dense_len: u32,
    pub sparse: HashMap<u32, u32>,
}

impl DenseIdMap {
    pub fn new() -> Self {
        Self {
            dense_len: 0,
            sparse: HashMap::new(),
        }
    }

    #[inline(always)]
    pub fn lookup(&self, raw: u32) -> Option<u32> {
        if raw < self.dense_len {
            return Some(raw);
        }
        self.lookup_sparse(raw)
    }

    #[cold]
    #[inline(never)]
    fn lookup_sparse(&self, raw: u32) -> Option<u32> {
        if self.sparse.is_empty() {
            None
        } else {
            self.sparse.get(&raw).copied()
        }
    }

    /// Register `raw` mapping to `internal_idx` (which equals `dense_len` when sequential).
    /// Returns `false` if duplicate export ID.
    #[inline(always)]
    pub fn register(&mut self, raw: u32, internal_idx: u32) -> bool {
        if raw == self.dense_len && self.sparse.is_empty() && raw == internal_idx {
            self.dense_len = raw + 1;
            return true;
        }
        self.register_sparse(raw, internal_idx)
    }

    #[cold]
    #[inline(never)]
    fn register_sparse(&mut self, raw: u32, internal_idx: u32) -> bool {
        if raw < self.dense_len {
            return false;
        }
        if self.sparse.contains_key(&raw) {
            return false;
        }
        self.sparse.insert(raw, internal_idx);
        true
    }
}
