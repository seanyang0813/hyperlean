use crate::name::fast_hash_u64;
use crate::tables::{mix_key, Memo64};

pub const LEVEL_ZERO: u32 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum LevelTag {
    Zero = 0,
    Succ = 1,
    Max = 2,
    IMax = 3,
    Param = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct LevelNode {
    pub tag: LevelTag,
    pub has_param: bool,
    pub a: u32,
    pub b: u32,
}

/// Dense universe level store with canonical constructors and exact semantic equivalence (`ueq`).
#[derive(Clone)]
pub struct LevelStore {
    pub nodes: Vec<LevelNode>,
    pub successors: Vec<u32>,
    /// Open-addressing intern table for (tag, a, b) -> level_id.
    intern_keys: Vec<u64>,
    intern_vals: Vec<u32>,
    intern_count: usize,
    /// Memoized equalities for distinct level IDs: (min(a,b) << 32 | max(a,b)) -> 1 (false) / 2 (true).
    eq_cache: Memo64,
    /// Interned level lists (flat slice pool + open addressing).
    pub list_data: Vec<u32>,
    pub list_ranges: Vec<(u32, u32)>, // (start, len), ID 0 = empty list []
    list_table_id: Vec<u32>,
    list_table_hash: Vec<u32>,
    list_count: usize,
    /// Interned universe substitutions: (params_id, levels_id) -> sub_id (0 = identity sub).
    pub substs: Vec<(u32, u32)>,
    subst_map: Memo64, // (params_id << 32 | levels_id) -> sub_id + 1
    /// Memoized level instantiation: (level_id << 32 | sub_id) -> level_id + 1.
    inst_level_cache: Memo64,
    /// Memoized level-list instantiation: (list_id << 32 | sub_id) -> list_id + 1.
    inst_list_cache: Memo64,
}

impl LevelStore {
    pub fn new() -> Self {
        let mut s = Self {
            nodes: Vec::with_capacity(512),
            successors: Vec::with_capacity(512),
            intern_keys: vec![0; 1024],
            intern_vals: vec![0; 1024],
            intern_count: 0,
            eq_cache: Memo64::new(256),
            list_data: Vec::with_capacity(1024),
            list_ranges: Vec::with_capacity(512),
            list_table_id: vec![0; 1024],
            list_table_hash: vec![0; 1024],
            list_count: 0,
            substs: Vec::with_capacity(256),
            subst_map: Memo64::new(512),
            inst_level_cache: Memo64::new(1024),
            inst_list_cache: Memo64::new(1024),
        };
        // Level 0 = Zero
        s.nodes.push(LevelNode {
            tag: LevelTag::Zero,
            has_param: false,
            a: 0,
            b: 0,
        });
        s.successors.push(0);
        // Level list 0 = []
        s.list_ranges.push((0, 0));
        // Sub 0 = identity substitution
        s.substs.push((0, 0));
        s
    }

    pub fn clone_for_worker(&self) -> Self {
        Self {
            nodes: self.nodes.clone(),
            successors: self.successors.clone(),
            intern_keys: self.intern_keys.clone(),
            intern_vals: self.intern_vals.clone(),
            intern_count: self.intern_count,
            eq_cache: Memo64::new(256),
            list_data: self.list_data.clone(),
            list_ranges: self.list_ranges.clone(),
            list_table_id: self.list_table_id.clone(),
            list_table_hash: self.list_table_hash.clone(),
            list_count: self.list_count,
            substs: self.substs.clone(),
            subst_map: self.subst_map.clone(),
            inst_level_cache: Memo64::new(1024),
            inst_list_cache: Memo64::new(1024),
        }
    }

    #[inline(always)]
    pub fn has_param(&self, id: u32) -> bool {
        unsafe { self.nodes.get_unchecked(id as usize).has_param }
    }

    #[inline(always)]
    pub fn list_slice(&self, list_id: u32) -> &[u32] {
        let (start, len) = unsafe { *self.list_ranges.get_unchecked(list_id as usize) };
        unsafe {
            self.list_data
                .get_unchecked(start as usize..start as usize + len as usize)
        }
    }

    #[inline(always)]
    pub fn list_has_param(&self, list_id: u32) -> bool {
        for &l in self.list_slice(list_id) {
            if self.has_param(l) {
                return true;
            }
        }
        false
    }

    pub fn level_mentions_param(&self, id: u32, param_name: u32) -> bool {
        let n = unsafe { *self.nodes.get_unchecked(id as usize) };
        if !n.has_param {
            return false;
        }
        match n.tag {
            LevelTag::Param => n.a == param_name,
            LevelTag::Succ => self.level_mentions_param(n.a, param_name),
            LevelTag::Max | LevelTag::IMax => {
                self.level_mentions_param(n.a, param_name)
                    || self.level_mentions_param(n.b, param_name)
            }
            LevelTag::Zero => false,
        }
    }

    pub fn list_mentions_param(&self, list_id: u32, param_name: u32) -> bool {
        for &l in self.list_slice(list_id) {
            if self.level_mentions_param(l, param_name) {
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn sub_mentions_param(&self, sub_id: u32, param_name: u32) -> bool {
        if sub_id == 0 {
            return false;
        }
        let (_, levels_id) = unsafe { *self.substs.get_unchecked(sub_id as usize) };
        self.list_mentions_param(levels_id, param_name)
    }

    #[inline(always)]
    pub fn is_definitely_nonzero(&self, id: u32) -> bool {
        let n = unsafe { *self.nodes.get_unchecked(id as usize) };
        match n.tag {
            LevelTag::Succ => true,
            LevelTag::Max => self.is_definitely_nonzero(n.a) || self.is_definitely_nonzero(n.b),
            LevelTag::IMax => self.is_definitely_nonzero(n.b),
            LevelTag::Zero | LevelTag::Param => false,
        }
    }

    /// Canonical level offset split: returns (base_id, offset) where id == succ^offset(base_id).
    #[inline(always)]
    fn split_offset(&self, mut id: u32) -> (u32, u32) {
        let mut off = 0u32;
        loop {
            let n = unsafe { *self.nodes.get_unchecked(id as usize) };
            if n.tag == LevelTag::Succ {
                id = n.a;
                off += 1;
            } else {
                return (id, off);
            }
        }
    }

    #[inline(always)]
    pub fn add_offset(&mut self, mut id: u32, k: u32) -> u32 {
        for _ in 0..k {
            id = self.mk_succ(id);
        }
        id
    }

    #[inline]
    pub fn mk_succ(&mut self, a: u32) -> u32 {
        let s = unsafe { *self.successors.get_unchecked(a as usize) };
        if s != 0 {
            return s;
        }
        let hp = self.has_param(a);
        let id = self.push_node(LevelNode {
            tag: LevelTag::Succ,
            has_param: hp,
            a,
            b: 0,
        });
        unsafe {
            *self.successors.get_unchecked_mut(a as usize) = id;
        }
        id
    }

    pub fn mk_param(&mut self, name_id: u32) -> u32 {
        self.intern_node(LevelTag::Param, name_id, 0, true)
    }

    pub fn mk_max(&mut self, a: u32, b: u32) -> u32 {
        if a == b {
            return a;
        }
        if a == LEVEL_ZERO {
            return b;
        }
        if b == LEVEL_ZERO {
            return a;
        }
        let (ba, oa) = self.split_offset(a);
        let (bb, ob) = self.split_offset(b);
        if ba == bb {
            return if oa >= ob { a } else { b };
        }
        if ba == LEVEL_ZERO && oa <= ob {
            return b;
        }
        if bb == LEVEL_ZERO && ob <= oa {
            return a;
        }
        if oa > 0 && ob > 0 {
            let m = oa.min(ob);
            let a1 = self.add_offset(ba, oa - m);
            let b1 = self.add_offset(bb, ob - m);
            let inner = self.mk_max(a1, b1);
            return self.add_offset(inner, m);
        }
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        let hp = self.has_param(x) || self.has_param(y);
        self.intern_node(LevelTag::Max, x, y, hp)
    }

    pub fn mk_imax(&mut self, a: u32, b: u32) -> u32 {
        if b == LEVEL_ZERO {
            return LEVEL_ZERO;
        }
        if self.is_definitely_nonzero(b) {
            return self.mk_max(a, b);
        }
        if a == LEVEL_ZERO {
            return b;
        }
        if a == b {
            return a;
        }
        // imax(a, max(b1, b2)) -> max(imax(a, b1), imax(a, b2))
        let nb = unsafe { *self.nodes.get_unchecked(b as usize) };
        if nb.tag == LevelTag::Max {
            let x = self.mk_imax(a, nb.a);
            let y = self.mk_imax(a, nb.b);
            return self.mk_max(x, y);
        }
        if nb.tag == LevelTag::IMax {
            let m = self.mk_max(a, nb.a);
            return self.mk_imax(m, nb.b);
        }
        let hp = self.has_param(a) || self.has_param(b);
        self.intern_node(LevelTag::IMax, a, b, hp)
    }

    fn push_node(&mut self, node: LevelNode) -> u32 {
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        self.successors.push(0);
        id
    }

    fn intern_node(&mut self, tag: LevelTag, a: u32, b: u32, has_param: bool) -> u32 {
        // Pack key uniquely into u64? a and b are < 2^28, tag is 3 bits -> 3 + 28 + 28 = 59 bits!
        // Always non-zero because tag != Zero (tag >= 1).
        debug_assert!(a < (1 << 29) && b < (1 << 29));
        let key = ((tag as u64) << 58) | ((a as u64) << 29) | (b as u64);
        if (self.intern_count + 1) * 2 >= self.intern_keys.len() {
            self.grow_intern();
        }
        let mask = self.intern_keys.len() - 1;
        let mut idx = (fast_hash_u64(key) as usize) & mask;
        loop {
            let k = unsafe { *self.intern_keys.get_unchecked(idx) };
            if k == key {
                return unsafe { *self.intern_vals.get_unchecked(idx) };
            }
            if k == 0 {
                let id = self.push_node(LevelNode {
                    tag,
                    has_param,
                    a,
                    b,
                });
                unsafe {
                    *self.intern_keys.get_unchecked_mut(idx) = key;
                    *self.intern_vals.get_unchecked_mut(idx) = id;
                }
                self.intern_count += 1;
                return id;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    fn grow_intern(&mut self) {
        let new_cap = self.intern_keys.len() * 2;
        let mask = new_cap - 1;
        let mut nk = vec![0u64; new_cap];
        let mut nv = vec![0u32; new_cap];
        for i in 0..self.intern_keys.len() {
            let k = self.intern_keys[i];
            if k == 0 {
                continue;
            }
            let mut idx = (fast_hash_u64(k) as usize) & mask;
            while nk[idx] != 0 {
                idx = (idx + 1) & mask;
            }
            nk[idx] = k;
            nv[idx] = self.intern_vals[i];
        }
        self.intern_keys = nk;
        self.intern_vals = nv;
    }

    pub fn intern_list(&mut self, items: &[u32]) -> u32 {
        if items.is_empty() {
            return 0;
        }
        let mut h64 = (items.len() as u64).wrapping_mul(0x9e3779b97f4a7c15);
        for &x in items {
            h64 = (h64 ^ (x as u64)).wrapping_mul(0x517cc1b727220a95);
        }
        h64 ^= h64 >> 32;
        let h32 = (h64 >> 32) as u32;
        if (self.list_count + 1) * 2 >= self.list_table_id.len() {
            self.grow_lists();
        }
        let mask = self.list_table_id.len() - 1;
        let mut idx = (h64 as usize) & mask;
        loop {
            let id = unsafe { *self.list_table_id.get_unchecked(idx) };
            if id == 0 {
                let new_id = self.list_ranges.len() as u32;
                let start = self.list_data.len() as u32;
                self.list_data.extend_from_slice(items);
                self.list_ranges.push((start, items.len() as u32));
                unsafe {
                    *self.list_table_id.get_unchecked_mut(idx) = new_id;
                    *self.list_table_hash.get_unchecked_mut(idx) = h32;
                }
                self.list_count += 1;
                return new_id;
            }
            if unsafe { *self.list_table_hash.get_unchecked(idx) } == h32
                && self.list_slice(id) == items
            {
                return id;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    fn grow_lists(&mut self) {
        let new_cap = self.list_table_id.len() * 2;
        let mask = new_cap - 1;
        let mut nid = vec![0u32; new_cap];
        let mut nh = vec![0u32; new_cap];
        for i in 0..self.list_table_id.len() {
            let id = self.list_table_id[i];
            if id == 0 {
                continue;
            }
            let items = self.list_slice(id);
            let mut h64 = (items.len() as u64).wrapping_mul(0x9e3779b97f4a7c15);
            for &x in items {
                h64 = (h64 ^ (x as u64)).wrapping_mul(0x517cc1b727220a95);
            }
            h64 ^= h64 >> 32;
            let h32 = (h64 >> 32) as u32;
            let mut idx = (h64 as usize) & mask;
            while nid[idx] != 0 {
                idx = (idx + 1) & mask;
            }
            nid[idx] = id;
            nh[idx] = h32;
        }
        self.list_table_id = nid;
        self.list_table_hash = nh;
    }

    pub fn intern_sub(&mut self, params_id: u32, levels_id: u32) -> u32 {
        if params_id == 0 || levels_id == 0 {
            return 0;
        }
        // Check if identity substitution (params[i] == Param(levels[i]))
        let ps = self.list_slice(params_id);
        let ls = self.list_slice(levels_id);
        if ps.len() == ls.len() {
            let mut is_id = true;
            for i in 0..ps.len() {
                let n = self.nodes[ls[i] as usize];
                if n.tag != LevelTag::Param || n.a != ps[i] {
                    is_id = false;
                    break;
                }
            }
            if is_id {
                return 0;
            }
        }
        let key = ((params_id as u64) << 32) | (levels_id as u64);
        let h = mix_key(key);
        let known = self.subst_map.get(key, h);
        if known != 0 {
            return (known - 1) as u32;
        }
        let id = self.substs.len() as u32;
        self.substs.push((params_id, levels_id));
        self.subst_map.put(key, h, (id as u64) + 1);
        id
    }

    #[inline(always)]
    pub fn inst_level(&mut self, level_id: u32, sub_id: u32) -> u32 {
        if sub_id == 0 || !self.has_param(level_id) {
            return level_id;
        }
        let key = ((level_id as u64) << 32) | (sub_id as u64);
        let h = mix_key(key);
        let known = self.inst_level_cache.get(key, h);
        if known != 0 {
            return (known - 1) as u32;
        }
        let res = self.inst_level_uncached(level_id, sub_id);
        self.inst_level_cache.put(key, h, (res as u64) + 1);
        res
    }

    fn inst_level_uncached(&mut self, level_id: u32, sub_id: u32) -> u32 {
        let n = self.nodes[level_id as usize];
        match n.tag {
            LevelTag::Zero => LEVEL_ZERO,
            LevelTag::Param => {
                let (params_id, levels_id) = self.substs[sub_id as usize];
                let ps = self.list_slice(params_id);
                let ls = self.list_slice(levels_id);
                for i in 0..ps.len().min(ls.len()) {
                    if ps[i] == n.a {
                        return ls[i];
                    }
                }
                level_id
            }
            LevelTag::Succ => {
                let a = self.inst_level(n.a, sub_id);
                self.mk_succ(a)
            }
            LevelTag::Max => {
                let a = self.inst_level(n.a, sub_id);
                let b = self.inst_level(n.b, sub_id);
                self.mk_max(a, b)
            }
            LevelTag::IMax => {
                let a = self.inst_level(n.a, sub_id);
                let b = self.inst_level(n.b, sub_id);
                self.mk_imax(a, b)
            }
        }
    }

    #[inline(always)]
    pub fn inst_list(&mut self, list_id: u32, sub_id: u32) -> u32 {
        if sub_id == 0 || list_id == 0 {
            return list_id;
        }
        let key = ((list_id as u64) << 32) | (sub_id as u64);
        let h = mix_key(key);
        let known = self.inst_list_cache.get(key, h);
        if known != 0 {
            return (known - 1) as u32;
        }
        let (start, len) = self.list_ranges[list_id as usize];
        let mut out = [0u32; 8];
        let mut out_vec = Vec::new();
        let mut changed = false;
        let n = len as usize;
        if n <= 8 {
            for i in 0..n {
                let l = self.list_data[start as usize + i];
                let l2 = self.inst_level(l, sub_id);
                if l2 != l {
                    changed = true;
                }
                out[i] = l2;
            }
            let res = if changed {
                self.intern_list(&out[..n])
            } else {
                list_id
            };
            self.inst_list_cache.put(key, h, (res as u64) + 1);
            return res;
        }
        out_vec.reserve(n);
        for i in 0..n {
            let l = self.list_data[start as usize + i];
            let l2 = self.inst_level(l, sub_id);
            if l2 != l {
                changed = true;
            }
            out_vec.push(l2);
        }
        let res = if changed {
            self.intern_list(&out_vec)
        } else {
            list_id
        };
        self.inst_list_cache.put(key, h, (res as u64) + 1);
        res
    }

    /// Exact semantic equality of two universe levels (handles `imax` absorption & case splitting).
    #[inline(always)]
    pub fn ueq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        self.ueq_slow(a, b)
    }

    #[cold]
    #[inline(never)]
    fn ueq_slow(&mut self, a: u32, b: u32) -> bool {
        if a == LEVEL_ZERO || b == LEVEL_ZERO {
            return false;
        }
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        let key = ((x as u64) << 32) | (y as u64);
        let h = mix_key(key);
        let known = self.eq_cache.get(key, h);
        if known != 0 {
            return known == 2;
        }
        // Polynomial fast path: flatten top-level `Max` trees into sorted canonical `(base, offset)`
        // atom lists. If identical, `a == b` in O(N log N) with zero `imax` case splits!
        let mut la = Vec::new();
        let mut lb = Vec::new();
        self.flatten_max_atoms(a, 0, &mut la);
        self.flatten_max_atoms(b, 0, &mut lb);
        let r = if la == lb {
            true
        } else {
            self.ule_atoms(&la, &lb) && self.ule_atoms(&lb, &la)
        };
        self.eq_cache.put(key, h, if r { 2 } else { 1 });
        r
    }

    /// Flatten `id + offset` across `Succ` and `Max` into a canonical sorted, deduplicated
    /// list of `(base_id, offset)` atoms (keeping highest offset per `base_id` and dropping
    /// subsumed `LEVEL_ZERO` constants).
    fn flatten_max_atoms(&self, id: u32, offset: u32, out: &mut Vec<(u32, u32)>) {
        let mut stack = vec![(id, offset)];
        while let Some((cur, off)) = stack.pop() {
            let n = self.nodes[cur as usize];
            match n.tag {
                LevelTag::Succ => stack.push((n.a, off + 1)),
                LevelTag::Max => {
                    stack.push((n.b, off));
                    stack.push((n.a, off));
                }
                _ => out.push((cur, off)),
            }
        }
        out.sort_unstable();
        // Deduplicate by base_id, keeping maximum offset (since sorted ascending, last wins)
        let mut w = 0usize;
        for i in 0..out.len() {
            if w > 0 && out[w - 1].0 == out[i].0 {
                out[w - 1].1 = out[i].1;
            } else {
                out[w] = out[i];
                w += 1;
            }
        }
        out.truncate(w);
        // Drop (LEVEL_ZERO, zk) if subsumed by any non-zero, non-IMax atom with offset >= zk
        if let Some(pos) = out.iter().position(|x| x.0 == LEVEL_ZERO) {
            let zk = out[pos].1;
            if out.iter().any(|&(b, k)| {
                b != LEVEL_ZERO && self.nodes[b as usize].tag != LevelTag::IMax && k >= zk
            }) {
                out.remove(pos);
            }
        }
    }

    /// Check `max(la) <= max(lb)` componentwise: `∀ (ai, oa) ∈ la, ai + oa <= max(lb)`.
    fn ule_atoms(&self, la: &[(u32, u32)], lb: &[(u32, u32)]) -> bool {
        let mut assumptions = Vec::new();
        for &(ai, oa) in la {
            if !self.ule_single_atom(ai, oa, lb, &mut assumptions) {
                return false;
            }
        }
        true
    }

    /// Check `ai + oa <= max(lb)` under `assumptions`, splitting ONLY on `imax` params needed for
    /// this single atom (never unrelated `imax`es from other components of `la` or `lb`).
    fn ule_single_atom(
        &self,
        ai: u32,
        oa: u32,
        lb: &[(u32, u32)],
        assumptions: &mut Vec<(u32, i32)>,
    ) -> bool {
        // O(log K) direct syntactic domination check when no assumptions are active
        if assumptions.is_empty() {
            if let Ok(idx) = lb.binary_search_by_key(&ai, |x| x.0) {
                if oa <= lb[idx].1 {
                    return true;
                }
            }
            if ai == LEVEL_ZERO && lb.iter().any(|&(bj, ob)| {
                self.nodes[bj as usize].tag != LevelTag::IMax && oa <= ob
            }) {
                return true;
            }
        }
        // Evaluate LHS atom `ai + oa` under current assumptions
        let lhs = match self.uform(ai, assumptions, oa) {
            Ok(atoms) => atoms,
            Err(p) => {
                assumptions.push((p, -1));
                let ok0 = self.ule_single_atom(ai, oa, lb, assumptions);
                assumptions.pop();
                if !ok0 {
                    return false;
                }
                assumptions.push((p, 1));
                let ok1 = self.ule_single_atom(ai, oa, lb, assumptions);
                assumptions.pop();
                return ok1;
            }
        };
        // Now `lhs` is a flat list of `(param_or_0, coeff)` with NO unresolved `imax`.
        // `max(lhs) <= max(lb)` iff every `(lp, lk) ∈ lhs` is dominated by `max(lb)` under `assumptions`.
        for (lp, lk) in lhs {
            if !self.ule_simple_term(lp, lk, lb, assumptions) {
                return false;
            }
        }
        true
    }

    /// Check `lp + lk <= max(lb)` under `assumptions` (where `lp == 0` means constant `lk`,
    /// otherwise `Param(lp) + lk`). Only splits `imax` params of `lb` entries that can actually
    /// contribute to `lp` or `lk`!
    fn ule_simple_term(
        &self,
        lp: u32,
        lk: u32,
        lb: &[(u32, u32)],
        assumptions: &mut Vec<(u32, i32)>,
    ) -> bool {
        if lp == 0 && lk == 0 {
            return true;
        }
        let mut split_candidate: Option<u32> = None;
        for &(bj, ob) in lb {
            match self.uform(bj, assumptions, ob) {
                Ok(ratoms) => {
                    for &(rp, rk) in &ratoms {
                        if (lp == 0 && rk >= lk) || (rp == lp && rk >= lk) {
                            return true;
                        }
                    }
                }
                Err(p) => {
                    // Only consider splitting on `p` if `bj` could possibly dominate `(lp, lk)`
                    if split_candidate.is_none()
                        && (lp == 0 || self.level_mentions_param(bj, lp))
                    {
                        split_candidate = Some(p);
                    }
                }
            }
        }
        if let Some(p) = split_candidate {
            assumptions.push((p, -1));
            let (lp0, lk0) = if p == lp { (0, lk) } else { (lp, lk) };
            let ok0 = self.ule_simple_term(lp0, lk0, lb, assumptions);
            assumptions.pop();
            if !ok0 {
                return false;
            }
            assumptions.push((p, 1));
            let (lp1, lk1) = if p == lp { (lp, lk + 1) } else { (lp, lk) };
            let ok1 = self.ule_simple_term(lp1, lk1, lb, assumptions);
            assumptions.pop();
            return ok1;
        }
        false
    }

    /// Complete universe level comparison `a <= b`, i.e. `max(a, b) == b`.
    #[inline]
    pub fn ule(&mut self, a: u32, b: u32) -> bool {
        if a == LEVEL_ZERO || a == b {
            return true;
        }
        let mut la = Vec::new();
        let mut lb = Vec::new();
        self.flatten_max_atoms(a, 0, &mut la);
        self.flatten_max_atoms(b, 0, &mut lb);
        self.ule_atoms(&la, &lb)
    }

    /// Complete check for whether level `id` is strictly positive (`>= 1`) under all assignments.
    #[inline]
    pub fn is_never_zero(&mut self, id: u32) -> bool {
        if self.is_definitely_nonzero(id) {
            return true;
        }
        let one = self.mk_succ(LEVEL_ZERO);
        self.ule(one, id)
    }

    pub fn lists_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let (sa, la) = self.list_ranges[a as usize];
        let (sb, lb) = self.list_ranges[b as usize];
        if la != lb {
            return false;
        }
        for i in 0..la as usize {
            let x = self.list_data[sa as usize + i];
            let y = self.list_data[sb as usize + i];
            if !self.ueq(x, y) {
                return false;
            }
        }
        true
    }

    /// Evaluates level `id + offset` under `assumptions` (`p -> -1` means `p = 0`, `p -> 1` means `p >= 1`).
    /// Returns `Ok(atoms)` where `atoms` is a list of `(param_or_0, coeff)` (with 0-atom dropped if subsumed),
    /// or `Err(param)` if an `imax` needs to case-split on `param`.
    fn uform(
        &self,
        id: u32,
        assumptions: &[(u32, i32)],
        offset: u32,
    ) -> Result<Vec<(u32, u32)>, u32> {
        let n = self.nodes[id as usize];
        match n.tag {
            LevelTag::Zero => Ok(vec![(0, offset)]),
            LevelTag::Param => {
                let sign = assumptions
                    .iter()
                    .rev()
                    .find(|&&(p, _)| p == n.a)
                    .map(|&(_, s)| s)
                    .unwrap_or(0);
                if sign < 0 {
                    Ok(vec![(0, offset)])
                } else {
                    Ok(vec![(n.a, offset + sign as u32)])
                }
            }
            LevelTag::Succ => self.uform(n.a, assumptions, offset + 1),
            LevelTag::Max | LevelTag::IMax => {
                let right = self.uform(n.b, assumptions, 0)?;
                if n.tag == LevelTag::IMax && right.iter().all(|&(_, k)| k == 0) {
                    for &(p, _) in &right {
                        if p != 0 {
                            return Err(p);
                        }
                    }
                    return Ok(vec![(0, offset)]);
                }
                let mut left = self.uform(n.a, assumptions, offset)?;
                for (p, k) in right {
                    let val = k + offset;
                    if let Some(slot) = left.iter_mut().find(|x| x.0 == p) {
                        if val > slot.1 {
                            slot.1 = val;
                        }
                    } else {
                        left.push((p, val));
                    }
                }
                // Drop zero atom if subsumed by any param atom with k >= zero_k
                if let Some(pos) = left.iter().position(|x| x.0 == 0) {
                    let zk = left[pos].1;
                    if left.iter().any(|&(p, k)| p != 0 && k >= zk) {
                        left.swap_remove(pos);
                    }
                }
                Ok(left)
            }
        }
    }

    /// Check that all params appearing in `level_id` are in `allowed_params` (sorted or small slice).
    pub fn check_params(&self, level_id: u32, allowed: &[u32]) -> bool {
        if !self.has_param(level_id) {
            return true;
        }
        let n = self.nodes[level_id as usize];
        match n.tag {
            LevelTag::Zero => true,
            LevelTag::Param => allowed.contains(&n.a),
            LevelTag::Succ => self.check_params(n.a, allowed),
            LevelTag::Max | LevelTag::IMax => {
                self.check_params(n.a, allowed) && self.check_params(n.b, allowed)
            }
        }
    }

    pub fn list_check_params(&self, list_id: u32, allowed: &[u32]) -> bool {
        let (start, len) = self.list_ranges[list_id as usize];
        for i in 0..len as usize {
            if !self.check_params(self.list_data[start as usize + i], allowed) {
                return false;
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Debug)]
    enum RawLevel {
        Zero,
        Param(usize),
        Succ(Box<RawLevel>),
        Max(Box<RawLevel>, Box<RawLevel>),
        IMax(Box<RawLevel>, Box<RawLevel>),
    }

    fn eval_raw(l: &RawLevel, env: &[u32; 3]) -> u32 {
        match l {
            RawLevel::Zero => 0,
            RawLevel::Param(i) => env[*i],
            RawLevel::Succ(x) => eval_raw(x, env) + 1,
            RawLevel::Max(a, b) => eval_raw(a, env).max(eval_raw(b, env)),
            RawLevel::IMax(a, b) => {
                let vb = eval_raw(b, env);
                if vb == 0 {
                    0
                } else {
                    eval_raw(a, env).max(vb)
                }
            }
        }
    }

    fn intern_raw(store: &mut LevelStore, l: &RawLevel) -> u32 {
        match l {
            RawLevel::Zero => LEVEL_ZERO,
            RawLevel::Param(i) => store.mk_param((*i as u32) + 1),
            RawLevel::Succ(x) => {
                let ix = intern_raw(store, x);
                store.mk_succ(ix)
            }
            RawLevel::Max(a, b) => {
                let ia = intern_raw(store, a);
                let ib = intern_raw(store, b);
                store.mk_max(ia, ib)
            }
            RawLevel::IMax(a, b) => {
                let ia = intern_raw(store, a);
                let ib = intern_raw(store, b);
                store.mk_imax(ia, ib)
            }
        }
    }

    fn sem_sig(l: &RawLevel) -> Vec<u32> {
        // Domain must contain 0 (for imax collapse), >=1, and a value strictly greater than max
        // possible constant offset (depth <= 3 => max constant is 3, so 6 witnesses any param > const).
        const VALS: [u32; 4] = [0, 1, 2, 6];
        let mut out = Vec::with_capacity(64);
        for &v0 in &VALS {
            for &v1 in &VALS {
                for &v2 in &VALS {
                    out.push(eval_raw(l, &[v0, v1, v2]));
                }
            }
        }
        out
    }

    fn next_rng(state: &mut u64) -> u64 {
        let mut x = *state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *state = x;
        x
    }

    fn gen_raw(rng: &mut u64, depth: u32) -> RawLevel {
        if depth == 0 {
            match next_rng(rng) % 4 {
                0 => RawLevel::Zero,
                1 => RawLevel::Param(0),
                2 => RawLevel::Param(1),
                _ => RawLevel::Param(2),
            }
        } else {
            match next_rng(rng) % 7 {
                0 => RawLevel::Zero,
                1 => RawLevel::Param((next_rng(rng) % 3) as usize),
                2 => RawLevel::Succ(Box::new(gen_raw(rng, depth - 1))),
                3 | 4 => RawLevel::Max(
                    Box::new(gen_raw(rng, depth - 1)),
                    Box::new(gen_raw(rng, depth - 1)),
                ),
                _ => RawLevel::IMax(
                    Box::new(gen_raw(rng, depth - 1)),
                    Box::new(gen_raw(rng, depth - 1)),
                ),
            }
        }
    }

    #[test]
    fn level_store_semantic_soundness_and_completeness() {
        let mut store = LevelStore::new();
        let mut rng = 0x5EED_CAFE_BABE_1234u64;

        // Adversarial tricky corner cases first (including classic imax/max/succ pitfalls).
        let p0 = || RawLevel::Param(0);
        let p1 = || RawLevel::Param(1);
        let p2 = || RawLevel::Param(2);
        let s = |x: RawLevel| RawLevel::Succ(Box::new(x));
        let mx = |a: RawLevel, b: RawLevel| RawLevel::Max(Box::new(a), Box::new(b));
        let imx = |a: RawLevel, b: RawLevel| RawLevel::IMax(Box::new(a), Box::new(b));

        let mut corpus: Vec<RawLevel> = vec![
            RawLevel::Zero,
            s(RawLevel::Zero),
            p0(),
            p1(),
            s(p0()),
            imx(s(p0()), p1()),
            mx(s(p0()), p1()),
            imx(p0(), imx(p1(), p2())),
            imx(mx(p0(), p1()), p2()),
            imx(p0(), mx(p1(), p2())),
            mx(imx(p0(), p1()), imx(p0(), p2())),
            imx(mx(p0(), s(RawLevel::Zero)), p0()),
            mx(p0(), imx(p1(), p0())),
            imx(p0(), s(p1())),
            mx(p0(), s(p1())),
            s(mx(p0(), p1())),
            mx(s(p0()), s(p1())),
            imx(imx(p0(), p1()), p1()),
            imx(p0(), p1()),
        ];

        for _ in 0..800 {
            let depth = (next_rng(&mut rng) % 4) as u32;
            corpus.push(gen_raw(&mut rng, depth));
        }

        let compiled: Vec<(u32, Vec<u32>)> = corpus
            .iter()
            .map(|r| (intern_raw(&mut store, r), sem_sig(r)))
            .collect();

        // 1. Check `is_definitely_nonzero` soundness on every generated level.
        for (i, &(id, ref sig)) in compiled.iter().enumerate() {
            let sem_always_nz = sig.iter().all(|&v| v > 0);
            if store.is_definitely_nonzero(id) {
                assert!(
                    sem_always_nz,
                    "is_definitely_nonzero falsely true on {:?}",
                    corpus[i]
                );
            }
            // Check canonicalization vs LEVEL_ZERO.
            let sem_always_zero = sig.iter().all(|&v| v == 0);
            assert_eq!(
                id == LEVEL_ZERO,
                sem_always_zero,
                "zero canonicalization mismatch on {:?}",
                corpus[i]
            );
        }

        // 2. Check `ueq` and `leq` (`ueq(max(a,b), b)`) on all adversarial pairs + 8,000 random pairs.
        let adv_n = 19;
        for i in 0..adv_n {
            for j in 0..adv_n {
                let (ia, ref sa) = compiled[i];
                let (ib, ref sb) = compiled[j];
                let sem_eq = sa == sb;
                assert_eq!(
                    store.ueq(ia, ib),
                    sem_eq,
                    "ueq mismatch on {:?} vs {:?}",
                    corpus[i],
                    corpus[j]
                );
                let m = store.mk_max(ia, ib);
                let sem_leq = sa.iter().zip(sb.iter()).all(|(x, y)| x <= y);
                assert_eq!(
                    store.ueq(m, ib),
                    sem_leq,
                    "leq mismatch on {:?} <= {:?}",
                    corpus[i],
                    corpus[j]
                );
            }
        }

        for _ in 0..8000 {
            let i = (next_rng(&mut rng) as usize) % compiled.len();
            let j = (next_rng(&mut rng) as usize) % compiled.len();
            let (ia, ref sa) = compiled[i];
            let (ib, ref sb) = compiled[j];
            let sem_eq = sa == sb;
            assert_eq!(
                store.ueq(ia, ib),
                sem_eq,
                "random ueq mismatch on {:?} vs {:?}",
                corpus[i],
                corpus[j]
            );
            let m = store.mk_max(ia, ib);
            let sem_leq = sa.iter().zip(sb.iter()).all(|(x, y)| x <= y);
            assert_eq!(
                store.ueq(m, ib),
                sem_leq,
                "random leq mismatch on {:?} <= {:?}",
                corpus[i],
                corpus[j]
            );
        }

        // 3. Check `inst_level` agrees with semantic substitution on 300 random cases.
        let params_id = store.intern_list(&[1, 2, 3]);
        for _ in 0..300 {
            let t_idx = (next_rng(&mut rng) as usize) % compiled.len();
            let s0_idx = (next_rng(&mut rng) as usize) % compiled.len();
            let s1_idx = (next_rng(&mut rng) as usize) % compiled.len();
            let s2_idx = (next_rng(&mut rng) as usize) % compiled.len();
            let levels_id =
                store.intern_list(&[compiled[s0_idx].0, compiled[s1_idx].0, compiled[s2_idx].0]);
            let sub_id = store.intern_sub(params_id, levels_id);
            let inst_id = store.inst_level(compiled[t_idx].0, sub_id);

            // Evaluate directly at 16 concrete assignments and compare with instantiating to concrete constants.
            for v0 in 0..2u32 {
                for v1 in 0..2u32 {
                    for v2 in 0..2u32 {
                        let env = [v0, v1, v2];
                        let sub_env = [
                            eval_raw(&corpus[s0_idx], &env),
                            eval_raw(&corpus[s1_idx], &env),
                            eval_raw(&corpus[s2_idx], &env),
                        ];
                        let expected_val = eval_raw(&corpus[t_idx], &sub_env);
                        let c0 = store.add_offset(LEVEL_ZERO, v0);
                        let c1 = store.add_offset(LEVEL_ZERO, v1);
                        let c2 = store.add_offset(LEVEL_ZERO, v2);
                        let c_list = store.intern_list(&[c0, c1, c2]);
                        let c_sub = store.intern_sub(params_id, c_list);
                        let actual_id = store.inst_level(inst_id, c_sub);
                        let expected_id = store.add_offset(LEVEL_ZERO, expected_val);
                        assert!(
                            store.ueq(actual_id, expected_id),
                            "inst_level mismatch on {:?} with env {:?}",
                            corpus[t_idx],
                            env
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn renovation_level_identities() {
        let mut s = LevelStore::new();
        let u = s.mk_param(1);
        let v = s.mk_param(2);
        let w = s.mk_param(3);
        let one = s.mk_succ(LEVEL_ZERO);
        let su = s.mk_succ(u);
        let sv = s.mk_succ(v);
        let sw = s.mk_succ(w);

        // imax whose right operand is nonzero
        let im_u_1 = s.mk_imax(u, one);
        let mx_u_1 = s.mk_max(u, one);
        assert!(s.ueq(mx_u_1, im_u_1));
        assert!(s.is_never_zero(im_u_1));
        let im_u_sv = s.mk_imax(u, sv);
        let mx_u_sv = s.mk_max(u, sv);
        assert!(s.ueq(mx_u_sv, im_u_sv));
        assert!(s.is_never_zero(im_u_sv));
        let mx_v_sw = s.mk_max(v, sw);
        let im_u_mvsw = s.mk_imax(u, mx_v_sw);
        let mx_u_mvsw = s.mk_max(u, mx_v_sw);
        assert!(s.ueq(mx_u_mvsw, im_u_mvsw));

        // absorption
        let im_uv = s.mk_imax(u, v);
        let im_imuv_v = s.mk_imax(im_uv, v);
        let im_v_imuv = s.mk_imax(v, im_uv);
        let im_u_imuv = s.mk_imax(u, im_uv);
        assert!(s.ueq(im_uv, im_imuv_v));
        assert!(s.ueq(im_uv, im_v_imuv));
        assert!(s.ueq(im_u_imuv, im_uv));

        // Bas pair: basU = max (imax (u + 1) u) 1, basV = max basU (u + 1)
        let im_su_u = s.mk_imax(su, u);
        let bas_u = s.mk_max(im_su_u, one);
        let bas_v = s.mk_max(bas_u, su);
        assert!(s.ueq(bas_u, su));
        assert!(s.ueq(bas_u, bas_v));
        assert!(s.ule(bas_v, bas_u));
        assert!(s.ule(bas_u, bas_v));
        assert!(s.is_never_zero(bas_u));
        assert!(!s.ueq(im_su_u, su));
        assert!(!s.ueq(bas_u, u));
        assert!(!s.is_never_zero(im_su_u));

        // Negative cases
        let im_vu = s.mk_imax(v, u);
        assert!(!s.ueq(im_uv, im_vu));
        let im_vw = s.mk_imax(v, w);
        let im_u_imvw = s.mk_imax(u, im_vw);
        let im_imuv_w = s.mk_imax(im_uv, w);
        assert!(!s.ueq(im_u_imvw, im_imuv_w));
        let mx_imuv_v = s.mk_max(im_uv, v);
        let mx_uv = s.mk_max(u, v);
        assert!(!s.ueq(mx_imuv_v, mx_uv));
        assert!(!s.ueq(im_uv, v));
        assert!(!s.ule(u, im_uv));
    }

    #[test]
    fn perf_level_max_imax_n50() {
        let mut s = LevelStore::new();
        let n = 50usize;
        let us: Vec<u32> = (0..=n).map(|i| s.mk_param(100 + i as u32)).collect();
        let vs: Vec<u32> = (0..=n).map(|i| s.mk_param(300 + i as u32)).collect();
        let mut terms = Vec::with_capacity(n);
        for i in 0..n {
            let mu = s.mk_max(us[i], us[i + 1]);
            let mv = s.mk_max(vs[i], vs[i + 1]);
            terms.push(s.mk_imax(mu, mv));
        }
        let mut fwd = terms[0];
        for &t in &terms[1..] {
            fwd = s.mk_max(fwd, t);
        }
        let mut rev = terms[n - 1];
        for &t in terms[..n - 1].iter().rev() {
            rev = s.mk_max(rev, t);
        }
        let t0 = std::time::Instant::now();
        assert!(s.ueq(fwd, rev), "reversed max of 50 imax terms must be equal");
        // Perturbed version must be rejected quickly too
        let extra = s.mk_param(999);
        let perturbed = s.mk_max(rev, extra);
        assert!(
            !s.ueq(fwd, perturbed),
            "perturbed max of 50 imax terms must not be equal"
        );
        assert!(
            t0.elapsed().as_millis() < 100,
            "perf_level_max_imax_n50 took {}ms",
            t0.elapsed().as_millis()
        );
    }
}
