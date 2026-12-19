//! Normalization-by-evaluation (NbE) evaluator, hash-consed value constructors, and skip-2 environments.
//!
//! Architectural inspirations: `Lean.jl` (hash-consed NbE values, skip-2 environments, direct-mapped
//! agreeing-environment `ScopeWindow` caching, adaptive `ite` short-circuiting) and `Pestka`/`Gruszka`
//! (skipping unused binder arguments). See `ACKNOWLEDGMENTS.md`.

use crate::ast::{Node, TermTag};
use crate::bignat::BigNat;
use crate::env::{pack_u64, CachedNat, Kernel, NatOp, HC_NAT_OP};
use crate::error::{unlikely, FResult};
use crate::name::fast_hash_u64;
use crate::tables::{mix_key, mix_key96, SpineSlot};
use crate::value::{
    EnvId, EnvRec, ValId, ValKind, ValRec, D_MASK, ENV_EMPTY, META_OPEN, META_PI, META_TYPED,
    VAL_NONE, VAL_UNUSED,
};

const DEPENDENCY_DEPTH_LIMIT: u32 = 256;
const MAX_REC_DEPTH: u32 = 8192;
const ITE_PROBE_BUDGET: i64 = 128;

#[inline(always)]
fn hash_closure(r: ValRec) -> u64 {
    let h1 = ((r.a as u64) << 32) | (r.b as u64);
    let h2 = ((r.c as u64) << 32) | (r.d_meta as u64);
    let h = (h1 ^ h2.wrapping_mul(0x9e3779b97f4a7c15)).wrapping_mul(0x517cc1b727220a95);
    h ^ (h >> 32)
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
pub(crate) unsafe fn eq_val_slices(a: *const u32, b: *const u32, len: usize) -> bool {
    if len == 1 {
        return *a == *b;
    }
    if len == 2 {
        return (a as *const u64).read_unaligned() == (b as *const u64).read_unaligned();
    }
    use core::arch::x86_64::*;
    let mut i = 0usize;
    while i + 8 <= len {
        let va = _mm256_loadu_si256(a.add(i) as *const __m256i);
        let vb = _mm256_loadu_si256(b.add(i) as *const __m256i);
        if _mm256_movemask_epi8(_mm256_cmpeq_epi32(va, vb)) != -1 {
            return false;
        }
        i += 8;
    }
    if i + 4 <= len {
        let va = _mm_loadu_si128(a.add(i) as *const __m128i);
        let vb = _mm_loadu_si128(b.add(i) as *const __m128i);
        if _mm_movemask_epi8(_mm_cmpeq_epi32(va, vb)) != 0xffff {
            return false;
        }
        i += 4;
    }
    while i < len {
        if *a.add(i) != *b.add(i) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline(always)]
pub(crate) unsafe fn eq_val_slices(a: *const u32, b: *const u32, len: usize) -> bool {
    if len == 1 {
        return *a == *b;
    }
    if len == 2 {
        return (a as *const u64).read_unaligned() == (b as *const u64).read_unaligned();
    }
    let mut i = 0usize;
    while i < len {
        if *a.add(i) != *b.add(i) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse4.2"))]
#[inline(always)]
fn hash_spine(head: ValId, args: &[ValId]) -> u64 {
    use core::arch::x86_64::{_mm_crc32_u32, _mm_crc32_u64};
    let len = args.len();
    let ptr = args.as_ptr();
    unsafe {
        let mut h = _mm_crc32_u64(0, (head as u64) | ((len as u64) << 32));
        let mut i = 0usize;
        while i + 2 <= len {
            let pair = (ptr.add(i) as *const u64).read_unaligned();
            h = _mm_crc32_u64(h, pair);
            i += 2;
        }
        if i < len {
            h = _mm_crc32_u32(h as u32, *ptr.add(i)) as u64;
        }
        fast_hash_u64(h)
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse4.2")))]
#[inline(always)]
fn hash_spine(head: ValId, args: &[ValId]) -> u64 {
    let len = args.len();
    let mut h = (((head as u64) << 16) ^ (len as u64)).wrapping_mul(0x9e3779b97f4a7c15);
    let ptr = args.as_ptr();
    let mut i = 0usize;
    while i < len {
        let a = unsafe { *ptr.add(i) };
        h = (h ^ (a as u64)).wrapping_mul(0x517cc1b727220a95);
        i += 1;
    }
    let _ = fast_hash_u64(0);
    h ^ (h >> 32)
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse4.2"))]
#[inline(always)]
fn hash_spine1(head: ValId, arg: ValId) -> u64 {
    use core::arch::x86_64::{_mm_crc32_u32, _mm_crc32_u64};
    unsafe {
        let h = _mm_crc32_u64(0, (head as u64) | (1u64 << 32));
        let h = _mm_crc32_u32(h as u32, arg) as u64;
        fast_hash_u64(h)
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse4.2")))]
#[inline(always)]
fn hash_spine1(head: ValId, arg: ValId) -> u64 {
    let h = (((head as u64) << 16) ^ 1u64).wrapping_mul(0x9e3779b97f4a7c15);
    let h = (h ^ (arg as u64)).wrapping_mul(0x517cc1b727220a95);
    h ^ (h >> 32)
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse4.2"))]
#[inline(always)]
fn hash_spine2(head: ValId, a0: ValId, a1: ValId) -> u64 {
    use core::arch::x86_64::_mm_crc32_u64;
    unsafe {
        let h = _mm_crc32_u64(0, (head as u64) | (2u64 << 32));
        let h = _mm_crc32_u64(h, (a0 as u64) | ((a1 as u64) << 32));
        fast_hash_u64(h)
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse4.2")))]
#[inline(always)]
fn hash_spine2(head: ValId, a0: ValId, a1: ValId) -> u64 {
    let h = (((head as u64) << 16) ^ 2u64).wrapping_mul(0x9e3779b97f4a7c15);
    let h = (h ^ (a0 as u64)).wrapping_mul(0x517cc1b727220a95);
    let h = (h ^ (a1 as u64)).wrapping_mul(0x517cc1b727220a95);
    h ^ (h >> 32)
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse4.2"))]
#[inline(always)]
fn hash_spine_two(head: ValId, a1: &[ValId], a2: &[ValId]) -> u64 {
    use core::arch::x86_64::{_mm_crc32_u32, _mm_crc32_u64};
    let l1 = a1.len();
    let l2 = a2.len();
    let p1 = a1.as_ptr();
    let p2 = a2.as_ptr();
    unsafe {
        let mut h = _mm_crc32_u64(0, (head as u64) | (((l1 + l2) as u64) << 32));
        let mut i = 0usize;
        while i + 2 <= l1 {
            h = _mm_crc32_u64(h, (p1.add(i) as *const u64).read_unaligned());
            i += 2;
        }
        if i < l1 {
            h = _mm_crc32_u32(h as u32, *p1.add(i)) as u64;
        }
        let mut j = 0usize;
        while j + 2 <= l2 {
            h = _mm_crc32_u64(h, (p2.add(j) as *const u64).read_unaligned());
            j += 2;
        }
        if j < l2 {
            h = _mm_crc32_u32(h as u32, *p2.add(j)) as u64;
        }
        fast_hash_u64(h)
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse4.2")))]
#[inline(always)]
fn hash_spine_two(head: ValId, a1: &[ValId], a2: &[ValId]) -> u64 {
    let l1 = a1.len();
    let l2 = a2.len();
    let mut h = (((head as u64) << 16) ^ ((l1 + l2) as u64)).wrapping_mul(0x9e3779b97f4a7c15);
    let p1 = a1.as_ptr();
    let mut i = 0usize;
    while i < l1 {
        let a = unsafe { *p1.add(i) };
        h = (h ^ (a as u64)).wrapping_mul(0x517cc1b727220a95);
        i += 1;
    }
    let p2 = a2.as_ptr();
    let mut j = 0usize;
    while j < l2 {
        let a = unsafe { *p2.add(j) };
        h = (h ^ (a as u64)).wrapping_mul(0x517cc1b727220a95);
        j += 1;
    }
    h ^ (h >> 32)
}

impl Kernel {
    #[inline(always)]
    pub fn rec(&self, v: ValId) -> ValRec {
        self.store.rec(v)
    }

    #[inline(always)]
    pub fn val_kind(&self, v: ValId) -> ValKind {
        self.store.rec(v).kind()
    }

    #[inline(always)]
    pub fn val_is_open(&self, v: ValId) -> bool {
        self.store.rec(v).is_open()
    }

    #[inline(always)]
    pub fn env_is_open(&self, e: EnvId) -> bool {
        e != ENV_EMPTY && self.store.env_rec(e).is_open()
    }

    #[inline(always)]
    pub fn env_size(&self, e: EnvId) -> u32 {
        if e == ENV_EMPTY {
            0
        } else {
            self.store.env_rec(e).size()
        }
    }

    #[inline(always)]
    pub fn mk_sort(&mut self, level: u32) -> ValId {
        let key = (level as u64) + 1;
        let h = mix_key(key);
        match self.tables.sorts.get_or_slot(key, h) {
            Ok(v) => v as ValId,
            Err(slot) => {
                let v = self
                    .store
                    .push_val(ValRec::pack(ValKind::Sort, 0, level, 0, 0, 0));
                self.tables.sorts.put_at(slot, key, h, v as u64);
                v
            }
        }
    }

    #[inline(always)]
    pub fn mk_nat(&mut self, n: u64) -> ValId {
        let h = mix_key(n);
        match self.tables.nats.get_or_slot(n, h) {
            Ok(v) => v as ValId,
            Err(slot) => {
                let v = self.store.push_val(ValRec::pack(
                    ValKind::Nat,
                    0,
                    n as u32,
                    (n >> 32) as u32,
                    0,
                    0,
                ));
                self.tables.nats.put_at(slot, n, h, v as u64);
                v
            }
        }
    }

    pub fn mk_bignat(&mut self, bn: BigNat) -> ValId {
        if let Some(small) = bn.to_u64() {
            return self.mk_nat(small);
        }
        let h = bn.content_hash();
        let tag = h as u32;
        if self.tables.bignat_intern.needs_grow() {
            self.tables.bignat_intern.grow();
        }
        let mask = self.tables.bignat_intern.mask;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.tables.bignat_intern.slots.get_unchecked(idx) };
            if slot.val == 0 {
                let bidx = self.store.bignats.push(&bn);
                let v = self
                    .store
                    .push_val(ValRec::pack(ValKind::BigNat, 0, bidx, 0, 0, 0));
                unsafe {
                    *self.tables.bignat_intern.slots.get_unchecked_mut(idx) =
                        SpineSlot { tag, val: v };
                }
                self.tables.bignat_intern.count += 1;
                return v;
            }
            if slot.tag == tag {
                let existing_idx = self.store.rec(slot.val).a as usize;
                if self.store.bignats.limbs(existing_idx) == bn.limbs.as_slice() {
                    return slot.val;
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline(always)]
    pub fn mk_const(&mut self, name: u32, levels: u32) -> ValId {
        let key = pack_u64(name, levels);
        let h = mix_key(key);
        match self.tables.consts.get_or_slot(key, h) {
            Ok(v) => v as ValId,
            Err(slot) => self.mk_const_new(name, levels, slot, key, h),
        }
    }

    #[inline(never)]
    fn mk_const_new(&mut self, name: u32, levels: u32, slot: usize, key: u64, h: u64) -> ValId {
        let v = self
            .store
            .push_val(ValRec::pack(ValKind::Const, 0, name, levels, 0, 0));
        self.tables.consts.put_at(slot, key, h, v as u64);
        v
    }

    #[inline(always)]
    pub fn mk_var(&mut self, depth: u32, ty: ValId) -> ValId {
        self.store
            .push_val(ValRec::pack(ValKind::Var, META_OPEN, depth, ty, 0, 0))
    }

    #[inline(always)]
    pub fn mk_let_var(&mut self, depth: u32, ty: ValId, let_val: ValId) -> ValId {
        let flags = if let_val != 0 {
            META_OPEN | crate::value::META_LET_VAR
        } else {
            META_OPEN
        };
        self.store
            .push_val(ValRec::pack(ValKind::Var, flags, depth, ty, let_val, 0))
    }

    /// Count how many active enclosing binders share canonical key `pack_u64(dom, let_val_opt)`.
    #[inline(always)]
    fn same_key_local_depth(&self, target: u64) -> u32 {
        let mut c = 0u32;
        for &k in &self.binder_keys {
            c += (k == target) as u32;
        }
        c
    }

    /// Canonical binder local at `(dom, 0, same_key_local_depth)` — does NOT push onto `binder_keys`.
    #[inline(always)]
    pub fn binder_local(&mut self, dom: ValId) -> ValId {
        self.binder_local_with_let(dom, 0)
    }

    /// Canonical binder local at `(dom, let_val_opt, same_key_local_depth)`, exact-interned so
    /// `infer_type`, `whnf`, and `is_def_eq` hit across declarations regardless of outer depth.
    #[inline(always)]
    pub fn binder_local_with_let(&mut self, dom: ValId, let_val: ValId) -> ValId {
        let key = pack_u64(dom, let_val);
        let same_depth = if self.binder_keys.is_empty() {
            0
        } else {
            self.same_key_local_depth(key)
        };
        if let_val == 0 && same_depth == 0 {
            let slot = (dom as usize) & 255;
            let last = unsafe { *self.tables.local_history.get_unchecked(slot) };
            if (last >> 32) as ValId == dom {
                return last as ValId;
            }
        }
        self.binder_local_slow(dom, let_val, same_depth)
    }

    /// Enter a binder scope with canonical local `(dom, 0, same_key_local_depth)` and advance depth.
    #[inline(always)]
    pub fn enter_binder_local(&mut self, dom: ValId) -> ValId {
        let x = self.binder_local_with_let(dom, 0);
        self.binder_keys.push(pack_u64(dom, 0));
        self.depth += 1;
        x
    }

    /// Enter an unused binder scope (`VAL_UNUSED`) keeping `binder_keys.len() == self.depth`.
    #[inline(always)]
    pub fn enter_unused_binder(&mut self) {
        self.binder_keys.push(0);
        self.depth += 1;
    }

    /// Restore binder depth and truncate `binder_keys` in lockstep.
    #[inline(always)]
    pub fn restore_depth(&mut self, saved_depth: u32) {
        self.depth = saved_depth;
        self.binder_keys.truncate(saved_depth as usize);
    }

    #[inline(never)]
    fn binder_local_slow(&mut self, dom: ValId, let_val: ValId, same_depth: u32) -> ValId {
        let k0 = pack_u64(dom, let_val);
        let h = mix_key96(k0, same_depth);
        let known = self.tables.binder_locals.get(k0, same_depth, h);
        let v = if known != VAL_NONE {
            known
        } else {
            let v = self.mk_let_var(same_depth, dom, let_val);
            self.tables.binder_locals.put(k0, same_depth, h, v);
            v
        };
        if let_val == 0 && same_depth == 0 {
            let slot = (dom as usize) & 255;
            unsafe {
                *self.tables.local_history.get_unchecked_mut(slot) = pack_u64(dom, v);
            }
        }
        v
    }

    #[inline(always)]
    pub fn mk_str(&mut self, lit_idx: u32) -> ValId {
        self.store
            .push_val(ValRec::pack(ValKind::Str, 0, lit_idx, 0, 0, 0))
    }

    #[inline(always)]
    pub fn mk_byte_array(&mut self, lit_idx: u32) -> ValId {
        self.store
            .push_val(ValRec::pack(ValKind::ByteArray, 0, lit_idx, 0, 0, 0))
    }

    /// Create a `ByteArray` value backed by the UTF-8 bytes of string literal `str_lit_idx`
    /// without mutating `SharedEnv` (zero-copy and safe across parallel worker threads).
    #[inline(always)]
    pub fn mk_byte_array_from_str(&mut self, str_lit_idx: u32) -> ValId {
        self.store.push_val(ValRec::pack(
            ValKind::ByteArray,
            META_TYPED,
            str_lit_idx,
            0,
            0,
            0,
        ))
    }

    /// Return the byte slice of a `ValKind::ByteArray` record.
    #[inline(always)]
    pub fn byte_array_bytes(&self, r: ValRec) -> &[u8] {
        if r.is_typed() {
            self.literals[r.a as usize].as_bytes()
        } else {
            &self.byte_literals[r.a as usize]
        }
    }

    #[inline(always)]
    pub fn mk_binder(
        &mut self,
        pi: bool,
        typed: bool,
        body: u32,
        dom: ValId,
        env: EnvId,
        sub: u32,
    ) -> FResult<ValId> {
        if unlikely(sub > D_MASK) {
            return Err(self.decline("universe substitution overflow"));
        }
        let mut flags = 0u32;
        if self.val_is_open(dom) || self.env_is_open(env) {
            flags |= META_OPEN;
        }
        if pi {
            flags |= META_PI;
        }
        if typed {
            flags |= META_TYPED;
        }
        let r = ValRec::pack(ValKind::Binder, flags, body, dom, env, sub);
        Ok(self.intern_closure(r))
    }

    #[inline(always)]
    pub fn mk_delayed(&mut self, expr: u32, env: EnvId, sub: u32) -> FResult<ValId> {
        let n = self.node(expr);
        if matches!(n.tag, TermTag::Sort | TermTag::Const | TermTag::Bound) {
            return self.eval_with_node(expr, n, env, sub);
        }
        let s = if n.is_level_dep() { sub } else { 0 };
        if unlikely(s > D_MASK) {
            return Err(self.decline("universe substitution overflow"));
        }
        if n.is_closed() {
            let r = ValRec::pack(ValKind::Delayed, 0, expr, 0, ENV_EMPTY, s);
            return Ok(self.intern_closure(r));
        }
        let flags = if self.env_is_open(env) { META_OPEN } else { 0 };
        let r = ValRec::pack(ValKind::Delayed, flags, expr, 0, env, s);
        Ok(self.intern_closure(r))
    }

    #[inline]
    fn intern_closure(&mut self, r: ValRec) -> ValId {
        let h = hash_closure(r);
        let tag = h as u32;
        if unlikely(self.tables.closures.needs_grow()) {
            self.tables.closures.grow();
        }
        let mask = self.tables.closures.mask;
        let r_bits: u128 = unsafe { core::mem::transmute(r) };
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.tables.closures.slots.get_unchecked(idx) };
            if slot.val == 0 {
                let v = self.store.push_val(r);
                unsafe {
                    *self.tables.closures.slots.get_unchecked_mut(idx) = SpineSlot { tag, val: v };
                }
                self.tables.closures.count += 1;
                return v;
            }
            if slot.tag == tag {
                let cur = self.store.rec(slot.val);
                let cur_bits: u128 = unsafe { core::mem::transmute(cur) };
                if cur_bits == r_bits {
                    return slot.val;
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    pub fn mk_proj(&mut self, type_name: u32, field_idx: u32, src: ValId) -> FResult<ValId> {
        if let Some(field) = self.ctor_field(type_name, field_idx, src) {
            return Ok(field);
        }
        if unlikely(field_idx > D_MASK) {
            return Err(self.reject("projection index too large"));
        }
        let k0 = pack_u64(src, type_name);
        let h = mix_key96(k0, field_idx);
        let known = self.tables.projs.get(k0, field_idx, h);
        if known != VAL_NONE {
            return Ok(known);
        }
        let flags = if self.val_is_open(src) { META_OPEN } else { 0 };
        let v = self.store.push_val(ValRec::pack(
            ValKind::Proj,
            flags,
            type_name,
            src,
            0,
            field_idx,
        ));
        self.tables.projs.put(k0, field_idx, h, v);
        Ok(v)
    }

    /// Direct hash-consing of 1-argument `App(head, arg)` with zero `val_stack` traffic.
    pub(crate) fn mk_app1(
        &mut self,
        head: ValId,
        arg: ValId,
        known_closed: bool,
    ) -> FResult<ValId> {
        let h = hash_spine1(head, arg);
        let tag = h as u32;
        let store = &mut self.store;
        let spines = &mut self.tables.spines;
        if unlikely(spines.needs_grow()) {
            spines.grow();
        }
        let mask = spines.mask;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *spines.slots.get_unchecked(idx) };
            if slot.val == 0 {
                let start = store.args.len();
                store.args.push(arg);
                let open = !known_closed && (store.rec(head).is_open() || store.rec(arg).is_open());
                let flags = if open { META_OPEN } else { 0 };
                let v = store.push_val(ValRec::pack(ValKind::App, flags, head, start as u32, 0, 1));
                unsafe {
                    *spines.slots.get_unchecked_mut(idx) = SpineSlot { tag, val: v };
                }
                spines.count += 1;
                return Ok(v);
            }
            if slot.tag == tag {
                let r = store.rec(slot.val);
                if r.a == head
                    && r.d() == 1
                    && unsafe { *store.args.get_unchecked(r.b as usize) } == arg
                {
                    return Ok(slot.val);
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Direct hash-consing of 2-argument `App(head, a0, a1)` with zero `val_stack` traffic
    /// and single 64-bit pair comparison.
    pub(crate) fn mk_app2(
        &mut self,
        head: ValId,
        a0: ValId,
        a1: ValId,
        known_closed: bool,
    ) -> FResult<ValId> {
        let h = hash_spine2(head, a0, a1);
        let tag = h as u32;
        let pair = (a0 as u64) | ((a1 as u64) << 32);
        let store = &mut self.store;
        let spines = &mut self.tables.spines;
        if unlikely(spines.needs_grow()) {
            spines.grow();
        }
        let mask = spines.mask;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *spines.slots.get_unchecked(idx) };
            if slot.val == 0 {
                let start = store.args.len();
                store.args.reserve(2);
                unsafe {
                    let dst = store.args.as_mut_ptr().add(start);
                    *dst = a0;
                    *dst.add(1) = a1;
                    store.args.set_len(start + 2);
                }
                let open = !known_closed
                    && (store.rec(head).is_open()
                        || store.rec(a0).is_open()
                        || store.rec(a1).is_open());
                let flags = if open { META_OPEN } else { 0 };
                let v = store.push_val(ValRec::pack(ValKind::App, flags, head, start as u32, 0, 2));
                unsafe {
                    *spines.slots.get_unchecked_mut(idx) = SpineSlot { tag, val: v };
                }
                spines.count += 1;
                return Ok(v);
            }
            if slot.tag == tag {
                let r = store.rec(slot.val);
                if r.a == head
                    && r.d() == 2
                    && unsafe {
                        (store.args.as_ptr().add(r.b as usize) as *const u64).read_unaligned()
                    } == pair
                {
                    return Ok(slot.val);
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Zero-copy hash-consing of `App(head, self.val_stack[vstart..vend])`!
    /// Avoids copying arguments out of `self.val_stack` into temporary stack/heap buffers.
    #[inline(always)]
    pub fn mk_app_from_stack(&mut self, head: ValId, vstart: usize, vend: usize) -> FResult<ValId> {
        self.mk_app_from_stack_inner(head, vstart, vend, false)
    }

    pub(crate) fn mk_app_from_stack_inner(
        &mut self,
        head: ValId,
        vstart: usize,
        vend: usize,
        known_closed: bool,
    ) -> FResult<ValId> {
        let len = vend - vstart;
        debug_assert!(len > 0);
        if unlikely(len > D_MASK as usize) {
            return Err(self.decline("application spine too long"));
        }
        let args = unsafe { self.val_stack.get_unchecked(vstart..vend) };
        let h = hash_spine(head, args);
        let tag = h as u32;
        let store = &mut self.store;
        let spines = &mut self.tables.spines;
        if unlikely(spines.needs_grow()) {
            spines.grow();
        }
        let mask = spines.mask;
        let len32 = len as u32;
        let ap = args.as_ptr();
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *spines.slots.get_unchecked(idx) };
            if slot.val == 0 {
                let start = store.args.len();
                store.args.reserve(len);
                let open = unsafe {
                    let dst = store.args.as_mut_ptr().add(start);
                    std::ptr::copy_nonoverlapping(ap, dst, len);
                    store.args.set_len(start + len);
                    if known_closed {
                        false
                    } else if store.rec(head).is_open() {
                        true
                    } else {
                        let mut any_open = false;
                        let mut i = len;
                        while i > 0 {
                            i -= 1;
                            if store.rec(*dst.add(i)).is_open() {
                                any_open = true;
                                break;
                            }
                        }
                        any_open
                    }
                };
                let flags = if open { META_OPEN } else { 0 };
                let v = store.push_val(ValRec::pack(
                    ValKind::App,
                    flags,
                    head,
                    start as u32,
                    0,
                    len32,
                ));
                unsafe {
                    *spines.slots.get_unchecked_mut(idx) = SpineSlot { tag, val: v };
                }
                spines.count += 1;
                return Ok(v);
            }
            if slot.tag == tag {
                let r = store.rec(slot.val);
                if r.a == head && r.d() == len32 {
                    let sp = unsafe { store.args.as_ptr().add(r.b as usize) };
                    if unsafe { eq_val_slices(sp, ap, len) } {
                        return Ok(slot.val);
                    }
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Zero-copy hash-consing of flattened `App(real_head, existing_args ++ self.val_stack[vstart..vend])`.
    pub fn mk_app_flatten_from_stack(
        &mut self,
        real_head: ValId,
        existing_start: usize,
        existing_len: usize,
        existing_open: bool,
        vstart: usize,
        vend: usize,
    ) -> FResult<ValId> {
        let extra_len = vend - vstart;
        let total = existing_len + extra_len;
        if unlikely(total > D_MASK as usize) {
            return Err(self.decline("application spine too long"));
        }
        let extra = unsafe { self.val_stack.get_unchecked(vstart..vend) };
        let store = &mut self.store;
        let spines = &mut self.tables.spines;
        let h = {
            let existing = unsafe {
                store
                    .args
                    .get_unchecked(existing_start..existing_start + existing_len)
            };
            hash_spine_two(real_head, existing, extra)
        };
        let tag = h as u32;
        if unlikely(spines.needs_grow()) {
            spines.grow();
        }
        let mask = spines.mask;
        let total32 = total as u32;
        let ep = extra.as_ptr();
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *spines.slots.get_unchecked(idx) };
            if slot.val == 0 {
                let start = store.args.len();
                store.args.reserve(total);
                let mut open = existing_open || store.rec(real_head).is_open();
                unsafe {
                    let base_ptr = store.args.as_mut_ptr();
                    let dst = base_ptr.add(start);
                    let src_ex = base_ptr.add(existing_start);
                    std::ptr::copy_nonoverlapping(src_ex, dst, existing_len);
                    let dst2 = dst.add(existing_len);
                    std::ptr::copy_nonoverlapping(ep, dst2, extra_len);
                    store.args.set_len(start + total);
                    if !open {
                        let mut j = extra_len;
                        while j > 0 {
                            j -= 1;
                            if store.rec(*dst2.add(j)).is_open() {
                                open = true;
                                break;
                            }
                        }
                    }
                }
                let flags = if open { META_OPEN } else { 0 };
                let v = store.push_val(ValRec::pack(
                    ValKind::App,
                    flags,
                    real_head,
                    start as u32,
                    0,
                    total32,
                ));
                unsafe {
                    *spines.slots.get_unchecked_mut(idx) = SpineSlot { tag, val: v };
                }
                spines.count += 1;
                return Ok(v);
            }
            if slot.tag == tag {
                let r = store.rec(slot.val);
                if r.a == real_head && r.d() == total32 {
                    let sp = unsafe { store.args.as_ptr().add(r.b as usize) };
                    let src_ex = unsafe { store.args.as_ptr().add(existing_start) };
                    if unsafe {
                        eq_val_slices(sp, src_ex, existing_len)
                            && eq_val_slices(sp.add(existing_len), ep, extra_len)
                    } {
                        return Ok(slot.val);
                    }
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Push `v` onto environment `env` (hash-consed with skip-2 link, single-probe Memo64).
    #[inline(always)]
    pub fn push_env(&mut self, env: EnvId, v: ValId) -> EnvId {
        let key = pack_u64(v, env);
        let h = mix_key(key);
        match self.tables.envs.get_or_slot(key, h) {
            Ok(id) => id as EnvId,
            Err(slot) => self.push_env_new(env, v, slot, key, h),
        }
    }

    #[inline(never)]
    fn push_env_new(&mut self, env: EnvId, v: ValId, slot: usize, key: u64, h: u64) -> EnvId {
        let (skip, size, tail_open) = if env == ENV_EMPTY {
            (ENV_EMPTY, 1u32, false)
        } else {
            let t = self.store.env_rec(env);
            (t.tail, t.size() + 1, t.is_open())
        };
        let open = tail_open || self.val_is_open(v);
        let size_open = size | if open { 0x8000_0000 } else { 0 };
        let id = self.store.push_env_rec(EnvRec {
            head: v,
            tail: env,
            skip,
            size_open,
        });
        self.tables.envs.put_at(slot, key, h, id as u64);
        id
    }

    /// Look up de Bruijn index `idx` in `env` using skip-2 jumps, with an O(1) `idx == 0` fast path.
    #[inline(always)]
    pub fn env_get(&mut self, mut env: EnvId, mut idx: u32) -> FResult<ValId> {
        let envs = self.store.envs.as_ptr();
        if idx == 0 {
            if unlikely(env == ENV_EMPTY) {
                return Err(self.err_free_bvar());
            }
            return Ok(unsafe { *envs.add(env as usize) }.head);
        }
        while idx >= 2 {
            if unlikely(env == ENV_EMPTY) {
                return Err(self.err_free_bvar());
            }
            env = unsafe { *envs.add(env as usize) }.skip;
            if unlikely(env == ENV_EMPTY) {
                return Err(self.err_free_bvar());
            }
            idx -= 2;
        }
        if idx == 1 {
            if unlikely(env == ENV_EMPTY) {
                return Err(self.err_free_bvar());
            }
            env = unsafe { *envs.add(env as usize) }.tail;
            if unlikely(env == ENV_EMPTY) {
                return Err(self.err_free_bvar());
            }
        }
        Ok(unsafe { *envs.add(env as usize) }.head)
    }

    /// Whether two environments agree on all de Bruijn indices named by `mask`.
    #[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
    #[inline(always)]
    pub fn agree(&self, a: EnvId, b: EnvId, mask: u64) -> bool {
        if mask == 0 {
            return true;
        }
        unsafe { agree_asm(self.store.envs.as_ptr(), a, b, mask) }
    }

    /// Whether two environments agree on all de Bruijn indices named by `mask`.
    #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
    #[inline(always)]
    pub fn agree(&self, mut a: EnvId, mut b: EnvId, mut mask: u64) -> bool {
        while mask != 0 {
            if a == ENV_EMPTY || b == ENV_EMPTY {
                return false;
            }
            if a == b {
                return true;
            }
            let ra = self.store.env_rec(a);
            let rb = self.store.env_rec(b);
            if (mask & 1) != 0 && ra.head != rb.head {
                return false;
            }
            if (mask & 2) == 0 {
                a = ra.skip;
                b = rb.skip;
                mask >>= 2;
            } else {
                a = ra.tail;
                b = rb.tail;
                mask >>= 1;
            }
        }
        true
    }

    fn skip_window(&self, mut env: EnvId) -> EnvId {
        for _ in 0..32 {
            if env == ENV_EMPTY {
                return ENV_EMPTY;
            }
            env = self.store.env_rec(env).skip;
        }
        env
    }

    fn dependency_window(&mut self, id: u32, base: u32, depth: u32) -> u64 {
        let f = self.fact(id);
        if base >= f.support {
            return 0;
        }
        if base == 0 {
            return f.mask;
        }
        if depth == 0 {
            let rem = (f.support - base).min(64);
            return if rem >= 64 {
                u64::MAX
            } else {
                (1u64 << rem) - 1
            };
        }
        if let Some(&m) = self.dep_windows.get(&(id, base)) {
            return m;
        }
        let n = self.node(id);
        let m = match n.tag {
            TermTag::Bound => {
                if n.a >= base && n.a - base < 64 {
                    1u64 << (n.a - base)
                } else {
                    0
                }
            }
            TermTag::App => {
                self.dependency_window(n.a, base, depth - 1)
                    | self.dependency_window(n.b, base, depth - 1)
            }
            TermTag::Lam | TermTag::Pi => {
                self.dependency_window(n.a, base, depth - 1)
                    | self.binder_window(n.b, base, depth - 1)
            }
            TermTag::Let => {
                self.dependency_window(n.a, base, depth - 1)
                    | self.dependency_window(n.b, base, depth - 1)
                    | self.binder_window(n.c, base, depth - 1)
            }
            TermTag::Proj => self.dependency_window(n.c, base, depth - 1),
            TermTag::Annot => self.dependency_window(n.a, base, depth - 1),
            _ => 0,
        };
        self.dep_windows.insert((id, base), m);
        m
    }

    #[inline]
    fn binder_window(&mut self, id: u32, base: u32, depth: u32) -> u64 {
        (self.dependency_window(id, base, depth) >> 1)
            | (self.dependency_window(id, base + 64, depth) << 63)
    }

    #[cold]
    #[inline(never)]
    pub fn deep_agree(&mut self, mut prev: EnvId, mut env: EnvId, id: u32) -> bool {
        let support = self.fact_support(id);
        if support > self.env_size(prev) || support > self.env_size(env) {
            return false;
        }
        let mut base = 0u32;
        while base < support {
            if prev == env {
                return true;
            }
            let mask = self.dependency_window(id, base, DEPENDENCY_DEPTH_LIMIT);
            if mask != 0 && !self.agree(prev, env, mask) {
                return false;
            }
            if base + 64 < support {
                prev = self.skip_window(prev);
                env = self.skip_window(env);
            }
            base += 64;
        }
        true
    }

    /// Trim `env` to keep only slots read by `id`, putting `VAL_UNUSED` in unread slots.
    #[inline]
    pub fn trim_env(&mut self, env: EnvId, id: u32) -> FResult<EnvId> {
        let sup = self.node(id).support_sat as u32;
        if sup == 0 {
            return Ok(ENV_EMPTY);
        }
        if unlikely(env == ENV_EMPTY) {
            return Err(self.err_free_bvar());
        }
        if sup > 64 {
            return Ok(env);
        }
        let mask = self.fact_mask(id);
        let complete = (mask & mask.wrapping_add(1)) == 0;
        if complete && self.env_size(env) == sup {
            return Ok(env);
        }
        self.trimmed(env, mask)
    }

    fn trimmed(&mut self, env: EnvId, mask: u64) -> FResult<EnvId> {
        let node = self.store.env_rec(env);
        if mask <= 1 {
            if (mask & 1) != 0 && node.tail == ENV_EMPTY {
                return Ok(env);
            }
            return Ok(self.push_env(
                ENV_EMPTY,
                if (mask & 1) != 0 {
                    node.head
                } else {
                    VAL_UNUSED
                },
            ));
        }
        if (mask & mask.wrapping_add(1)) == 0 && node.size() == mask.count_ones() {
            return Ok(env);
        }
        let h = mix_key96(mask, env);
        let known = self.tables.trims.get(mask, env, h);
        if known != ENV_EMPTY {
            return Ok(known);
        }
        if unlikely(node.tail == ENV_EMPTY) {
            return Err(self.err_free_bvar());
        }
        let inner = self.trimmed(node.tail, mask >> 1)?;
        let head = if (mask & 1) != 0 {
            node.head
        } else {
            VAL_UNUSED
        };
        let res = if inner == node.tail && head == node.head {
            env
        } else {
            self.push_env(inner, head)
        };
        self.tables.trims.put(mask, env, h, res);
        Ok(res)
    }

    /// Force a `Delayed` value (memoized in `store.core[v]`).
    #[inline(always)]
    pub fn force(&mut self, v: ValId) -> FResult<ValId> {
        if unlikely(self.val_kind(v) == ValKind::Delayed) {
            self.force_delayed(v)
        } else {
            Ok(v)
        }
    }

    #[inline(never)]
    fn force_delayed(&mut self, v: ValId) -> FResult<ValId> {
        let known = self.store.get_core(v);
        if known != VAL_NONE {
            return Ok(known);
        }
        let r = self.rec(v);
        let res = self.eval(r.a, r.c, r.d())?;
        self.store.set_core(v, res);
        if !self.nomemo && res != v {
            self.store.uf_union_into(v, res);
        }
        Ok(res)
    }

    /// Force a binder's domain value (for Pi it's already evaluated; for Lam it's Delayed).
    #[inline(always)]
    pub fn binder_dom(&mut self, binder: ValId) -> FResult<ValId> {
        self.force(self.rec(binder).b)
    }

    /// Evaluate expression `id` in environment `env` under universe substitution `sub`.
    #[inline(always)]
    pub fn eval(&mut self, id: u32, env: EnvId, sub: u32) -> FResult<ValId> {
        let n = self.node(id);
        self.eval_with_node(id, n, env, sub)
    }

    #[inline(always)]
    pub fn eval_with_node(&mut self, id: u32, n: Node, env: EnvId, sub: u32) -> FResult<ValId> {
        if n.tag == TermTag::Bound {
            return self.env_get(env, n.a);
        }
        if n.tag == TermTag::Const {
            return self.eval_const_head(id, n, sub);
        }
        let s = if n.is_level_dep() { sub } else { 0 };
        if !n.is_closed() {
            if n.tag == TermTag::App {
                return self.eval_open_app(id, n, env, s);
            }
            if unlikely(env == ENV_EMPTY) {
                return Err(self.err_free_bvar());
            }
            let k0 = pack_u64(id, s);
            let h = mix_key96(k0, env);
            let known = self.tables.evals.get(k0, env, h);
            if known != VAL_NONE {
                return Ok(known);
            }
            return self.eval_miss(id, n, env, s, k0, h);
        }
        // Closed term
        let k0 = pack_u64(id, s);
        let h = mix_key96(k0, ENV_EMPTY);
        let known = self.tables.evals.get(k0, ENV_EMPTY, h);
        if known != VAL_NONE {
            return Ok(known);
        }
        self.eval_miss(id, n, ENV_EMPTY, s, k0, h)
    }

    #[inline(always)]
    fn eval_const_head(&mut self, id: u32, n: Node, sub: u32) -> FResult<ValId> {
        let s = if n.is_level_dep() { sub } else { 0 };
        let key = pack_u64(id, s);
        let h = mix_key(key);
        let known = self.tables.heads.get(key, h) as ValId;
        if known != VAL_NONE {
            return Ok(known);
        }
        self.eval_const_head_miss(n, s, key, h)
    }

    #[inline(never)]
    fn eval_const_head_miss(&mut self, n: Node, s: u32, key: u64, h: u64) -> FResult<ValId> {
        self.tick()?;
        let ls = self.levels.inst_list(n.b, s);
        let v = self.mk_const(n.a, ls);
        self.tables.heads.put(key, h, v as u64);
        Ok(v)
    }

    /// Open App evaluation using the direct-mapped `agrees` ScopeWindow!
    /// Avoids hashing/trimming environments completely on the hot path!
    #[inline(always)]
    fn eval_open_app(&mut self, id: u32, n: Node, env: EnvId, sub: u32) -> FResult<ValId> {
        if unlikely(env == ENV_EMPTY) {
            return Err(self.err_free_bvar());
        }
        let key = pack_u64(id, sub);
        let h = mix_key(key);
        let last = self.tables.agrees.get(key, h);
        if last != 0 {
            let prev = (last >> 32) as EnvId;
            if prev == env {
                return Ok(last as ValId);
            }
            let ok = if n.support_sat <= 64 {
                self.agree(prev, env, self.fact_mask(id))
            } else {
                self.deep_agree(prev, env, id)
            };
            if ok {
                let val = last as ValId;
                self.tables.agrees.put(key, h, pack_u64(env, val));
                return Ok(val);
            }
        }
        self.eval_open_app_miss(id, env, sub, key, h)
    }

    #[inline(never)]
    fn eval_open_app_miss(
        &mut self,
        id: u32,
        env: EnvId,
        sub: u32,
        key: u64,
        h: u64,
    ) -> FResult<ValId> {
        if unlikely(self.is_stack_at_limit()) {
            return self.eval_open_app_stack_low(id, env, sub, key, h);
        }
        if unlikely(self.alpha_on && self.probe_fuel < 0) {
            if let Some(v) = self.eval_open_alpha(id, env, sub)? {
                self.tables.agrees.put(key, h, pack_u64(env, v));
                return Ok(v);
            }
        }
        self.tick()?;
        let v = self.eval_spine(id, env, sub)?;
        self.tables.agrees.put(key, h, pack_u64(env, v));
        Ok(v)
    }

    #[cold]
    #[inline(never)]
    fn eval_open_app_stack_low(
        &mut self,
        id: u32,
        env: EnvId,
        sub: u32,
        key: u64,
        h: u64,
    ) -> FResult<ValId> {
        if !self.stack_fallback && self.is_unary_const_chain_start(id) {
            let saved_limit = self.stack_limit;
            self.stack_fallback = true;
            self.stack_limit = saved_limit.saturating_sub(128 * 1024);
            let res = self.eval_unary_const_chain(id, env, sub);
            self.stack_limit = saved_limit;
            self.stack_fallback = false;
            let v = res?;
            self.tables.agrees.put(key, h, pack_u64(env, v));
            return Ok(v);
        }
        self.stack_limit_hit()?;
        unreachable!()
    }

    #[inline(never)]
    fn eval_miss(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        k0: u64,
        h: u64,
    ) -> FResult<ValId> {
        if unlikely(self.is_stack_at_limit()) {
            return self.eval_miss_stack_low(id, n, env, sub, k0, h);
        }
        if !n.is_closed() && n.tag == TermTag::Lam {
            if unlikely(self.alpha_on && self.probe_fuel < 0) {
                if let Some(v) = self.eval_lambda_alpha(id, n, env, sub)? {
                    return Ok(v);
                }
            }
            return self.eval_lambda_trimmed(id, n, env, sub, k0, h);
        }
        let v = self.eval_node(id, n, env, sub)?;
        self.tables.evals.put(k0, env, h, v);
        Ok(v)
    }

    #[cold]
    #[inline(never)]
    fn eval_miss_stack_low(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        k0: u64,
        h: u64,
    ) -> FResult<ValId> {
        if !self.stack_fallback && n.tag == TermTag::App && self.is_unary_const_chain_start(id) {
            let saved_limit = self.stack_limit;
            self.stack_fallback = true;
            self.stack_limit = saved_limit.saturating_sub(128 * 1024);
            let res = self.eval_unary_const_chain(id, env, sub);
            self.stack_limit = saved_limit;
            self.stack_fallback = false;
            let v = res?;
            self.tables.evals.put(k0, env, h, v);
            return Ok(v);
        }
        self.stack_limit_hit()?;
        unreachable!()
    }

    fn eval_lambda_trimmed(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        mut k0: u64,
        mut h: u64,
    ) -> FResult<ValId> {
        let inner = self.trim_env(env, id)?;
        let cache_env = if inner != env {
            k0 = pack_u64(id, sub);
            h = mix_key96(k0, inner);
            let known = self.tables.evals.get(k0, inner, h);
            if known != VAL_NONE {
                return Ok(known);
            }
            inner
        } else {
            env
        };
        self.tick()?;
        let dom = self.mk_delayed(n.a, cache_env, sub)?;
        let v = self.mk_binder(false, false, n.b, dom, cache_env, sub)?;
        self.tables.evals.put(k0, cache_env, h, v);
        Ok(v)
    }

    fn eval_node(&mut self, id: u32, n: Node, env: EnvId, sub: u32) -> FResult<ValId> {
        self.tick()?;
        match n.tag {
            TermTag::App => self.eval_spine(id, env, sub),
            TermTag::Lam => {
                let dom = self.mk_delayed(n.a, env, sub)?;
                self.mk_binder(false, false, n.b, dom, env, sub)
            }
            TermTag::Pi => {
                let dom = self.eval(n.a, env, sub)?;
                let parent = if self.node(n.b).support_sat <= 1 {
                    ENV_EMPTY
                } else {
                    env
                };
                self.mk_binder(true, false, n.b, dom, parent, sub)
            }
            TermTag::Proj => {
                if self.node(n.c).tag != TermTag::Proj {
                    let src = self.eval(n.c, env, sub)?;
                    return self.mk_proj(n.a, n.b, src);
                }
                let ebase = self.expr_stack.len();
                let mut cur_id = n.c;
                let mut cur_n = self.node(cur_id);
                while cur_n.tag == TermTag::Proj {
                    self.expr_stack.push(cur_id);
                    cur_id = cur_n.c;
                    cur_n = self.node(cur_id);
                }
                let mut src = match self.eval_with_node(cur_id, cur_n, env, sub) {
                    Ok(v) => v,
                    Err(e) => {
                        self.expr_stack.truncate(ebase);
                        return Err(e);
                    }
                };
                while self.expr_stack.len() > ebase {
                    let pid = self.expr_stack.pop().unwrap();
                    let pn = self.node(pid);
                    src = match self.mk_proj(pn.a, pn.b, src) {
                        Ok(v) => v,
                        Err(e) => {
                            self.expr_stack.truncate(ebase);
                            return Err(e);
                        }
                    };
                }
                self.mk_proj(n.a, n.b, src)
            }
            TermTag::Let => {
                let mut cur_n = n;
                let mut cur_env = env;
                loop {
                    let val = if self.node(cur_n.c).reads_zero() {
                        self.eval(cur_n.b, cur_env, sub)?
                    } else {
                        VAL_UNUSED
                    };
                    cur_env = self.push_env(cur_env, val);
                    let next_id = cur_n.c;
                    let next_n = self.node(next_id);
                    if next_n.tag != TermTag::Let {
                        return self.eval_with_node(next_id, next_n, cur_env, sub);
                    }
                    self.tick()?;
                    cur_n = next_n;
                }
            }
            TermTag::Annot => {
                let mut cur_id = n.a;
                let mut cur_n = self.node(cur_id);
                while cur_n.tag == TermTag::Annot {
                    cur_id = cur_n.a;
                    cur_n = self.node(cur_id);
                }
                self.eval_with_node(cur_id, cur_n, env, sub)
            }
            TermTag::Const => {
                let ls = self.levels.inst_list(n.b, sub);
                Ok(self.mk_const(n.a, ls))
            }
            TermTag::Sort => {
                let l = self.levels.inst_level(n.a, sub);
                Ok(self.mk_sort(l))
            }
            TermTag::NatLit => self.eval_nat_lit(n.a),
            TermTag::StrLit => Ok(self.mk_str(n.a)),
            TermTag::ByteArrayLit => Ok(self.mk_byte_array(n.a)),
            TermTag::Bound => self.env_get(env, n.a),
        }
    }

    #[inline(never)]
    fn eval_nat_lit(&mut self, lit_idx: u32) -> FResult<ValId> {
        if let Some(cached) = &self.nat_lit_cache[lit_idx as usize] {
            return Ok(match cached {
                CachedNat::Small(n) => self.mk_nat(*n),
                CachedNat::Big(bn) => {
                    let c = bn.clone();
                    self.mk_bignat(c)
                }
            });
        }
        let s = self.literals[lit_idx as usize].as_bytes();
        if s.is_empty() || !s.iter().all(|b| b.is_ascii_digit()) {
            return Err(self.reject("invalid natural number literal"));
        }
        if s.len() <= 20 {
            if let Ok(n) = unsafe { std::str::from_utf8_unchecked(s) }.parse::<u64>() {
                self.nat_lit_cache[lit_idx as usize] = Some(CachedNat::Small(n));
                return Ok(self.mk_nat(n));
            }
        }
        let Some(bn) = BigNat::parse_decimal(s) else {
            return Err(self.reject("invalid natural number literal"));
        };
        self.nat_lit_cache[lit_idx as usize] = Some(CachedNat::Big(bn.clone()));
        Ok(self.mk_bignat(bn))
    }

    #[cold]
    #[inline(never)]
    fn long_spine_len(&self, mut n: Node) -> usize {
        let mut k = 0usize;
        while n.tag == TermTag::App {
            k += 1;
            n = self.node(n.a);
        }
        k
    }

    #[inline(never)]
    fn try_fold_u64_nat_op(&mut self, name: u32, va: ValId, vb: ValId) -> Option<ValId> {
        let ra = self.rec(va);
        let rb = self.rec(vb);
        if ra.kind() != ValKind::Nat || rb.kind() != ValKind::Nat {
            return None;
        }
        let op = *self.native_nat_ops.get(name)?;
        let decl = *self.decls.get(name)?;
        if decl.seq >= self.cur_seq {
            return None;
        }
        let x = ra.nat_u64();
        let y = rb.nat_u64();
        match op {
            NatOp::Add => x.checked_add(y).map(|s| self.mk_nat(s)),
            NatOp::Sub => Some(self.mk_nat(x.saturating_sub(y))),
            NatOp::Mul => x.checked_mul(y).map(|p| self.mk_nat(p)),
            NatOp::Div => Some(self.mk_nat(x.checked_div(y).unwrap_or(0))),
            NatOp::Mod => Some(self.mk_nat(if y == 0 { x } else { x % y })),
            NatOp::Gcd => {
                let mut a = x;
                let mut b = y;
                while b != 0 {
                    let r = a % b;
                    a = b;
                    b = r;
                }
                Some(self.mk_nat(a))
            }
            NatOp::Beq => {
                if self.bool_true == 0 || self.bool_false == 0 {
                    return None;
                }
                Some(self.mk_const(
                    if x == y {
                        self.bool_true
                    } else {
                        self.bool_false
                    },
                    0,
                ))
            }
            NatOp::Ble => {
                if self.bool_true == 0 || self.bool_false == 0 {
                    return None;
                }
                Some(self.mk_const(
                    if x <= y {
                        self.bool_true
                    } else {
                        self.bool_false
                    },
                    0,
                ))
            }
            NatOp::Land => Some(self.mk_nat(x & y)),
            NatOp::Lor => Some(self.mk_nat(x | y)),
            NatOp::Xor => Some(self.mk_nat(x ^ y)),
            NatOp::ShiftRight => Some(self.mk_nat(if y >= 64 { 0 } else { x >> y })),
            NatOp::ShiftLeft => {
                if x == 0 || y == 0 {
                    Some(self.mk_nat(x))
                } else if y <= x.leading_zeros() as u64 {
                    Some(self.mk_nat(x << y))
                } else {
                    None
                }
            }
            NatOp::Pow => {
                if y == 0 {
                    Some(self.mk_nat(1))
                } else if x <= 1 {
                    Some(self.mk_nat(x))
                } else if y <= 63 {
                    x.checked_pow(y as u32).map(|p| self.mk_nat(p))
                } else {
                    None
                }
            }
            NatOp::ByteArraySize | NatOp::ByteArrayGetAsNat => None,
        }
    }

    /// Evaluate an application spine `f a1 a2 ... ak` iteratively!
    /// Uses `short_spine_len` to fill `val_stack` backwards in-place (ZERO expr_stack traffic,
    /// ZERO memset, and ZERO temporary buffer copy when calling `mk_app_from_stack`!).
    pub fn eval_spine(&mut self, mut id: u32, env: EnvId, sub: u32) -> FResult<ValId> {
        let mut n = self.node(id);
        let slen = n.short_spine_len();
        if slen == 1 {
            let arg = if n.c != 0 {
                self.env_get(env, n.c - 1)?
            } else {
                self.eval(n.b, env, sub)?
            };
            let fn_id = n.a;
            let fn_n = self.node(fn_id);
            if fn_n.tag == TermTag::Const {
                let head = self.eval_const_head(fn_id, fn_n, sub)?;
                let known_closed = !self.env_is_open(env);
                return self.mk_app1(head, arg, known_closed);
            }
            let head = self.eval_with_node(fn_id, fn_n, env, sub)?;
            return self.apply1(head, arg);
        }
        if slen == 2 {
            let a1 = if n.c != 0 {
                self.env_get(env, n.c - 1)?
            } else {
                self.eval(n.b, env, sub)?
            };
            let n1 = self.node(n.a);
            let a0 = if n1.c != 0 {
                self.env_get(env, n1.c - 1)?
            } else {
                self.eval(n1.b, env, sub)?
            };
            let fn_id = n1.a;
            let fn_n = self.node(fn_id);
            if fn_n.tag == TermTag::Const {
                if self.head_class(fn_n.a) == HC_NAT_OP
                    && !self.is_scratch
                    && !self.deriving
                    && self.nat_seq < self.cur_seq
                {
                    if let Some(folded) = self.try_fold_u64_nat_op(fn_n.a, a0, a1) {
                        return Ok(folded);
                    }
                }
                let head = self.eval_const_head(fn_id, fn_n, sub)?;
                let known_closed = !self.env_is_open(env);
                return self.mk_app2(head, a0, a1, known_closed);
            }
            let head = self.eval_with_node(fn_id, fn_n, env, sub)?;
            let vbase = self.val_stack.len();
            self.val_stack.reserve(2);
            unsafe {
                let dst = self.val_stack.as_mut_ptr().add(vbase);
                *dst = a0;
                *dst.add(1) = a1;
                self.val_stack.set_len(vbase + 2);
            }
            let res = self.apply_from_stack(head, vbase);
            self.val_stack.truncate(vbase);
            return res;
        }
        if unlikely(self.ite_active != 0 && slen == 5) {
            if let Some(v) = self.try_eval_ite(n, env, sub)? {
                return Ok(v);
            }
        }
        let k = if slen < crate::ast::SPINE_LIMIT {
            slen as usize
        } else {
            self.long_spine_len(n)
        };
        let vbase = self.val_stack.len();
        self.val_stack.reserve(k);
        let mut i = vbase + k;
        unsafe {
            self.val_stack.set_len(i);
        }
        while i > vbase {
            i -= 1;
            let arg_res = if n.c != 0 {
                self.env_get(env, n.c - 1)
            } else {
                self.eval(n.b, env, sub)
            };
            match arg_res {
                Ok(arg_val) => unsafe {
                    *self.val_stack.get_unchecked_mut(i) = arg_val;
                },
                Err(e) => {
                    self.val_stack.truncate(vbase);
                    return Err(e);
                }
            }
            id = n.a;
            n = self.node(id);
        }
        let res = if n.tag == TermTag::Const {
            match self.eval_const_head(id, n, sub) {
                Ok(head) => {
                    let known_closed = !self.env_is_open(env);
                    self.mk_app_from_stack_inner(head, vbase, vbase + k, known_closed)
                }
                Err(e) => Err(e),
            }
        } else {
            match self.eval_with_node(id, n, env, sub) {
                Ok(head) => self.apply_from_stack(head, vbase),
                Err(e) => Err(e),
            }
        };
        self.val_stack.truncate(vbase);
        res
    }

    #[cold]
    #[inline(never)]
    fn is_unary_const_chain_start(&self, id: u32) -> bool {
        let n = self.node(id);
        n.tag == TermTag::App
            && n.short_spine_len() == 1
            && n.c == 0
            && self.node(n.a).tag == TermTag::Const
            && self.node(n.b).tag == TermTag::App
    }

    #[cold]
    #[inline(never)]
    fn eval_unary_const_chain(&mut self, id: u32, env: EnvId, sub: u32) -> FResult<ValId> {
        let ebase = self.expr_stack.len();
        let res = (|| -> FResult<ValId> {
            let mut cur_id = id;
            let mut cur_n = self.node(cur_id);
            let mut cached_val = VAL_NONE;
            while cur_n.tag == TermTag::App
                && cur_n.short_spine_len() == 1
                && cur_n.c == 0
                && self.node(cur_n.a).tag == TermTag::Const
            {
                if cur_id != id {
                    let s = if cur_n.is_level_dep() { sub } else { 0 };
                    if cur_n.is_closed() {
                        let k0 = pack_u64(cur_id, s);
                        let h = mix_key96(k0, ENV_EMPTY);
                        let known = self.tables.evals.get(k0, ENV_EMPTY, h);
                        if known != VAL_NONE {
                            cached_val = known;
                            break;
                        }
                    } else {
                        let key = pack_u64(cur_id, s);
                        let h = mix_key(key);
                        let last = self.tables.agrees.get(key, h);
                        if last != 0 {
                            let prev = (last >> 32) as EnvId;
                            let ok = prev == env
                                || if cur_n.support_sat <= 64 {
                                    self.agree(prev, env, self.fact_mask(cur_id))
                                } else {
                                    self.deep_agree(prev, env, cur_id)
                                };
                            if ok {
                                let v = last as ValId;
                                if prev != env {
                                    self.tables.agrees.put(key, h, pack_u64(env, v));
                                }
                                cached_val = v;
                                break;
                            }
                        }
                    }
                }
                self.expr_stack.push(cur_id);
                cur_id = cur_n.b;
                cur_n = self.node(cur_id);
            }
            let mut val = if cached_val != VAL_NONE {
                cached_val
            } else {
                self.eval_with_node(cur_id, cur_n, env, sub)?
            };
            let known_closed = !self.env_is_open(env);
            while self.expr_stack.len() > ebase {
                let app_id = self.expr_stack.pop().unwrap();
                let app_n = self.node(app_id);
                let fn_n = self.node(app_n.a);
                self.tick()?;
                let head = self.eval_const_head(app_n.a, fn_n, sub)?;
                val = self.mk_app1(head, val, known_closed)?;
                if app_id != id {
                    let s = if app_n.is_level_dep() { sub } else { 0 };
                    if app_n.is_closed() {
                        let k0 = pack_u64(app_id, s);
                        let h = mix_key96(k0, ENV_EMPTY);
                        self.tables.evals.put(k0, ENV_EMPTY, h, val);
                    } else {
                        let key = pack_u64(app_id, s);
                        let h = mix_key(key);
                        self.tables.agrees.put(key, h, pack_u64(env, val));
                    }
                }
            }
            Ok(val)
        })();
        if res.is_err() {
            self.expr_stack.truncate(ebase);
        }
        res
    }

    /// Short-circuit `ite α c h t f` when `ite_active != 0` (expensive declarations).
    #[inline(never)]
    fn try_eval_ite(&mut self, else_n: Node, env: EnvId, sub: u32) -> FResult<Option<ValId>> {
        let then_n = self.node(else_n.a);
        let inst_n = self.node(then_n.a);
        let cond_n = self.node(inst_n.a);
        let type_n = self.node(cond_n.a);
        let head = self.node(type_n.a);
        if head.tag != TermTag::Const || head.a != self.ite_active {
            return Ok(None);
        }
        let inst_val = if inst_n.c != 0 {
            self.env_get(env, inst_n.c - 1)?
        } else {
            self.eval(inst_n.b, env, sub)?
        };
        let w = self.bounded_whnf(inst_val, ITE_PROBE_BUDGET)?;
        if w == VAL_NONE {
            return Ok(None);
        }
        let choice = self.ite_choice(w);
        if choice > 0 {
            let v = if then_n.c != 0 {
                self.env_get(env, then_n.c - 1)?
            } else {
                self.eval(then_n.b, env, sub)?
            };
            return Ok(Some(v));
        }
        if choice < 0 {
            let v = if else_n.c != 0 {
                self.env_get(env, else_n.c - 1)?
            } else {
                self.eval(else_n.b, env, sub)?
            };
            return Ok(Some(v));
        }
        Ok(None)
    }

    fn ite_choice(&self, w: ValId) -> i32 {
        let r = self.rec(w);
        if r.kind() != ValKind::App || r.d() != 2 {
            return 0;
        }
        let h = self.rec(r.a);
        if h.kind() != ValKind::Const {
            return 0;
        }
        if h.a == self.dec_is_true {
            1
        } else if h.a == self.dec_is_false {
            -1
        } else {
            0
        }
    }

    /// Instantiate a Binder closure (Lam or Pi) at `arg`.
    #[inline(always)]
    pub fn enter_binder(&mut self, binder: ValId, arg: ValId) -> FResult<ValId> {
        let key = pack_u64(binder, arg);
        let h = mix_key(key);
        let raw = self.tables.insts.get(key, h);
        let known = raw as ValId;
        if known != VAL_NONE {
            return Ok(known);
        }
        self.enter_binder_miss(binder, arg, key, h)
    }

    #[inline(never)]
    pub(crate) fn enter_binder_miss(
        &mut self,
        binder: ValId,
        arg: ValId,
        key: u64,
        h: u64,
    ) -> FResult<ValId> {
        self.rec_depth += 1;
        if unlikely(self.rec_depth > MAX_REC_DEPTH) {
            self.rec_depth -= 1;
            return Err(self.decline("recursion depth limit"));
        }
        let r = self.rec(binder);
        let body = r.a;
        let bn = self.node(body);
        let res = if !r.is_typed() {
            if bn.tag == TermTag::Bound {
                if bn.a == 0 {
                    Ok(arg)
                } else {
                    self.env_get(r.c, bn.a - 1)
                }
            } else if bn.is_closed() {
                self.eval_with_node(body, bn, ENV_EMPTY, r.d())
            } else {
                let a = if bn.reads_zero() { arg } else { VAL_UNUSED };
                let env = self.push_env(r.c, a);
                self.eval_with_node(body, bn, env, r.d())
            }
        } else {
            // Typed closure (codomain of a lambda's inferred type): infer body type!
            let env = self.push_env(r.c, arg);
            self.infer(body, env, r.d(), false)
        };
        self.rec_depth -= 1;
        let v = res?;
        self.tables.insts.put(key, h, (1u64 << 32) | (v as u64));
        Ok(v)
    }

    /// Apply `head` to a single argument `arg`.
    #[inline(always)]
    pub fn apply1(&mut self, head: ValId, arg: ValId) -> FResult<ValId> {
        let r = self.rec(head);
        match r.kind() {
            ValKind::Const => return self.mk_app1(head, arg, false),
            ValKind::Binder if !r.is_pi() => return self.enter_binder(head, arg),
            _ => {}
        }
        let base = self.val_stack.len();
        self.val_stack.push(arg);
        let res = self.apply_from_stack(head, base);
        self.val_stack.truncate(base);
        res
    }

    /// Apply `head` to a slice of arguments.
    pub fn apply_slice(&mut self, head: ValId, args: &[ValId]) -> FResult<ValId> {
        if args.is_empty() {
            return Ok(head);
        }
        let base = self.val_stack.len();
        self.val_stack.extend_from_slice(args);
        let res = self.apply_from_stack(head, base);
        self.val_stack.truncate(base);
        res
    }

    /// Apply `head` to `self.val_stack[base..]` (beta-reducing lambdas, flattening App spines).
    pub fn apply_from_stack(&mut self, mut head: ValId, mut start: usize) -> FResult<ValId> {
        let end = self.val_stack.len();
        if start >= end {
            return Ok(head);
        }
        loop {
            head = self.force(head)?;
            let r = self.rec(head);
            match r.kind() {
                ValKind::Binder if !r.is_pi() => {
                    // Beta-reduce chains of lambdas without building intermediate closures
                    // when possible!
                    let arg = unsafe { *self.val_stack.get_unchecked(start) };
                    start += 1;
                    // Fast beta-chain fusion if body is a non-typed Lam and more args remain
                    let mut body = r.a;
                    let mut bn = self.node(body);
                    let mut capture = r.c;
                    let sub = r.d();
                    if start < end && !r.is_typed() && bn.tag == TermTag::Lam {
                        let a0 = if bn.reads_zero() { arg } else { VAL_UNUSED };
                        capture = self.push_env(capture, a0);
                        while start < end && bn.tag == TermTag::Lam {
                            self.tick()?;
                            let next_arg = unsafe { *self.val_stack.get_unchecked(start) };
                            start += 1;
                            body = bn.b;
                            bn = self.node(body);
                            let a = if bn.reads_zero() {
                                next_arg
                            } else {
                                VAL_UNUSED
                            };
                            capture = self.push_env(capture, a);
                        }
                        head = if bn.is_closed() {
                            self.eval_with_node(body, bn, ENV_EMPTY, sub)?
                        } else {
                            self.eval_with_node(body, bn, capture, sub)?
                        };
                    } else {
                        head = self.enter_binder(head, arg)?;
                    }
                    if start >= end {
                        return Ok(head);
                    }
                }
                ValKind::App => {
                    // Flatten nested App without heap allocation!
                    let existing_start = r.b as usize;
                    let existing_len = r.d() as usize;
                    let real_head = r.a;
                    return self.mk_app_flatten_from_stack(
                        real_head,
                        existing_start,
                        existing_len,
                        r.is_open(),
                        start,
                        end,
                    );
                }
                ValKind::Const => {
                    if end - start == 2
                        && self.head_class(r.a) == HC_NAT_OP
                        && !self.is_scratch
                        && !self.deriving
                        && self.nat_seq < self.cur_seq
                    {
                        let va = unsafe { *self.val_stack.get_unchecked(start) };
                        let vb = unsafe { *self.val_stack.get_unchecked(start + 1) };
                        if let Some(folded) = self.try_fold_u64_nat_op(r.a, va, vb) {
                            return Ok(folded);
                        }
                    }
                    return self.mk_app_from_stack(head, start, end);
                }
                _ => {
                    return self.mk_app_from_stack(head, start, end);
                }
            }
        }
    }

    #[inline(always)]
    pub fn head_val(&self, v: ValId) -> ValId {
        let r = self.rec(v);
        if r.kind() == ValKind::App {
            r.a
        } else {
            v
        }
    }

    #[inline(always)]
    pub fn app_nargs(&self, v: ValId) -> usize {
        let r = self.rec(v);
        if r.kind() == ValKind::App {
            r.d() as usize
        } else {
            0
        }
    }

    #[inline(always)]
    pub fn is_nat(&self, v: ValId) -> bool {
        matches!(self.val_kind(v), ValKind::Nat | ValKind::BigNat)
    }

    pub fn same_nat(&self, a: ValId, b: ValId) -> bool {
        let ra = self.rec(a);
        let rb = self.rec(b);
        match (ra.kind(), rb.kind()) {
            (ValKind::Nat, ValKind::Nat) => ra.a == rb.a && ra.b == rb.b,
            (ValKind::BigNat, ValKind::BigNat) => {
                ra.a == rb.a
                    || self.store.bignats.limbs(ra.a as usize)
                        == self.store.bignats.limbs(rb.a as usize)
            }
            _ => false,
        }
    }
}

/// Branchless skip-2 environment agreement kernel using `cmove` + BMI2 `shrx`.
/// Eliminates branch mispredictions across mixed `00` / `01` / `10` / `11` de Bruijn masks.
#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
#[inline(always)]
unsafe fn agree_asm(ptr: *const EnvRec, a: u32, b: u32, mask: u64) -> bool {
    let res: u32;
    core::arch::asm!(
        "2:",
        "test {a:e}, {a:e}",
        "jz 4f",
        "test {b:e}, {b:e}",
        "jz 4f",
        "cmp {a:e}, {b:e}",
        "je 5f",
        "mov {ra:e}, {a:e}",
        "shl {ra:r}, 4",
        "mov {rb:e}, {b:e}",
        "shl {rb:r}, 4",
        "test {m:e}, 1",
        "jz 3f",
        "mov {t0:e}, dword ptr [{ptr} + {ra}]",
        "cmp {t0:e}, dword ptr [{ptr} + {rb}]",
        "jne 4f",
        "3:",
        "mov {a:e}, dword ptr [{ptr} + {ra} + 4]",
        "mov {b:e}, dword ptr [{ptr} + {rb} + 4]",
        "mov {ra:e}, dword ptr [{ptr} + {ra} + 8]",
        "mov {rb:e}, dword ptr [{ptr} + {rb} + 8]",
        "test {m:e}, 2",
        "cmove {a:e}, {ra:e}",
        "cmove {b:e}, {rb:e}",
        "mov {t0:e}, 1",
        "mov {ra:e}, 2",
        "cmove {t0:e}, {ra:e}",
        "shrx {m:r}, {m:r}, {t0:r}",
        "test {m:r}, {m:r}",
        "jnz 2b",
        "5:",
        "mov {res:e}, 1",
        "jmp 6f",
        "4:",
        "xor {res:e}, {res:e}",
        "6:",
        ptr = in(reg) ptr,
        a = inout(reg) a => _,
        b = inout(reg) b => _,
        m = inout(reg) mask => _,
        ra = out(reg) _,
        rb = out(reg) _,
        t0 = out(reg) _,
        res = lateout(reg) res,
        options(pure, readonly, nostack),
    );
    res != 0
}
