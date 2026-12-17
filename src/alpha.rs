//! Zero-allocation, SipHash-free alpha-equivalence memoization cache for heavy declarations.
//!
//! Replaces `HashMap<Vec<u32>, ValId>` (which dominated 15.5% of instructions on `decide +kernel`
//! workloads due to per-lookup SipHash + heap allocations) with flat open-addressing `SpineSlot`
//! tables, multiply-xorshift slice hashing, and a recursion-safe `key_stack`.

use crate::ast::TermTag;
use crate::env::{AlphaNodeEntry, AlphaResultSpan, AlphaShapeSpan, Kernel};
use crate::error::FResult;
use crate::tables::{mix_key, SpineSlot};
use crate::value::{EnvId, ValId, VAL_NONE};

const ALPHA_WALK_LIMIT: i32 = 20_000;
const ALPHA_CELL_LIMIT: i32 = 120_000;
const ALPHA_NODE_LIMIT: usize = 500_000;
const ALPHA_RESULT_LIMIT: usize = 500_000;

pub const ALPHA_EVAL: u32 = 1;
pub const ALPHA_INFER: u32 = 2;
pub const ALPHA_CHECK: u32 = 3;

#[derive(Clone, Copy, Debug)]
pub struct AlphaKeyHandle {
    pub stack_base: usize,
    pub tag: u32,
}

#[inline(always)]
fn hash_u32_slice(slice: &[u32]) -> u64 {
    let mut h = (slice.len() as u64).wrapping_mul(0x9e3779b97f4a7c15);
    let ptr = slice.as_ptr();
    let len = slice.len();
    let mut i = 0usize;
    while i < len {
        let x = unsafe { *ptr.add(i) };
        h = (h ^ (x as u64)).wrapping_mul(0x517cc1b727220a95);
        i += 1;
    }
    h ^ (h >> 32)
}

impl Kernel {
    #[inline(always)]
    fn alpha_get_node(&self, id: u32) -> Option<AlphaNodeEntry> {
        let k = (id as u64) + 1;
        let idx = self.alpha.node_map.get(k, mix_key(k));
        if idx == 0 {
            None
        } else {
            Some(unsafe { *self.alpha.node_entries.get_unchecked((idx - 1) as usize) })
        }
    }

    fn alpha_intern_shape(&mut self, key: &[u32]) -> u32 {
        let h = hash_u32_slice(key);
        let tag = h as u32;
        if (self.alpha.shape_count + 1) * 2 >= self.alpha.shape_slots.len() {
            self.alpha_grow_shapes();
        }
        let mask = self.alpha.shape_mask;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.alpha.shape_slots.get_unchecked(idx) };
            if slot.val == 0 {
                let start = self.alpha.shape_keys.len() as u32;
                self.alpha.shape_keys.extend_from_slice(key);
                let sid = self.alpha.shape_spans.len() as u32;
                self.alpha.shape_spans.push(AlphaShapeSpan {
                    start,
                    len: key.len() as u16,
                });
                unsafe {
                    *self.alpha.shape_slots.get_unchecked_mut(idx) = SpineSlot { tag, val: sid };
                }
                self.alpha.shape_count += 1;
                return sid;
            }
            if slot.tag == tag {
                let sp = unsafe { *self.alpha.shape_spans.get_unchecked(slot.val as usize) };
                if sp.len as usize == key.len() {
                    let s = sp.start as usize;
                    if &self.alpha.shape_keys[s..s + sp.len as usize] == key {
                        return slot.val;
                    }
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn alpha_grow_shapes(&mut self) {
        let new_cap = self.alpha.shape_slots.len() * 2;
        let mut new_slots = vec![SpineSlot::default(); new_cap];
        let mask = new_cap - 1;
        for &slot in &self.alpha.shape_slots {
            if slot.val == 0 {
                continue;
            }
            let mut idx = (slot.tag as usize) & mask;
            while new_slots[idx].val != 0 {
                idx = (idx + 1) & mask;
            }
            new_slots[idx] = slot;
        }
        self.alpha.shape_slots = new_slots;
        self.alpha.shape_mask = mask;
    }

    #[cold]
    #[inline(never)]
    fn alpha_grow_results(&mut self) {
        let new_cap = self.alpha.result_slots.len() * 2;
        let mut new_slots = vec![SpineSlot::default(); new_cap];
        let mask = new_cap - 1;
        for &slot in &self.alpha.result_slots {
            if slot.val == 0 {
                continue;
            }
            let mut idx = (slot.tag as usize) & mask;
            while new_slots[idx].val != 0 {
                idx = (idx + 1) & mask;
            }
            new_slots[idx] = slot;
        }
        self.alpha.result_slots = new_slots;
        self.alpha.result_mask = mask;
    }

    fn alpha_build(&mut self, root: u32) -> Option<AlphaNodeEntry> {
        if let Some(entry) = self.alpha_get_node(root) {
            return Some(entry);
        }
        let mut walk = ALPHA_WALK_LIMIT;
        let mut cells = ALPHA_CELL_LIMIT;
        let mut stack = std::mem::take(&mut self.alpha.build_stack);
        let mut slots_buf = std::mem::take(&mut self.alpha.build_slots);
        let mut key_buf = std::mem::take(&mut self.alpha.build_key);
        stack.clear();
        stack.push((root, false));
        let mut ok = true;
        while let Some((id, ready)) = stack.pop() {
            walk -= 1;
            if walk < 0 {
                ok = false;
                break;
            }
            if self.alpha_get_node(id).is_some() {
                continue;
            }
            let n = self.node(id);
            let mut children: [(u32, bool); 3] = [(0, false); 3];
            let nch = match n.tag {
                TermTag::App => {
                    children[0] = (n.a, false);
                    children[1] = (n.b, false);
                    2
                }
                TermTag::Lam | TermTag::Pi => {
                    children[0] = (n.a, false);
                    children[1] = (n.b, true);
                    2
                }
                TermTag::Let => {
                    children[0] = (n.a, false);
                    children[1] = (n.b, false);
                    children[2] = (n.c, true);
                    3
                }
                TermTag::Proj => {
                    children[0] = (n.c, false);
                    1
                }
                TermTag::Annot => {
                    children[0] = (n.a, false);
                    1
                }
                _ => 0,
            };
            if !ready && nch > 0 {
                stack.push((id, true));
                for &(cid, _) in &children[..nch] {
                    if self.alpha_get_node(cid).is_none() {
                        stack.push((cid, false));
                    }
                }
                continue;
            }
            if self.alpha.node_entries.len() >= ALPHA_NODE_LIMIT {
                ok = false;
                break;
            }
            slots_buf.clear();
            key_buf.clear();
            key_buf.push(n.tag as u32);
            if n.tag == TermTag::Bound {
                slots_buf.push(n.a);
            } else if nch == 0 {
                key_buf.push(n.a);
                key_buf.push(n.b);
                key_buf.push(n.c);
            } else {
                if n.tag == TermTag::Proj {
                    key_buf.push(n.a);
                    key_buf.push(n.b);
                }
                for &(cid, is_binder) in &children[..nch] {
                    let Some(cshape) = self.alpha_get_node(cid) else {
                        ok = false;
                        break;
                    };
                    key_buf.push(cshape.shape);
                    key_buf.push(cshape.slot_len as u32);
                    let cs_start = cshape.slot_start as usize;
                    let cs_end = cs_start + cshape.slot_len as usize;
                    for &idx in &self.alpha.slot_pool[cs_start..cs_end] {
                        cells -= (slots_buf.len() as i32) + 1;
                        if cells < 0 {
                            ok = false;
                            break;
                        }
                        if is_binder && idx == 0 {
                            key_buf.push(0);
                        } else {
                            let outer = idx - (is_binder as u32);
                            let pos = if let Some(p) = slots_buf.iter().position(|&x| x == outer) {
                                p + 1
                            } else {
                                slots_buf.push(outer);
                                slots_buf.len()
                            };
                            key_buf.push(pos as u32);
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if key_buf.len() > u16::MAX as usize || slots_buf.len() > u16::MAX as usize {
                ok = false;
                break;
            }
            let shape_id = self.alpha_intern_shape(&key_buf);
            let slot_start = self.alpha.slot_pool.len() as u32;
            let slot_len = slots_buf.len() as u16;
            self.alpha.slot_pool.extend_from_slice(&slots_buf);
            let entry_idx = self.alpha.node_entries.len() as u64;
            self.alpha.node_entries.push(AlphaNodeEntry {
                shape: shape_id,
                slot_start,
                slot_len,
            });
            let k = (id as u64) + 1;
            self.alpha.node_map.put(k, mix_key(k), entry_idx + 1);
        }
        self.alpha.build_stack = stack;
        self.alpha.build_slots = slots_buf;
        self.alpha.build_key = key_buf;
        if ok {
            self.alpha_get_node(root)
        } else {
            None
        }
    }

    /// Look up `(mode, shape(id), sub, env[slots])` with ZERO heap allocation and ZERO SipHash.
    /// On a miss (`known == VAL_NONE`), the key stays on `alpha.key_stack[handle.stack_base..]`
    /// and the caller MUST invoke either `alpha_insert(handle, val)` or `alpha_abort(handle)`.
    pub fn alpha_lookup(
        &mut self,
        id: u32,
        env: EnvId,
        sub: u32,
        mode: u32,
    ) -> FResult<Option<(AlphaKeyHandle, ValId)>> {
        if self.alpha.disabled {
            return Ok(None);
        }
        let probes = self.alpha.probes;
        if (probes >= 4096 && (probes & 4095) == 0 && self.alpha.hits * 20 < probes)
            || self.alpha.result_count >= ALPHA_RESULT_LIMIT.min(250_000)
        {
            self.alpha.disabled = true;
            self.alpha_on = false;
            return Ok(None);
        }
        self.alpha.probes = probes + 1;
        let Some(entry) = self.alpha_build(id) else {
            return Ok(None);
        };
        let stack_base = self.alpha.key_stack.len();
        let slen = entry.slot_len as usize;
        if slen + 3 > u16::MAX as usize {
            return Ok(None);
        }
        self.alpha.key_stack.reserve(slen + 3);
        self.alpha.key_stack.push(mode);
        self.alpha.key_stack.push(entry.shape);
        self.alpha.key_stack.push(sub);
        let s_start = entry.slot_start as usize;
        for i in 0..slen {
            let slot_idx = unsafe { *self.alpha.slot_pool.get_unchecked(s_start + i) };
            match self.env_get(env, slot_idx) {
                Ok(v) => self.alpha.key_stack.push(v),
                Err(e) => {
                    self.alpha.key_stack.truncate(stack_base);
                    return Err(e);
                }
            }
        }
        let key = unsafe { self.alpha.key_stack.get_unchecked(stack_base..) };
        let h = hash_u32_slice(key);
        let tag = h as u32;
        let mask = self.alpha.result_mask;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.alpha.result_slots.get_unchecked(idx) };
            if slot.val == 0 {
                return Ok(Some((AlphaKeyHandle { stack_base, tag }, VAL_NONE)));
            }
            if slot.tag == tag {
                let sp = unsafe { *self.alpha.result_spans.get_unchecked(slot.val as usize) };
                if sp.len as usize == key.len() {
                    let s = sp.start as usize;
                    let existing =
                        unsafe { self.alpha.result_keys.get_unchecked(s..s + sp.len as usize) };
                    if existing == key {
                        self.alpha.hits += 1;
                        self.alpha.key_stack.truncate(stack_base);
                        return Ok(Some((AlphaKeyHandle { stack_base, tag }, sp.val)));
                    }
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    pub fn alpha_abort(&mut self, handle: AlphaKeyHandle) {
        self.alpha.key_stack.truncate(handle.stack_base);
    }

    pub fn alpha_insert(&mut self, handle: AlphaKeyHandle, val: ValId) {
        if self.alpha.result_count >= ALPHA_RESULT_LIMIT {
            self.alpha.key_stack.truncate(handle.stack_base);
            return;
        }
        if (self.alpha.result_count + 1) * 2 >= self.alpha.result_slots.len() {
            self.alpha_grow_results();
        }
        let key_len = self.alpha.key_stack.len() - handle.stack_base;
        let tag = handle.tag;
        let mask = self.alpha.result_mask;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.alpha.result_slots.get_unchecked(idx) };
            if slot.val == 0 {
                let start = self.alpha.result_keys.len() as u32;
                let key_slice = &self.alpha.key_stack[handle.stack_base..];
                self.alpha.result_keys.extend_from_slice(key_slice);
                let rid = self.alpha.result_spans.len() as u32;
                self.alpha.result_spans.push(AlphaResultSpan {
                    start,
                    len: key_len as u16,
                    val,
                });
                unsafe {
                    *self.alpha.result_slots.get_unchecked_mut(idx) = SpineSlot { tag, val: rid };
                }
                self.alpha.result_count += 1;
                self.alpha.key_stack.truncate(handle.stack_base);
                return;
            }
            if slot.tag == tag {
                let sp = unsafe { *self.alpha.result_spans.get_unchecked(slot.val as usize) };
                if sp.len as usize == key_len {
                    let s = sp.start as usize;
                    if self.alpha.result_keys[s..s + key_len]
                        == self.alpha.key_stack[handle.stack_base..]
                    {
                        unsafe {
                            self.alpha
                                .result_spans
                                .get_unchecked_mut(slot.val as usize)
                                .val = val;
                        }
                        self.alpha.key_stack.truncate(handle.stack_base);
                        return;
                    }
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline(never)]
    pub fn eval_open_alpha(&mut self, id: u32, env: EnvId, sub: u32) -> FResult<Option<ValId>> {
        let Some((handle, known)) = self.alpha_lookup(id, env, sub, ALPHA_EVAL)? else {
            return Ok(None);
        };
        if known != VAL_NONE {
            return Ok(Some(known));
        }
        let res = (|| -> FResult<ValId> {
            self.tick()?;
            self.eval_spine(id, env, sub)
        })();
        match res {
            Ok(v) => {
                self.alpha_insert(handle, v);
                Ok(Some(v))
            }
            Err(e) => {
                self.alpha_abort(handle);
                Err(e)
            }
        }
    }

    #[inline(never)]
    pub fn eval_lambda_alpha(
        &mut self,
        id: u32,
        n: crate::ast::Node,
        env: EnvId,
        sub: u32,
    ) -> FResult<Option<ValId>> {
        let Some((handle, known)) = self.alpha_lookup(id, env, sub, ALPHA_EVAL)? else {
            return Ok(None);
        };
        if known != VAL_NONE {
            return Ok(Some(known));
        }
        let res = (|| -> FResult<ValId> {
            let inner = self.trim_env(env, id)?;
            self.tick()?;
            let dom = self.mk_delayed(n.a, inner, sub)?;
            self.mk_binder(false, false, n.b, dom, inner, sub)
        })();
        match res {
            Ok(v) => {
                self.alpha_insert(handle, v);
                Ok(Some(v))
            }
            Err(e) => {
                self.alpha_abort(handle);
                Err(e)
            }
        }
    }
}
