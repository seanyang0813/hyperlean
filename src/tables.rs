//! Compact cache-aligned hash tables and direct-mapped memo windows.
//!
//! Direct-mapped `ScopeWindow`/`TrimWindow` design inspired by `Lean.jl`; stored-hash
//! `SpineTable::grow` inspired by Filliâtre & Conchon (ML Workshop 2006 §2.1).
//! See `ACKNOWLEDGMENTS.md`.

use crate::name::fast_hash_u64;
use std::alloc::{alloc_zeroed, handle_alloc_error, Layout};

#[inline]
pub fn alloc_zeroed_vec<T: Copy>(len: usize) -> Vec<T> {
    if len == 0 || std::mem::size_of::<T>() == 0 {
        return Vec::new();
    }
    let layout = Layout::array::<T>(len).expect("table layout overflow");
    let ptr = unsafe { alloc_zeroed(layout) as *mut T };
    if ptr.is_null() {
        handle_alloc_error(layout);
    }
    unsafe { Vec::from_raw_parts(ptr, len, len) }
}

#[inline(always)]
pub fn mix_key(k: u64) -> u64 {
    fast_hash_u64(k)
}

#[inline(always)]
pub fn mix_key96(a: u64, b: u32) -> u64 {
    let h = (a ^ ((b as u64).wrapping_mul(0x9e3779b97f4a7c15))).wrapping_mul(0x517cc1b727220a95);
    h ^ (h >> 32)
}

/// Direct-mapped 16-byte cache slot (`u64 -> u64`, `val == 0` means empty).
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct ScopeSlot {
    pub key: u64,
    pub val: u64,
}

pub struct ScopeWindow {
    pub entries: Vec<ScopeSlot>,
    pub mask: usize,
    pub dirty: bool,
}

impl ScopeWindow {
    pub fn new(cap: usize) -> Self {
        debug_assert!(cap.is_power_of_two());
        Self {
            entries: alloc_zeroed_vec(cap),
            mask: cap - 1,
            dirty: false,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if !self.dirty {
            return;
        }
        self.entries.fill(ScopeSlot::default());
        self.dirty = false;
    }

    pub fn resize_clear(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        self.entries = alloc_zeroed_vec(new_cap);
        self.mask = new_cap - 1;
        self.dirty = false;
    }

    #[inline(always)]
    pub fn get(&self, key: u64, h: u64) -> u64 {
        let s = unsafe { *self.entries.get_unchecked((h as usize) & self.mask) };
        if s.key == key {
            s.val
        } else {
            0
        }
    }

    #[inline(always)]
    pub fn put(&mut self, key: u64, h: u64, val: u64) {
        self.dirty = true;
        unsafe {
            *self.entries.get_unchecked_mut((h as usize) & self.mask) = ScopeSlot { key, val };
        }
    }
}

/// Direct-mapped 16-byte cache slot (`(u64, u32) -> u32`, `val == 0` means empty).
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct Entry96 {
    pub k0: u64,
    pub k1: u32,
    pub val: u32,
}

pub struct TrimWindow {
    pub entries: Vec<Entry96>,
    pub mask: usize,
    pub dirty: bool,
}

impl TrimWindow {
    pub fn new(cap: usize) -> Self {
        debug_assert!(cap.is_power_of_two());
        Self {
            entries: alloc_zeroed_vec(cap),
            mask: cap - 1,
            dirty: false,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if !self.dirty {
            return;
        }
        self.entries.fill(Entry96::default());
        self.dirty = false;
    }

    pub fn resize_clear(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        self.entries = alloc_zeroed_vec(new_cap);
        self.mask = new_cap - 1;
        self.dirty = false;
    }

    #[inline(always)]
    pub fn get(&self, k0: u64, k1: u32, h: u64) -> u32 {
        let s = unsafe { *self.entries.get_unchecked((h as usize) & self.mask) };
        if s.k0 == k0 && s.k1 == k1 {
            s.val
        } else {
            0
        }
    }

    #[inline(always)]
    pub fn put(&mut self, k0: u64, k1: u32, h: u64, val: u32) {
        self.dirty = true;
        unsafe {
            *self.entries.get_unchecked_mut((h as usize) & self.mask) = Entry96 { k0, k1, val };
        }
    }
}

/// Exact open-addressing hash table (`(u64, u32) -> u32`, `val == 0` means empty).
/// 16 bytes per entry (4 per cache line), linear probing, 50% max load factor.
pub struct Memo96 {
    pub entries: Vec<Entry96>,
    pub mask: usize,
    pub count: usize,
    pub base_cap: usize,
}

impl Memo96 {
    pub fn new(cap: usize) -> Self {
        debug_assert!(cap.is_power_of_two());
        Self {
            entries: alloc_zeroed_vec(cap),
            mask: cap - 1,
            count: 0,
            base_cap: cap,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if self.count == 0 {
            return;
        }
        self.entries.fill(Entry96::default());
        self.count = 0;
    }

    #[inline]
    pub fn recycle(&mut self) {
        if self.count == 0 {
            return;
        }
        let want = (self.count * 4).next_power_of_two().max(self.base_cap);
        if want < self.entries.len() {
            self.entries = Vec::new();
            self.entries = alloc_zeroed_vec(want);
            self.mask = want - 1;
            self.count = 0;
        } else {
            self.entries.fill(Entry96::default());
            self.count = 0;
        }
    }

    #[inline]
    pub fn recycle_capped(&mut self, max_cap: usize) {
        let cap = max_cap.max(self.base_cap);
        if self.entries.len() > cap {
            self.entries = Vec::new();
            self.entries = alloc_zeroed_vec(cap);
            self.mask = cap - 1;
            self.count = 0;
        } else if self.count > 0 {
            self.entries.fill(Entry96::default());
            self.count = 0;
        }
    }

    #[inline(always)]
    pub fn get(&self, k0: u64, k1: u32, h: u64) -> u32 {
        let mask = self.mask;
        let mut idx = (h as usize) & mask;
        loop {
            let e = unsafe { *self.entries.get_unchecked(idx) };
            if e.val == 0 {
                return 0;
            }
            if e.k0 == k0 && e.k1 == k1 {
                return e.val;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline(always)]
    pub fn put(&mut self, k0: u64, k1: u32, h: u64, val: u32) {
        debug_assert!(val != 0);
        if (self.count + 1) * 3 >= self.entries.len() * 2 {
            self.grow();
        }
        let mask = self.mask;
        let mut idx = (h as usize) & mask;
        loop {
            let e = unsafe { self.entries.get_unchecked_mut(idx) };
            if e.val == 0 {
                *e = Entry96 { k0, k1, val };
                self.count += 1;
                return;
            }
            if e.k0 == k0 && e.k1 == k1 {
                e.val = val;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    pub fn reserve_empty(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        if self.count == 0 && new_cap > self.entries.len() {
            self.entries = alloc_zeroed_vec(new_cap);
            self.mask = new_cap - 1;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = if self.entries.len() < (1 << 20) {
            self.entries.len() * 4
        } else {
            self.entries.len() * 2
        };
        let mask = new_cap - 1;
        let mut next: Vec<Entry96> = alloc_zeroed_vec(new_cap);
        for e in &self.entries {
            if e.val == 0 {
                continue;
            }
            let h = mix_key96(e.k0, e.k1);
            let mut idx = (h as usize) & mask;
            while unsafe { next.get_unchecked(idx).val } != 0 {
                idx = (idx + 1) & mask;
            }
            unsafe {
                *next.get_unchecked_mut(idx) = *e;
            }
        }
        self.entries = next;
        self.mask = mask;
    }
}

/// Exact open-addressing hash table (`u64 -> u64`, `val == 0` means empty).
#[derive(Clone)]
pub struct Memo64 {
    pub entries: Vec<ScopeSlot>,
    pub mask: usize,
    pub count: usize,
    pub base_cap: usize,
}

impl Memo64 {
    pub fn new(cap: usize) -> Self {
        debug_assert!(cap.is_power_of_two());
        Self {
            entries: alloc_zeroed_vec(cap),
            mask: cap - 1,
            count: 0,
            base_cap: cap,
        }
    }

    #[inline]
    pub fn reserve_empty(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        if self.count == 0 && new_cap > self.entries.len() {
            self.entries = alloc_zeroed_vec(new_cap);
            self.mask = new_cap - 1;
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if self.count == 0 {
            return;
        }
        self.entries.fill(ScopeSlot::default());
        self.count = 0;
    }

    #[inline]
    pub fn recycle(&mut self) {
        if self.count == 0 {
            return;
        }
        let want = (self.count * 4).next_power_of_two().max(self.base_cap);
        if want < self.entries.len() {
            self.entries = Vec::new();
            self.entries = alloc_zeroed_vec(want);
            self.mask = want - 1;
            self.count = 0;
        } else {
            self.entries.fill(ScopeSlot::default());
            self.count = 0;
        }
    }

    #[inline]
    pub fn recycle_capped(&mut self, max_cap: usize) {
        let cap = max_cap.max(self.base_cap);
        if self.entries.len() > cap {
            self.entries = Vec::new();
            self.entries = alloc_zeroed_vec(cap);
            self.mask = cap - 1;
            self.count = 0;
        } else if self.count > 0 {
            self.entries.fill(ScopeSlot::default());
            self.count = 0;
        }
    }

    #[inline(always)]
    pub fn get(&self, key: u64, h: u64) -> u64 {
        let mask = self.mask;
        let mut idx = (h as usize) & mask;
        loop {
            let e = unsafe { *self.entries.get_unchecked(idx) };
            if e.val == 0 {
                return 0;
            }
            if e.key == key {
                return e.val;
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Single-probe lookup returning `Ok(val)` on hit or `Err(empty_slot_idx)` on miss.
    #[inline(always)]
    pub fn get_or_slot(&self, key: u64, h: u64) -> Result<u64, usize> {
        let mask = self.mask;
        let mut idx = (h as usize) & mask;
        loop {
            let e = unsafe { *self.entries.get_unchecked(idx) };
            if e.val == 0 {
                return Err(idx);
            }
            if e.key == key {
                return Ok(e.val);
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Insert into the empty slot previously returned by `get_or_slot` (no second probe unless growing!).
    #[inline(always)]
    pub fn put_at(&mut self, slot: usize, key: u64, h: u64, val: u64) {
        debug_assert!(val != 0);
        if (self.count + 1) * 4 >= self.entries.len() * 3 {
            self.put_grow(key, h, val);
            return;
        }
        unsafe {
            *self.entries.get_unchecked_mut(slot) = ScopeSlot { key, val };
        }
        self.count += 1;
    }

    #[cold]
    #[inline(never)]
    fn put_grow(&mut self, key: u64, h: u64, val: u64) {
        self.grow();
        let mask = self.mask;
        let mut idx = (h as usize) & mask;
        while unsafe { self.entries.get_unchecked(idx).val } != 0 {
            idx = (idx + 1) & mask;
        }
        unsafe {
            *self.entries.get_unchecked_mut(idx) = ScopeSlot { key, val };
        }
        self.count += 1;
    }

    #[inline(always)]
    pub fn put(&mut self, key: u64, h: u64, val: u64) {
        debug_assert!(val != 0);
        if (self.count + 1) * 4 >= self.entries.len() * 3 {
            self.grow();
        }
        let mask = self.mask;
        let mut idx = (h as usize) & mask;
        loop {
            let e = unsafe { self.entries.get_unchecked_mut(idx) };
            if e.val == 0 {
                *e = ScopeSlot { key, val };
                self.count += 1;
                return;
            }
            if e.key == key {
                e.val = val;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = if self.entries.len() < (1 << 20) {
            self.entries.len() * 4
        } else {
            self.entries.len() * 2
        };
        let mask = new_cap - 1;
        let mut next: Vec<ScopeSlot> = alloc_zeroed_vec(new_cap);
        for e in &self.entries {
            if e.val == 0 {
                continue;
            }
            let h = mix_key(e.key);
            let mut idx = (h as usize) & mask;
            while unsafe { next.get_unchecked(idx).val } != 0 {
                idx = (idx + 1) & mask;
            }
            unsafe {
                *next.get_unchecked_mut(idx) = *e;
            }
        }
        self.entries = next;
        self.mask = mask;
    }
}

/// Compact 8-byte hash-tagged slot (8 per 64-byte cache line!) for interning spines, closures, and BigNats.
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct SpineSlot {
    pub tag: u32,
    pub val: u32,
}

pub struct SpineTable {
    pub slots: Vec<SpineSlot>,
    pub mask: usize,
    pub count: usize,
    pub base_cap: usize,
}

impl SpineTable {
    pub fn new(cap: usize) -> Self {
        debug_assert!(cap.is_power_of_two());
        Self {
            slots: alloc_zeroed_vec(cap),
            mask: cap - 1,
            count: 0,
            base_cap: cap,
        }
    }

    #[inline]
    pub fn reserve_empty(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        if self.count == 0 && new_cap > self.slots.len() {
            self.slots = alloc_zeroed_vec(new_cap);
            self.mask = new_cap - 1;
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        if self.count == 0 {
            return;
        }
        self.slots.fill(SpineSlot::default());
        self.count = 0;
    }

    #[inline]
    pub fn recycle(&mut self) {
        if self.count == 0 {
            return;
        }
        let want = (self.count * 4).next_power_of_two().max(self.base_cap);
        if want < self.slots.len() {
            self.slots = Vec::new();
            self.slots = alloc_zeroed_vec(want);
            self.mask = want - 1;
            self.count = 0;
        } else {
            self.slots.fill(SpineSlot::default());
            self.count = 0;
        }
    }

    #[inline]
    pub fn recycle_capped(&mut self, max_cap: usize) {
        let cap = max_cap.max(self.base_cap);
        if self.slots.len() > cap {
            self.slots = Vec::new();
            self.slots = alloc_zeroed_vec(cap);
            self.mask = cap - 1;
            self.count = 0;
        } else if self.count > 0 {
            self.slots.fill(SpineSlot::default());
            self.count = 0;
        }
    }

    #[inline(always)]
    pub fn needs_grow(&self) -> bool {
        (self.count + 1) * 3 >= self.slots.len() * 2
    }

    /// Stored-hash table growth (Filliâtre & Conchon, ML Workshop 2006 §2.1):
    /// `SpineSlot.tag` holds the 32-bit mixed hash used for both indexing and tag filtering,
    /// eliminating all `rehash` callbacks and random `store.recs`/`store.args` memory reads on resize!
    #[cold]
    #[inline(never)]
    pub fn grow(&mut self) {
        let new_cap = if self.slots.len() < (1 << 20) {
            self.slots.len() * 4
        } else {
            self.slots.len() * 2
        };
        let mask = new_cap - 1;
        let mut next: Vec<SpineSlot> = alloc_zeroed_vec(new_cap);
        for &s in &self.slots {
            if s.val == 0 {
                continue;
            }
            let mut idx = (s.tag as usize) & mask;
            while unsafe { next.get_unchecked(idx).val } != 0 {
                idx = (idx + 1) & mask;
            }
            unsafe {
                *next.get_unchecked_mut(idx) = s;
            }
        }
        self.slots = next;
        self.mask = mask;
    }
}
