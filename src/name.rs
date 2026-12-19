use crate::bignat::BigNat;

/// Hash mixer (SplitMix64 finalizer / fast multiply-xorshift).
#[inline(always)]
pub fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

#[inline(always)]
pub fn fast_hash_u64(x: u64) -> u64 {
    let h = x.wrapping_mul(0x517cc1b727220a95);
    h ^ (h >> 32)
}

#[inline(always)]
pub fn hash_bytes(seed: u64, bytes: &[u8]) -> u64 {
    let mut h = seed ^ ((bytes.len() as u64).wrapping_mul(0x9e3779b97f4a7c15));
    let mut i = 0;
    while i + 8 <= bytes.len() {
        let w = u64::from_le_bytes(unsafe { *(bytes.as_ptr().add(i) as *const [u8; 8]) });
        h = (h ^ w).wrapping_mul(0x517cc1b727220a95);
        i += 8;
    }
    if i < bytes.len() {
        let mut tail = 0u64;
        let mut shift = 0;
        while i < bytes.len() {
            tail |= (bytes[i] as u64) << shift;
            shift += 8;
            i += 1;
        }
        h = (h ^ tail).wrapping_mul(0x517cc1b727220a95);
    }
    h ^ (h >> 32)
}

/// Sentinel kind packed into `lengths[id]`:
/// - `lengths[id] != u32::MAX && lengths[id] != u32::MAX - 1`: string component, `offset = labels[id]`, `len = lengths[id]`
/// - `lengths[id] == u32::MAX`: inline u64 numeric component, value = `labels[id]`
/// - `lengths[id] == u32::MAX - 1`: BigNat numeric component, index into `big_nums` = `labels[id]`
const KIND_NUM: u32 = u32::MAX;
const KIND_BIGNUM: u32 = u32::MAX - 1;

/// Dense, hash-consed Lean hierarchical Name pool.
/// Name ID 0 is the anonymous name (`Name.anonymous`).
pub struct NamePool {
    pub parents: Vec<u32>,
    pub labels: Vec<u64>,
    pub lengths: Vec<u32>,
    pub bytes: Vec<u8>,
    pub big_nums: Vec<BigNat>,
    /// Packed 8-byte open-addressing hash table (`SpineSlot { tag: h32, val: name_id }`).
    slots: Vec<crate::tables::SpineSlot>,
    count: usize,
}

impl NamePool {
    pub fn new() -> Self {
        let cap = 1 << 14;
        let mut pool = Self {
            parents: Vec::with_capacity(4096),
            labels: Vec::with_capacity(4096),
            lengths: Vec::with_capacity(4096),
            bytes: Vec::with_capacity(65536),
            big_nums: Vec::new(),
            slots: crate::tables::alloc_zeroed_vec(cap),
            count: 0,
        };
        // ID 0 = anonymous
        pool.parents.push(0);
        pool.labels.push(0);
        pool.lengths.push(0);
        pool
    }

    pub fn reserve(&mut self, n_hint: usize) {
        if n_hint > self.parents.capacity() {
            self.parents.reserve(n_hint - self.parents.len());
            self.labels.reserve(n_hint - self.labels.len());
            self.lengths.reserve(n_hint - self.lengths.len());
            self.bytes
                .reserve(n_hint.saturating_mul(10).saturating_sub(self.bytes.len()));
        }
        if self.count == 0 {
            let cap = (n_hint.saturating_mul(2))
                .next_power_of_two()
                .clamp(1 << 14, 1 << 22);
            if cap > self.slots.len() {
                self.slots = crate::tables::alloc_zeroed_vec(cap);
            }
        }
    }

    #[inline(always)]
    pub fn is_str(&self, id: u32) -> bool {
        let l = unsafe { *self.lengths.get_unchecked(id as usize) };
        id != 0 && l < KIND_BIGNUM
    }

    #[inline(always)]
    pub fn str_bytes(&self, id: u32) -> &[u8] {
        let off = unsafe { *self.labels.get_unchecked(id as usize) } as usize;
        let len = unsafe { *self.lengths.get_unchecked(id as usize) } as usize;
        unsafe { self.bytes.get_unchecked(off..off + len) }
    }

    #[inline(always)]
    pub fn parent(&self, id: u32) -> u32 {
        unsafe { *self.parents.get_unchecked(id as usize) }
    }

    pub fn intern_str(&mut self, parent: u32, s: &[u8]) -> u32 {
        let h64 = hash_bytes((parent as u64).wrapping_mul(0x9e3779b97f4a7c15) ^ 1, s);
        let tag = h64 as u32;
        if (self.count + 1) * 2 >= self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            let id = slot.val;
            if id == 0 {
                let new_id = self.parents.len() as u32;
                let off = self.bytes.len() as u64;
                self.bytes.extend_from_slice(s);
                self.parents.push(parent);
                self.labels.push(off);
                self.lengths.push(s.len() as u32);
                unsafe {
                    *self.slots.get_unchecked_mut(idx) =
                        crate::tables::SpineSlot { tag, val: new_id };
                }
                self.count += 1;
                return new_id;
            }
            if slot.tag == tag
                && unsafe { *self.parents.get_unchecked(id as usize) } == parent
                && unsafe { *self.lengths.get_unchecked(id as usize) } == s.len() as u32
            {
                let off = unsafe { *self.labels.get_unchecked(id as usize) } as usize;
                if unsafe { self.bytes.get_unchecked(off..off + s.len()) } == s {
                    return id;
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    pub fn lookup_str(&self, parent: u32, s: &[u8]) -> Option<u32> {
        let h64 = hash_bytes((parent as u64).wrapping_mul(0x9e3779b97f4a7c15) ^ 1, s);
        let tag = h64 as u32;
        let mask = self.slots.len() - 1;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            let id = slot.val;
            if id == 0 {
                return None;
            }
            if slot.tag == tag
                && unsafe { *self.parents.get_unchecked(id as usize) } == parent
                && unsafe { *self.lengths.get_unchecked(id as usize) } == s.len() as u32
            {
                let off = unsafe { *self.labels.get_unchecked(id as usize) } as usize;
                if unsafe { self.bytes.get_unchecked(off..off + s.len()) } == s {
                    return Some(id);
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    pub fn lookup_path(&self, parts: &[&[u8]]) -> Option<u32> {
        let mut id = 0u32;
        for p in parts {
            id = self.lookup_str(id, p)?;
        }
        Some(id)
    }

    pub fn intern_num(&mut self, parent: u32, n: u64) -> u32 {
        let h64 = mix64(((parent as u64) << 32) ^ n ^ 0x243f6a8885a308d3);
        let tag = h64 as u32;
        if (self.count + 1) * 2 >= self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            let id = slot.val;
            if id == 0 {
                let new_id = self.parents.len() as u32;
                self.parents.push(parent);
                self.labels.push(n);
                self.lengths.push(KIND_NUM);
                unsafe {
                    *self.slots.get_unchecked_mut(idx) =
                        crate::tables::SpineSlot { tag, val: new_id };
                }
                self.count += 1;
                return new_id;
            }
            if slot.tag == tag
                && unsafe { *self.parents.get_unchecked(id as usize) } == parent
                && unsafe { *self.lengths.get_unchecked(id as usize) } == KIND_NUM
                && unsafe { *self.labels.get_unchecked(id as usize) } == n
            {
                return id;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub fn intern_bignum(&mut self, parent: u32, n: BigNat) -> u32 {
        if let Some(small) = n.to_u64() {
            return self.intern_num(parent, small);
        }
        let h64 = mix64((parent as u64) ^ n.content_hash() ^ 0x13198a2e03707344);
        let tag = h64 as u32;
        if (self.count + 1) * 2 >= self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            let id = slot.val;
            if id == 0 {
                let bidx = self.big_nums.len() as u64;
                self.big_nums.push(n);
                let new_id = self.parents.len() as u32;
                self.parents.push(parent);
                self.labels.push(bidx);
                self.lengths.push(KIND_BIGNUM);
                unsafe {
                    *self.slots.get_unchecked_mut(idx) =
                        crate::tables::SpineSlot { tag, val: new_id };
                }
                self.count += 1;
                return new_id;
            }
            if slot.tag == tag
                && unsafe { *self.parents.get_unchecked(id as usize) } == parent
                && unsafe { *self.lengths.get_unchecked(id as usize) } == KIND_BIGNUM
            {
                let bidx = unsafe { *self.labels.get_unchecked(id as usize) } as usize;
                if self.big_nums[bidx] == n {
                    return id;
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let mask = new_cap - 1;
        let mut next: Vec<crate::tables::SpineSlot> = crate::tables::alloc_zeroed_vec(new_cap);
        for &slot in &self.slots {
            if slot.val == 0 {
                continue;
            }
            let mut idx = (slot.tag as usize) & mask;
            while unsafe { next.get_unchecked(idx).val } != 0 {
                idx = (idx + 1) & mask;
            }
            unsafe {
                *next.get_unchecked_mut(idx) = slot;
            }
        }
        self.slots = next;
    }

    pub fn format_name(&self, mut id: u32) -> String {
        if id == 0 {
            return "[anonymous]".to_string();
        }
        let mut parts = Vec::new();
        while id != 0 {
            let len = self.lengths[id as usize];
            if len == KIND_NUM {
                parts.push(self.labels[id as usize].to_string());
            } else if len == KIND_BIGNUM {
                parts.push(format!(
                    "{:?}",
                    self.big_nums[self.labels[id as usize] as usize]
                ));
            } else {
                let s = self.str_bytes(id);
                parts.push(String::from_utf8_lossy(s).into_owned());
            }
            id = self.parents[id as usize];
        }
        parts.reverse();
        parts.join(".")
    }

    /// Immediate parent namespace ID (or `id` itself if top-level), used to group
    /// ready declarations by module/type namespace for cache-local parallel checking.
    #[inline]
    pub fn namespace_key(&self, id: u32) -> u32 {
        if id == 0 {
            return 0;
        }
        let p = self.parents[id as usize];
        if p == 0 {
            id
        } else {
            p
        }
    }

    /// Inspect a `NameId` component for canonical cryptographic hashing.
    pub fn component(&self, id: u32) -> NameComponent<'_> {
        if id == 0 {
            return NameComponent::Anonymous;
        }
        let parent = self.parents[id as usize];
        let len = self.lengths[id as usize];
        if len == KIND_NUM {
            NameComponent::Num(parent, self.labels[id as usize])
        } else if len == KIND_BIGNUM {
            NameComponent::BigNum(
                parent,
                &self.big_nums[self.labels[id as usize] as usize].limbs,
            )
        } else {
            NameComponent::Str(parent, self.str_bytes(id))
        }
    }
}

pub enum NameComponent<'a> {
    Anonymous,
    Str(u32, &'a [u8]),
    Num(u32, u64),
    BigNum(u32, &'a [u64]),
}
