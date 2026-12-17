//! Zero-dependency POSIX `mmap`/`madvise` helpers and multi-thread THP toggle.

use std::sync::atomic::{AtomicUsize, Ordering};

pub const PROT_READ: i32 = 1;
pub const MAP_PRIVATE: i32 = 2;
pub const MADV_SEQUENTIAL: i32 = 2;
pub const MADV_DONTNEED: i32 = 4;
pub const MADV_HUGEPAGE: i32 = 14;
pub const MAP_FAILED: *mut u8 = !0usize as *mut u8;
pub const THP_THRESHOLD: usize = 4 << 20;
pub const THP_MAX_SIZE_SINGLE: usize = 32 << 20;
pub const THP_MAX_SIZE_PARALLEL: usize = 128 << 20;
pub const HUGE_PAGE_SIZE: usize = 2 << 20;

/// Active upper size bound for Phase-2 `MADV_HUGEPAGE` hints (`0` when disabled):
/// `32 MiB` for `-j 1` (avoids synchronous compaction stalls on single-core tables),
/// `128 MiB` for `-j N` (`N > 1`, covers `Store` and worker hash tables).
static THP_MAX_ACTIVE: AtomicUsize = AtomicUsize::new(0);

extern "C" {
    pub fn mmap(
        addr: *mut u8,
        length: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut u8;
    pub fn munmap(addr: *mut u8, length: usize) -> i32;
    pub fn madvise(addr: *mut u8, length: usize, advice: i32) -> i32;
}

#[inline(always)]
pub fn enable_thp(max_size: usize) {
    THP_MAX_ACTIVE.store(max_size, Ordering::Relaxed);
}

#[inline(always)]
pub fn disable_thp() {
    THP_MAX_ACTIVE.store(0, Ordering::Relaxed);
}

#[inline(always)]
pub fn thp_enabled() -> bool {
    THP_MAX_ACTIVE.load(Ordering::Relaxed) != 0
}

#[inline]
/// Advise Linux Transparent Huge Pages (`MADV_HUGEPAGE`) on whole interior 2 MiB huge pages
/// inside compact (`4 MiB..=max_size`) Phase-2 worker allocations when active.
///
/// # Safety
/// `ptr` must point to a valid anonymous heap allocation of at least `size` bytes (or be null).
pub unsafe fn hint_hugepage(ptr: *mut u8, size: usize) {
    let max = THP_MAX_ACTIVE.load(Ordering::Relaxed);
    if max != 0 && !ptr.is_null() && (THP_THRESHOLD..=max).contains(&size) {
        let start = (ptr as usize).next_multiple_of(HUGE_PAGE_SIZE);
        let end = ((ptr as usize) + size) & !(HUGE_PAGE_SIZE - 1);
        if end > start {
            madvise(start as *mut u8, end - start, MADV_HUGEPAGE);
        }
    }
}

pub struct MmapGuard {
    pub ptr: *mut u8,
    pub len: usize,
}

impl Drop for MmapGuard {
    fn drop(&mut self) {
        if self.len > 0 && self.ptr != MAP_FAILED {
            unsafe {
                munmap(self.ptr, self.len);
            }
        }
    }
}
