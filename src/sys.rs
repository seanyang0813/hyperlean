//! Zero-dependency POSIX `mmap`/`madvise` helpers and multi-thread THP toggle.

use std::sync::atomic::{AtomicBool, Ordering};

pub const PROT_READ: i32 = 1;
pub const MAP_PRIVATE: i32 = 2;
pub const MADV_SEQUENTIAL: i32 = 2;
pub const MADV_DONTNEED: i32 = 4;
pub const MADV_HUGEPAGE: i32 = 14;
pub const MAP_FAILED: *mut u8 = !0usize as *mut u8;
pub const THP_THRESHOLD: usize = 4 << 20;
pub const HUGE_PAGE_SIZE: usize = 2 << 20;

/// Enabled only for multi-threaded mode (`-j N`, N > 1), where per-worker tables are compact
/// L3-sized arenas (`4–32 MiB`) that benefit from 2 MiB huge pages without triggering
/// Linux `defrag=madvise` synchronous compaction stalls on multi-GB `-j 1` tables.
static THP_ENABLED: AtomicBool = AtomicBool::new(false);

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
pub fn enable_thp() {
    THP_ENABLED.store(true, Ordering::Relaxed);
}

#[inline(always)]
pub fn thp_enabled() -> bool {
    THP_ENABLED.load(Ordering::Relaxed)
}

#[inline]
/// Advise Linux Transparent Huge Pages (`MADV_HUGEPAGE`) on whole interior 2 MiB huge pages
/// inside large (`>= 4 MiB`) anonymous allocations when `THP_ENABLED` is active.
///
/// # Safety
/// `ptr` must point to a valid anonymous heap allocation of at least `size` bytes (or be null).
pub unsafe fn hint_hugepage(ptr: *mut u8, size: usize) {
    if thp_enabled() && !ptr.is_null() && size >= THP_THRESHOLD {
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
