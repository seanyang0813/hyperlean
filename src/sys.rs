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
pub const THP_MAX_SIZE_PARALLEL: usize = 32 << 20;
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

static STACK_OVERRIDE_BYTES: AtomicUsize = AtomicUsize::new(0);

/// Override worker/checker thread stack size in MiB (clamped to >= 2 MiB) from CLI `--stack-mb`.
pub fn set_worker_stack_mb(mb: usize) {
    STACK_OVERRIDE_BYTES.store(mb.max(2).saturating_mul(1024 * 1024), Ordering::Relaxed);
}

/// Configured worker/checker thread stack size in bytes (default 256 MiB).
/// Override with `--stack-mb <N>` or `HYPERLEAN_STACK_MB=<N>` (clamped to >= 2 MiB).
pub fn worker_stack_size() -> usize {
    let ov = STACK_OVERRIDE_BYTES.load(Ordering::Relaxed);
    if ov != 0 {
        return ov;
    }
    static STACK_BYTES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *STACK_BYTES.get_or_init(|| {
        let mb = std::env::var("HYPERLEAN_STACK_MB")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(256)
            .max(2);
        mb.saturating_mul(1024 * 1024)
    })
}

/// Query the current thread's OS stack bottom + safety headroom margin so recursive slow paths
/// can return `Verdict::decline("stack limit exceeded")` before hitting the guard page.
/// Returns `0` if unavailable on the target platform.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
pub fn current_thread_stack_limit() -> usize {
    extern "C" {
        fn pthread_self() -> usize;
        fn pthread_getattr_np(thread: usize, attr: *mut [u64; 16]) -> i32;
        fn pthread_attr_getstack(
            attr: *const [u64; 16],
            stackaddr: *mut *mut u8,
            stacksize: *mut usize,
        ) -> i32;
        fn pthread_attr_destroy(attr: *mut [u64; 16]) -> i32;
    }
    unsafe {
        let mut attr = [0u64; 16];
        if pthread_getattr_np(pthread_self(), &mut attr) != 0 {
            return 0;
        }
        let mut addr: *mut u8 = std::ptr::null_mut();
        let mut size: usize = 0;
        let rc = pthread_attr_getstack(&attr, &mut addr, &mut size);
        pthread_attr_destroy(&mut attr);
        if rc != 0 || addr.is_null() || size < 512 * 1024 {
            return 0;
        }
        // Leave 12.5% headroom clamped to [256 KiB, 2 MiB] above stack bottom guard page.
        let margin = (size / 8).clamp(256 * 1024, 2 * 1024 * 1024);
        (addr as usize).saturating_add(margin)
    }
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
pub fn current_thread_stack_limit() -> usize {
    0
}
