//! `hyperlean` Cold Batch CLI (Lean Kernel Arena entrypoint).
//!
//! Invokes only the zero-overhead Cold Batch Core (`hyperlean::core`) with zero
//! daemon or incremental bookkeeping overhead.

use hyperlean::core::{KResult, Kernel, MmapGuard, Verdict, VerdictKind};
use hyperlean::sys::{
    hint_hugepage, madvise, mmap, MADV_SEQUENTIAL, MAP_FAILED, MAP_PRIVATE, PROT_READ,
    THP_THRESHOLD,
};
use std::alloc::{GlobalAlloc, Layout, System};
use std::fs::File;
use std::io::Read;
use std::os::unix::io::AsRawFd;

struct ThpAlloc;

unsafe impl GlobalAlloc for ThpAlloc {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = System.alloc(layout);
        if layout.size() >= THP_THRESHOLD {
            hint_hugepage(ptr, layout.size());
        }
        ptr
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let ptr = System.alloc_zeroed(layout);
        if layout.size() >= THP_THRESHOLD {
            hint_hugepage(ptr, layout.size());
        }
        ptr
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout);
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_ptr = System.realloc(ptr, layout, new_size);
        if new_size >= THP_THRESHOLD {
            hint_hugepage(new_ptr, new_size);
        }
        new_ptr
    }
}

#[global_allocator]
static GLOBAL: ThpAlloc = ThpAlloc;

fn run_checker(path: Option<String>, threads: usize) -> KResult<()> {
    let mut kernel = Kernel::new(threads);
    let res = match path {
        Some(p) => {
            let file =
                File::open(&p).map_err(|e| Verdict::decline(format!("cannot open {p}: {e}")))?;
            let meta = file
                .metadata()
                .map_err(|e| Verdict::decline(format!("cannot stat {p}: {e}")))?;
            let len = meta.len() as usize;
            if len == 0 {
                return Err(Verdict::reject("empty export"));
            }
            if meta.is_file() {
                let ptr = unsafe {
                    mmap(
                        std::ptr::null_mut(),
                        len,
                        PROT_READ,
                        MAP_PRIVATE,
                        file.as_raw_fd(),
                        0,
                    )
                };
                if ptr != MAP_FAILED {
                    unsafe {
                        madvise(ptr, len, MADV_SEQUENTIAL);
                    }
                    let guard = MmapGuard { ptr, len };
                    kernel.check_mmap(guard)
                } else {
                    let mut buf = Vec::with_capacity(len);
                    let mut f = file;
                    f.read_to_end(&mut buf)
                        .map_err(|e| Verdict::decline(format!("read error: {e}")))?;
                    kernel.check_bytes(&buf)
                }
            } else {
                let mut buf = Vec::new();
                let mut f = file;
                f.read_to_end(&mut buf)
                    .map_err(|e| Verdict::decline(format!("read error: {e}")))?;
                kernel.check_bytes(&buf)
            }
        }
        None => {
            let mut buf = Vec::new();
            std::io::stdin()
                .read_to_end(&mut buf)
                .map_err(|e| Verdict::decline(format!("stdin read error: {e}")))?;
            kernel.check_bytes(&buf)
        }
    };
    if std::env::var_os("HYPERLEAN_STATS").is_some() {
        eprintln!("{}", kernel.format_stats());
    }
    std::mem::forget(kernel);
    res
}

fn parse_threads(s: &str) -> usize {
    match s.parse::<usize>() {
        Ok(0) => std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1),
        Ok(n) => n,
        Err(_) => {
            eprintln!("invalid thread count: {s}");
            std::process::exit(3);
        }
    }
}

fn main() {
    let mut threads: usize = 1;
    let mut path: Option<String> = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "-j" || arg == "--jobs" {
            let Some(val) = args.next() else {
                eprintln!("missing argument for {arg}");
                std::process::exit(3);
            };
            threads = parse_threads(&val);
        } else if let Some(rest) = arg.strip_prefix("-j") {
            threads = parse_threads(rest);
        } else if let Some(rest) = arg.strip_prefix("--jobs=") {
            threads = parse_threads(rest);
        } else if arg == "-" {
            path = None;
        } else if arg == "-h" || arg == "--help" {
            eprintln!("usage: hyperlean [-j N|--jobs N] [export.ndjson]");
            std::process::exit(0);
        } else if arg.starts_with('-') {
            eprintln!("unknown option: {arg}");
            std::process::exit(3);
        } else {
            path = Some(arg);
        }
    }

    let builder = std::thread::Builder::new().stack_size(hyperlean::sys::worker_stack_size());
    let handle = builder
        .spawn(move || run_checker(path, threads))
        .expect("failed to spawn checker thread");
    match handle.join() {
        Ok(Ok(())) => std::process::exit(0),
        Ok(Err(v)) => match v.kind() {
            VerdictKind::Reject(msg) => {
                eprintln!("REJECT: {msg}");
                std::process::exit(1);
            }
            VerdictKind::Decline(msg) => {
                eprintln!("DECLINE: {msg}");
                std::process::exit(2);
            }
        },
        Err(_) => {
            eprintln!("DECLINE: internal panic");
            std::process::exit(2);
        }
    }
}
