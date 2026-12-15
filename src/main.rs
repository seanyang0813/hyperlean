//! `hyperlean`: an independent, single-threaded, zero-dependency Lean 4 kernel checker in Rust.
//!
//! Architectural inspirations from `Lean.jl`, `nano-lean`, `alien`, `Gruszka`/`Pestka`, `slean`,
//! the official Lean 4 kernel, and Daniel Lemire's SWAR integer parsing are documented in
//! `README.md` and `ACKNOWLEDGMENTS.md`.

mod alpha;
mod ast;
mod bignat;
mod conv;
mod decl;
mod derive;
mod env;
mod error;
mod eval;
mod inductive;
mod infer;
mod json;
mod level;
mod name;
mod primitives;
mod quotient;
mod reader;
mod reduce;
mod tables;
mod value;

use env::Kernel;
use error::{KResult, Verdict};
use std::fs::File;
use std::io::Read;
use std::os::unix::io::AsRawFd;

// Zero-dependency POSIX mmap FFI for zero-copy file reading.
const PROT_READ: i32 = 1;
const MAP_PRIVATE: i32 = 2;
const MADV_SEQUENTIAL: i32 = 2;
const MAP_FAILED: *mut u8 = !0usize as *mut u8;

extern "C" {
    fn mmap(
        addr: *mut u8,
        length: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut u8;
    fn munmap(addr: *mut u8, length: usize) -> i32;
    fn madvise(addr: *mut u8, length: usize, advice: i32) -> i32;
}

struct MmapGuard {
    ptr: *mut u8,
    len: usize,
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

fn run_checker(path: Option<String>, threads: usize) -> KResult<()> {
    let mut kernel = Kernel::new(threads);
    let res = match path {
        Some(p) => {
            let file = File::open(&p)
                .map_err(|e| Verdict::decline(format!("cannot open {p}: {e}")))?;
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
                    let _guard = MmapGuard { ptr, len };
                    let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
                    kernel.check_bytes(slice)
                } else {
                    let mut buf = Vec::with_capacity(len);
                    let mut f = file;
                    f.read_to_end(&mut buf)
                        .map_err(|e| Verdict::decline(format!("read error: {e}")))?;
                    kernel.check_bytes(&buf)
                }
            } else {
                let mut buf = Vec::with_capacity(len);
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
        eprintln!(
            "stats: decls={} threads={} nodes={} vals={} envs={} args={} bignats={} spines={}/{} evals={}/{} checked={}/{} verdicts={}/{} closures={}/{} alpha_n={} alpha_r={} derived={} fires={} vstack_cap={}",
            kernel.decl_count,
            kernel.threads,
            kernel.nodes.len(),
            kernel.store.recs.len(),
            kernel.store.envs.len(),
            kernel.store.args.len(),
            kernel.store.bignats.len(),
            kernel.tables.spines.count,
            kernel.tables.spines.slots.len(),
            kernel.tables.evals.count,
            kernel.tables.evals.entries.len(),
            kernel.tables.checked.count,
            kernel.tables.checked.entries.len(),
            kernel.tables.verdicts.count,
            kernel.tables.verdicts.entries.len(),
            kernel.tables.closures.count,
            kernel.tables.closures.slots.len(),
            kernel.alpha.nodes_len(),
            kernel.alpha.results_len(),
            kernel.derive.num_derived,
            kernel.derive.fires,
            kernel.val_stack.capacity(),
        );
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
    let mut args = std::env::args().skip(1);
    let mut threads: usize = 1;
    let mut path: Option<String> = None;
    while let Some(arg) = args.next() {
        if arg == "-j" || arg == "--threads" {
            let Some(val) = args.next() else {
                eprintln!("usage: hyperlean [-j N] [export.ndjson]");
                std::process::exit(3);
            };
            threads = parse_threads(&val);
        } else if let Some(rest) = arg.strip_prefix("-j") {
            threads = parse_threads(rest);
        } else if let Some(rest) = arg.strip_prefix("--threads=") {
            threads = parse_threads(rest);
        } else if arg == "-h" || arg == "--help" {
            eprintln!("usage: hyperlean [-j N] [export.ndjson]");
            std::process::exit(0);
        } else if path.is_none() {
            path = Some(arg);
        } else {
            eprintln!("usage: hyperlean [-j N] [export.ndjson]");
            std::process::exit(3);
        }
    }

    // Run on a 256 MiB stack thread so deeply nested Lean terms never overflow the stack.
    let builder = std::thread::Builder::new()
        .name("hyperlean-main".into())
        .stack_size(256 * 1024 * 1024);
    let handle = builder
        .spawn(move || run_checker(path, threads))
        .expect("failed to spawn checker thread");

    match handle.join() {
        Ok(Ok(())) => std::process::exit(0),
        Ok(Err(v)) => {
            eprintln!("{v}");
            std::process::exit(v.code());
        }
        Err(_) => {
            eprintln!("internal panic");
            std::process::exit(3);
        }
    }
}
