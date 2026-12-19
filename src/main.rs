//! `hyperlean` Cold Batch CLI (Lean Kernel Arena entrypoint).
//!
//! Invokes only the zero-overhead Cold Batch Core (`hyperlean::core`) by default.
//! Optional flags (`--audit`, `--audit-json`, `--strict-axioms`, `--max-steps`, `--timeout-ms`,
//! `--stack-mb`, `--json`) enable anti-cheat axiom auditing, deterministic resource budgets, and
//! machine-readable JSON verdicts with zero overhead on default Arena runs.

use hyperlean::core::{KResult, Kernel, MmapGuard, Verdict, VerdictKind};
use hyperlean::inc::audit::{audit_ndjson, json_escape, AxiomAuditReport};
use hyperlean::sys::{
    hint_hugepage, madvise, mmap, MADV_SEQUENTIAL, MAP_FAILED, MAP_PRIVATE, PROT_READ,
    THP_THRESHOLD,
};
use std::alloc::{GlobalAlloc, Layout, System};
use std::fs::File;
use std::io::Read;
use std::os::unix::io::AsRawFd;
use std::time::Instant;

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

#[derive(Clone, Debug)]
struct CliOpts {
    threads: usize,
    path: Option<String>,
    audit: bool,
    audit_json: bool,
    strict_axioms: bool,
    json: bool,
    max_steps: Option<i64>,
    timeout_ms: Option<u64>,
}

struct RunOutput {
    verdict: KResult<()>,
    decls: u64,
    audit_report: Option<AxiomAuditReport>,
}

fn read_all_bytes(path: Option<&str>) -> KResult<Vec<u8>> {
    match path {
        Some(p) => {
            let mut file =
                File::open(p).map_err(|e| Verdict::decline(format!("cannot open {p}: {e}")))?;
            let meta = file
                .metadata()
                .map_err(|e| Verdict::decline(format!("cannot stat {p}: {e}")))?;
            if meta.is_file() && meta.len() == 0 {
                return Err(Verdict::reject("empty export"));
            }
            let mut buf = Vec::with_capacity(meta.len() as usize);
            file.read_to_end(&mut buf)
                .map_err(|e| Verdict::decline(format!("read error: {e}")))?;
            if buf.is_empty() {
                return Err(Verdict::reject("empty export"));
            }
            Ok(buf)
        }
        None => {
            let mut buf = Vec::new();
            std::io::stdin()
                .read_to_end(&mut buf)
                .map_err(|e| Verdict::decline(format!("stdin read error: {e}")))?;
            Ok(buf)
        }
    }
}

fn run_checker(opts: CliOpts) -> RunOutput {
    let want_audit = opts.audit || opts.audit_json || opts.strict_axioms;
    let mut kernel = Kernel::new(opts.threads);
    if let Some(steps) = opts.max_steps {
        kernel.set_max_steps(steps);
    }
    if let Some(ms) = opts.timeout_ms {
        kernel.set_timeout_ms(ms);
    }

    // If auditing is requested, read bytes once so we can pass them to `audit_ndjson` after TCB check.
    if want_audit {
        let bytes = match read_all_bytes(opts.path.as_deref()) {
            Ok(b) => b,
            Err(e) => {
                std::mem::forget(kernel);
                return RunOutput {
                    verdict: Err(e),
                    decls: 0,
                    audit_report: None,
                };
            }
        };
        let res = kernel.check_bytes(&bytes);
        let decls = kernel.decl_count;
        if std::env::var_os("HYPERLEAN_STATS").is_some() {
            eprintln!("{}", kernel.format_stats());
        }
        std::mem::forget(kernel);
        if let Err(e) = res {
            return RunOutput {
                verdict: Err(e),
                decls,
                audit_report: None,
            };
        }
        return match audit_ndjson(&bytes, opts.threads) {
            Ok(rep) => {
                let verdict = if opts.strict_axioms && !rep.strict_clean {
                    let mut offending: Vec<&str> = Vec::new();
                    offending.extend(rep.cheat_axioms.iter().map(|s| s.as_str()));
                    offending.extend(rep.custom_axioms.iter().map(|s| s.as_str()));
                    Err(Verdict::reject(format!(
                        "strict axiom audit failed: {}",
                        offending.join(", ")
                    )))
                } else {
                    Ok(())
                };
                RunOutput {
                    verdict,
                    decls,
                    audit_report: Some(rep),
                }
            }
            Err(e) => RunOutput {
                verdict: Err(e),
                decls,
                audit_report: None,
            },
        };
    }

    // Default zero-overhead Cold Batch Core mmap path (unchanged for Lean Kernel Arena!).
    let res = match opts.path {
        Some(p) => {
            let file = match File::open(&p) {
                Ok(f) => f,
                Err(e) => {
                    std::mem::forget(kernel);
                    return RunOutput {
                        verdict: Err(Verdict::decline(format!("cannot open {p}: {e}"))),
                        decls: 0,
                        audit_report: None,
                    };
                }
            };
            let meta = match file.metadata() {
                Ok(m) => m,
                Err(e) => {
                    std::mem::forget(kernel);
                    return RunOutput {
                        verdict: Err(Verdict::decline(format!("cannot stat {p}: {e}"))),
                        decls: 0,
                        audit_report: None,
                    };
                }
            };
            let len = meta.len() as usize;
            if len == 0 {
                std::mem::forget(kernel);
                return RunOutput {
                    verdict: Err(Verdict::reject("empty export")),
                    decls: 0,
                    audit_report: None,
                };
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
                    match f.read_to_end(&mut buf) {
                        Ok(_) => kernel.check_bytes(&buf),
                        Err(e) => Err(Verdict::decline(format!("read error: {e}"))),
                    }
                }
            } else {
                let mut buf = Vec::new();
                let mut f = file;
                match f.read_to_end(&mut buf) {
                    Ok(_) => kernel.check_bytes(&buf),
                    Err(e) => Err(Verdict::decline(format!("read error: {e}"))),
                }
            }
        }
        None => {
            let mut buf = Vec::new();
            match std::io::stdin().read_to_end(&mut buf) {
                Ok(_) => kernel.check_bytes(&buf),
                Err(e) => Err(Verdict::decline(format!("stdin read error: {e}"))),
            }
        }
    };
    let decls = kernel.decl_count;
    if std::env::var_os("HYPERLEAN_STATS").is_some() {
        eprintln!("{}", kernel.format_stats());
    }
    std::mem::forget(kernel);
    RunOutput {
        verdict: res,
        decls,
        audit_report: None,
    }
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

fn parse_u64_flag(flag: &str, s: &str) -> u64 {
    match s.parse::<u64>() {
        Ok(n) => n,
        Err(_) => {
            eprintln!("invalid value for {flag}: {s}");
            std::process::exit(3);
        }
    }
}

fn main() {
    let start = Instant::now();
    let mut opts = CliOpts {
        threads: 1,
        path: None,
        audit: false,
        audit_json: false,
        strict_axioms: false,
        json: false,
        max_steps: None,
        timeout_ms: None,
    };

    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "-j" || arg == "--jobs" {
            let Some(val) = args.next() else {
                eprintln!("missing argument for {arg}");
                std::process::exit(3);
            };
            opts.threads = parse_threads(&val);
        } else if let Some(rest) = arg.strip_prefix("-j") {
            opts.threads = parse_threads(rest);
        } else if let Some(rest) = arg.strip_prefix("--jobs=") {
            opts.threads = parse_threads(rest);
        } else if arg == "--audit" {
            opts.audit = true;
        } else if arg == "--audit-json" {
            opts.audit_json = true;
        } else if arg == "--strict-axioms" {
            opts.strict_axioms = true;
        } else if arg == "--json" {
            opts.json = true;
        } else if arg == "--max-steps" {
            let Some(val) = args.next() else {
                eprintln!("missing argument for --max-steps");
                std::process::exit(3);
            };
            opts.max_steps = Some(parse_u64_flag("--max-steps", &val) as i64);
        } else if let Some(rest) = arg.strip_prefix("--max-steps=") {
            opts.max_steps = Some(parse_u64_flag("--max-steps", rest) as i64);
        } else if arg == "--timeout-ms" {
            let Some(val) = args.next() else {
                eprintln!("missing argument for --timeout-ms");
                std::process::exit(3);
            };
            opts.timeout_ms = Some(parse_u64_flag("--timeout-ms", &val));
        } else if let Some(rest) = arg.strip_prefix("--timeout-ms=") {
            opts.timeout_ms = Some(parse_u64_flag("--timeout-ms", rest));
        } else if arg == "--stack-mb" {
            let Some(val) = args.next() else {
                eprintln!("missing argument for --stack-mb");
                std::process::exit(3);
            };
            let mb = parse_u64_flag("--stack-mb", &val) as usize;
            hyperlean::sys::set_worker_stack_mb(mb);
        } else if let Some(rest) = arg.strip_prefix("--stack-mb=") {
            let mb = parse_u64_flag("--stack-mb", rest) as usize;
            hyperlean::sys::set_worker_stack_mb(mb);
        } else if arg == "-" {
            opts.path = None;
        } else if arg == "-h" || arg == "--help" {
            eprintln!(
                "usage: hyperlean [-j N|--jobs N] [--audit|--audit-json] [--strict-axioms] \
                 [--max-steps N] [--timeout-ms N] [--stack-mb N] [--json] [export.ndjson]"
            );
            std::process::exit(0);
        } else if arg.starts_with('-') {
            eprintln!("unknown option: {arg}");
            std::process::exit(3);
        } else {
            opts.path = Some(arg);
        }
    }

    let json_mode = opts.json;
    let audit_mode = opts.audit;
    let audit_json_mode = opts.audit_json;
    let threads = opts.threads;

    let builder = std::thread::Builder::new().stack_size(hyperlean::sys::worker_stack_size());
    let handle = builder
        .spawn(move || run_checker(opts))
        .expect("failed to spawn checker thread");

    let wall_ms = start.elapsed().as_secs_f64() * 1000.0;
    match handle.join() {
        Ok(out) => {
            let (verdict_str, exit_code, msg_opt) = match &out.verdict {
                Ok(()) => ("accept", 0, None),
                Err(v) => match v.kind() {
                    VerdictKind::Reject(msg) => ("reject", 1, Some(msg.as_str())),
                    VerdictKind::Decline(msg) => ("decline", 2, Some(msg.as_str())),
                },
            };
            if json_mode {
                let msg_json = match msg_opt {
                    Some(m) => json_escape(m),
                    None => "null".to_string(),
                };
                let audit_part = match &out.audit_report {
                    Some(rep) => format!(",\"audit\":{}", rep.to_json()),
                    None => String::new(),
                };
                println!(
                    "{{\"verdict\":{},\"exit_code\":{},\"message\":{},\"decls\":{},\"wall_ms\":{:.3},\"threads\":{}{}}}",
                    json_escape(verdict_str),
                    exit_code,
                    msg_json,
                    out.decls,
                    wall_ms,
                    threads,
                    audit_part
                );
            } else {
                if let Some(rep) = &out.audit_report {
                    if audit_json_mode {
                        println!("{}", rep.to_json());
                    } else if audit_mode {
                        print!("{}", rep.format_human());
                    }
                }
                if let Some(msg) = msg_opt {
                    if exit_code == 1 {
                        eprintln!("REJECT: {msg}");
                    } else {
                        eprintln!("DECLINE: {msg}");
                    }
                }
            }
            std::process::exit(exit_code);
        }
        Err(_) => {
            if json_mode {
                println!(
                    "{{\"verdict\":\"decline\",\"exit_code\":2,\"message\":\"internal panic\",\"decls\":0,\"wall_ms\":{wall_ms:.3},\"threads\":{threads}}}"
                );
            } else {
                eprintln!("DECLINE: internal panic");
            }
            std::process::exit(2);
        }
    }
}
