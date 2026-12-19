//! `hyperlean-rpc`: Zero-dependency stateful JSON-RPC daemon over stdin/stdout (Rank 6).
//!
//! Reads one JSON request per line from stdin and writes one JSON response per line to stdout.
//! Supported methods: `load_base`, `fork`, `switch`, `drop`, `check_append`, `reload_diff`,
//! `check_branches`, `audit_axioms`, `search_symbols`, `decl_info`, `status`, `shutdown`.

use hyperlean::inc::rpc::RpcServer;
use std::io::{BufRead, Write};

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
        } else if arg == "-h" || arg == "--help" {
            eprintln!("usage: hyperlean-rpc [-j N|--jobs N]");
            std::process::exit(0);
        } else {
            eprintln!("unknown option: {arg}");
            std::process::exit(3);
        }
    }

    let builder = std::thread::Builder::new().stack_size(hyperlean::sys::worker_stack_size());
    let handle = builder
        .spawn(move || {
            let mut server = RpcServer::new(threads);
            let stdin = std::io::stdin();
            let stdout = std::io::stdout();
            let mut out = std::io::BufWriter::new(stdout.lock());
            for line in stdin.lock().lines() {
                let Ok(line) = line else {
                    break;
                };
                let (resp, shutdown) = server.handle_line(&line);
                if !resp.is_empty() {
                    let _ = writeln!(out, "{resp}");
                    let _ = out.flush();
                }
                if shutdown {
                    break;
                }
            }
        })
        .expect("failed to spawn RPC server thread");
    let _ = handle.join();
}
