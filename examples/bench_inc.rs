//! Micro-benchmark for Hyperlean's Persistent Incremental Layer (`ReloadDiff` & `CheckAppend`)
//! against Cold Batch Core (`check_cold`) on a real `lean4export 3.1.0` NDJSON file.
//!
//! Usage:
//!   cargo run --release --example bench_inc -- /path/to/export.ndjson [threads]

use hyperlean::core::Kernel;
use hyperlean::inc::IncrementalSession;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: bench_inc <file.ndjson> [threads]");
        std::process::exit(2);
    }
    let path = args[1].clone();
    let threads: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);

    let data = std::fs::read(&path).expect("failed to read ndjson file");
    let text = String::from_utf8(data.clone()).expect("ndjson must be utf-8");

    // Run on a 256 MiB stack thread just like the CLI.
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            // 1) Pure Cold Batch Core baseline
            let t0 = Instant::now();
            let mut cold = Kernel::new(threads);
            cold.check_bytes(&data).expect("cold batch must accept");
            let cold_ms = t0.elapsed().as_secs_f64() * 1e3;

            // 2) Initial ReloadDiff load
            let mut session = IncrementalSession::new(threads);
            let t1 = Instant::now();
            let (v0, s0) = session.reload_diff_verdict(&data);
            let init_ms = t1.elapsed().as_secs_f64() * 1e3;
            v0.expect("initial reload must accept");

            // 3) No-op ReloadDiff (full re-parse + content-addressed 100% skip)
            let t2 = Instant::now();
            let (v_noop, s_noop) = session.reload_diff_verdict(&data);
            let noop_ms = t2.elapsed().as_secs_f64() * 1e3;
            v_noop.expect("no-op reload must accept");
            assert_eq!(s_noop.checked_decls, 0);

            // 4) Progressive CheckAppend of a fresh theorem `∀ (P : Prop), P -> P` on the live session
            let max_id: u32 = 900_000_000;
            let append_delta = format!(
                "{{\"in\":{n},\"str\":{{\"pre\":0,\"str\":\"_IncBenchThm\"}}}}\n\
                 {{\"ie\":{s0},\"sort\":0}}\n\
                 {{\"bvar\":0,\"ie\":{b0}}}\n\
                 {{\"bvar\":1,\"ie\":{b1}}}\n\
                 {{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{b1},\"name\":{n},\"type\":{b0}}},\"ie\":{p1}}}\n\
                 {{\"ie\":{l1},\"lam\":{{\"binderInfo\":\"default\",\"body\":{b0},\"name\":{n},\"type\":{b0}}}}}\n\
                 {{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{p1},\"name\":{n},\"type\":{s0}}},\"ie\":{ty}}}\n\
                 {{\"ie\":{val},\"lam\":{{\"binderInfo\":\"default\",\"body\":{l1},\"name\":{n},\"type\":{s0}}}}}\n\
                 {{\"thm\":{{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":{ty},\"value\":{val}}}}}\n",
                n = max_id,
                s0 = max_id + 1,
                b0 = max_id + 2,
                b1 = max_id + 3,
                p1 = max_id + 4,
                l1 = max_id + 5,
                ty = max_id + 6,
                val = max_id + 7,
            );
            let t3 = Instant::now();
            let (v_app, s_app) = session.check_append_verdict(append_delta.as_bytes());
            let app_ms = t3.elapsed().as_secs_f64() * 1e3;
            v_app.expect("append must accept");
            assert!(s_app.cache_kept_hot);

            // 5) ReloadDiff with proof-only edit on the appended theorem (wrap proof in mdata)
            let mut full_with_thm = text.clone();
            if !full_with_thm.ends_with('\n') {
                full_with_thm.push('\n');
            }
            full_with_thm.push_str(&append_delta);
            let _ = session.reload_diff_verdict(full_with_thm.as_bytes());

            let edited_delta = format!(
                "{{\"in\":{n},\"str\":{{\"pre\":0,\"str\":\"_IncBenchThm\"}}}}\n\
                 {{\"ie\":{s0},\"sort\":0}}\n\
                 {{\"bvar\":0,\"ie\":{b0}}}\n\
                 {{\"bvar\":1,\"ie\":{b1}}}\n\
                 {{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{b1},\"name\":{n},\"type\":{b0}}},\"ie\":{p1}}}\n\
                 {{\"ie\":{l1},\"lam\":{{\"binderInfo\":\"default\",\"body\":{b0},\"name\":{n},\"type\":{b0}}}}}\n\
                 {{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{p1},\"name\":{n},\"type\":{s0}}},\"ie\":{ty}}}\n\
                 {{\"ie\":{val},\"lam\":{{\"binderInfo\":\"default\",\"body\":{l1},\"name\":{n},\"type\":{s0}}}}}\n\
                 {{\"ie\":{val2},\"mdata\":{{\"data\":{{}},\"expr\":{val}}}}}\n\
                 {{\"thm\":{{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":{ty},\"value\":{val2}}}}}\n",
                n = max_id,
                s0 = max_id + 1,
                b0 = max_id + 2,
                b1 = max_id + 3,
                p1 = max_id + 4,
                l1 = max_id + 5,
                ty = max_id + 6,
                val = max_id + 7,
                val2 = max_id + 8,
            );
            let mut full_edited = text;
            if !full_edited.ends_with('\n') {
                full_edited.push('\n');
            }
            full_edited.push_str(&edited_delta);

            let t4 = Instant::now();
            let (v_edit, s_edit) = session.reload_diff_verdict(full_edited.as_bytes());
            let edit_ms = t4.elapsed().as_secs_f64() * 1e3;
            v_edit.expect("edit must accept");
            assert_eq!(s_edit.checked_decls, 1);
            assert!(s_edit.cache_kept_hot);

            println!("file={} threads={} decls={}", path, threads, s0.total_decls);
            println!("  cold_batch (TCB core):      {:8.2} ms", cold_ms);
            println!("  reload_diff (initial):      {:8.2} ms", init_ms);
            println!(
                "  reload_diff (no-op skip):   {:8.2} ms  (checked={}, skipped={}, hot={})",
                noop_ms, s_noop.checked_decls, s_noop.skipped_decls, s_noop.cache_kept_hot
            );
            println!(
                "  reload_diff (1-thm edit):   {:8.2} ms  (checked={}, skipped={}, hot={}, speedup={:.1}x vs cold)",
                edit_ms,
                s_edit.checked_decls,
                s_edit.skipped_decls,
                s_edit.cache_kept_hot,
                cold_ms / edit_ms
            );
            println!(
                "  check_append (+1 thm):      {:8.3} ms  (checked={}, hot={}, speedup={:.0}x vs cold)",
                app_ms,
                s_app.checked_decls,
                s_app.cache_kept_hot,
                cold_ms / app_ms
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
