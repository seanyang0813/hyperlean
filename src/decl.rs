use crate::ast::{Declaration, TermTag, HINT_ABBREV, HINT_OPAQUE};
use crate::env::{Kernel, PendingDecl, ALPHA_ADAPTIVE_STEPS, HC_DEF};
use crate::error::{FResult, KResult, Verdict, VerdictKind};
use crate::json::JsonVal;
use crate::level::LEVEL_ZERO;
use crate::value::ENV_EMPTY;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Def,
    Thm,
    Axiom,
    Opaque,
}

impl Kernel {
    #[inline]
    pub fn enter_params(&mut self, params: &[u32]) {
        self.cur_params.clear();
        self.cur_params.extend_from_slice(params);
        self.cur_params_id = self.levels.intern_list(params);
    }

    pub fn start_declaration(&mut self) {
        let count = self.tables.retained();
        if count > self.retention_limit {
            self.reset_durable_values();
        } else if !self.widened && count > 131_072 {
            self.tables.widen_windows();
            self.widened = true;
        }
        self.advance_decl_epoch();
        self.fuel = self.max_decl_fuel.min(ALPHA_ADAPTIVE_STEPS);
        self.alpha_on = false;
        self.alpha.reset_probe_stats();
        self.ite_active = 0;
        self.probe_fuel = -1;
        self.probe_exhausted = false;
        self.projection_retry = false;
        self.stack_fallback = false;
        self.depth = 0;
        self.last_err = None;
        self.binder_keys.clear();
        self.val_stack.clear();
        self.expr_stack.clear();
        self.succ_stack.clear();
        self.nat_stack.clear();
        self.nat_aliases.clear();
        self.proj_stack.clear();
        self.proj_aliases.clear();
    }

    /// Fast path for compact safe `def`/`thm`/`axiom`/`opaque` records parsed by SWAR reader!
    pub fn check_constant_fast(
        &mut self,
        kind: DeclKind,
        raw_name: u32,
        raw_type: u32,
        raw_value: Option<u32>,
        hint: u32,
    ) -> KResult<()> {
        let name_id = self.lookup_exp_name(raw_name)?;
        if name_id == 0 || self.is_taken(name_id) {
            return Err(Verdict::reject("duplicate or anonymous declaration"));
        }
        // `self.param_buf` holds raw export name IDs; resolve and validate uniqueness
        let nparams = self.param_buf.len();
        let mut resolved = [0u32; 16];
        let mut resolved_vec: Vec<u32>;
        let ps: &[u32] = if nparams <= 16 {
            for i in 0..nparams {
                let p = self.lookup_exp_name(self.param_buf[i])?;
                if p == 0 {
                    return Err(Verdict::reject("anonymous universe parameter"));
                }
                if resolved[..i].contains(&p) {
                    return Err(Verdict::reject("duplicate universe parameter"));
                }
                resolved[i] = p;
            }
            &resolved[..nparams]
        } else {
            resolved_vec = Vec::with_capacity(nparams);
            for i in 0..nparams {
                let p = self.lookup_exp_name(self.param_buf[i])?;
                if p == 0 || resolved_vec.contains(&p) {
                    return Err(Verdict::reject("invalid universe parameters"));
                }
                resolved_vec.push(p);
            }
            &resolved_vec
        };
        let ty = self.lookup_exp_term(raw_type)?;
        let body = match raw_value {
            Some(rv) => self.lookup_exp_term(rv)?,
            None => 0,
        };
        let seq = self.alloc_seq();

        // Multi-threaded Phase 1: register declaration with its topological `seq` and defer
        // type-checking to the parallel Phase-2 worker pool!
        if self.defer_decls || self.threads > 1 {
            self.note_deferred_decl_boundary();
            let params_id = self.levels.intern_list(ps);
            let params_start = self.pending_params.len() as u32;
            self.pending_params.extend_from_slice(ps);
            let decl = Declaration {
                params_id,
                ty,
                body: if kind == DeclKind::Def { body } else { 0 },
                height: if kind == DeclKind::Def {
                    hint
                } else {
                    HINT_OPAQUE
                },
                seq,
            };
            self.shared_mut().decls.insert(name_id, decl);
            self.classify_and_set_sort_class(name_id, ty);
            if kind == DeclKind::Def {
                self.set_head_class(name_id, HC_DEF);
                // Only swap into scratch tables for the ~17 candidate Nat.<op> / ite defs
                // instead of swapping 21 hash tables on every Def in Phase 1!
                if self.is_certifiable_def_name(name_id) {
                    self.with_scratch(|k| k.try_certify_def(name_id, seq))?;
                }
            }
            self.pending_decls.push(PendingDecl {
                seq,
                kind,
                name_id,
                params_start,
                params_len: ps.len() as u32,
                params_id,
                ty,
                body,
            });
            self.decl_count += 1;
            return Ok(());
        }

        // Single-threaded fast streaming path (zero parallel overhead!)
        self.check_deadline()?;
        self.start_declaration();
        self.enter_params(ps);
        let lev_r = self.sort_of(ty, ENV_EMPTY, 0, true);
        let lev = self
            .finish_fast(lev_r)
            .map_err(|e| e.with_prefix(&self.names.format_name(name_id)))?;
        if kind == DeclKind::Thm && !self.levels.ueq(lev, LEVEL_ZERO) {
            return Err(Verdict::reject("theorem type is not a proposition"));
        }
        if raw_value.is_some() {
            self.check_value_against_type(body, ty)
                .map_err(|e| e.with_prefix(&self.names.format_name(name_id)))?;
        }
        let decl = Declaration {
            params_id: self.cur_params_id,
            ty,
            body: if kind == DeclKind::Def { body } else { 0 },
            height: if kind == DeclKind::Def {
                hint
            } else {
                HINT_OPAQUE
            },
            seq,
        };
        self.shared_mut().decls.insert(name_id, decl);
        self.classify_and_set_sort_class(name_id, ty);
        if kind == DeclKind::Def {
            self.set_head_class(name_id, HC_DEF);
            self.try_certify_def(name_id, seq)?;
        }
        self.decl_count += 1;
        Ok(())
    }

    /// Check one deferred declaration inside a Phase-2 worker, enforcing strict `d.seq < pd.seq` visibility.
    pub fn check_pending_decl(&mut self, pd: PendingDecl, params: &[u32]) -> KResult<()> {
        self.check_deadline()?;
        self.cur_seq = pd.seq;
        self.start_declaration();
        self.cur_params.clear();
        self.cur_params.extend_from_slice(params);
        self.cur_params_id = pd.params_id;

        let lev_r = self.sort_of(pd.ty, ENV_EMPTY, 0, true);
        let lev = self
            .finish_fast(lev_r)
            .map_err(|e| e.with_prefix(&self.names.format_name(pd.name_id)))?;
        if pd.kind == DeclKind::Thm && !self.levels.ueq(lev, LEVEL_ZERO) {
            return Err(Verdict::reject("theorem type is not a proposition"));
        }
        if pd.kind != DeclKind::Axiom {
            self.check_value_against_type(pd.body, pd.ty)
                .map_err(|e| e.with_prefix(&self.names.format_name(pd.name_id)))?;
        }
        Ok(())
    }

    /// Phase 2: verify all deferred declarations in parallel using guided contiguous chunks.
    /// Every worker processes chunks in strictly increasing `seq` order, preserving cache soundness
    /// and cross-declaration memo reuse while dynamically load-balancing tail stragglers.
    pub fn finish_parallel_checks(&mut self) -> KResult<()> {
        let stats = crate::env::stats_enabled();
        let p2_total_start = if stats {
            Some(std::time::Instant::now())
        } else {
            None
        };
        let allow_reverse_tail = !self.has_forward_const;
        self.free_phase1_maps();
        if self.tables.retained() > 0 || self.store.recs.len() > 2 {
            self.reset_durable_values();
        }
        let total = self.pending_decls.len();
        if total == 0 {
            return Ok(());
        }
        let nthreads = self.threads.min(total);
        if nthreads <= 1 {
            let pending = std::mem::take(&mut self.pending_decls);
            let pparams = std::mem::take(&mut self.pending_params);
            crate::sys::enable_thp(crate::sys::THP_MAX_SIZE_SINGLE);
            self.reserve_worker_tables(self.file_size, false, 1);
            let prep_s = p2_total_start
                .map(|t| t.elapsed().as_secs_f64())
                .unwrap_or(0.0);
            let check_start = if stats {
                Some(std::time::Instant::now())
            } else {
                None
            };
            let mut first_decline: Option<Verdict> = None;
            let mut res: KResult<()> = Ok(());
            for pd in pending {
                if pd.seq >= self.deferred_decline_seq {
                    break;
                }
                let ps =
                    &pparams[pd.params_start as usize..(pd.params_start + pd.params_len) as usize];
                match self.check_pending_decl(pd, ps) {
                    Ok(()) => {}
                    Err(e) if e.is_reject() => {
                        res = Err(e);
                        break;
                    }
                    Err(e) => {
                        if first_decline.is_none() {
                            first_decline = Some(e);
                        }
                    }
                }
            }
            if let (Some(t0), Some(tc)) = (p2_total_start, check_start) {
                eprintln!(
                    "phase2: total={:.3}s (prep={prep_s:.3}s check={:.3}s decls={total} threads=1)",
                    t0.elapsed().as_secs_f64(),
                    tc.elapsed().as_secs_f64()
                );
            }
            self.cur_seq = u32::MAX;
            crate::sys::disable_thp();
            return match res {
                Err(e) => Err(e),
                Ok(()) => match first_decline {
                    Some(e) => Err(e),
                    None => Ok(()),
                },
            };
        }

        // Enable 2 MiB THP hints strictly for bounded Phase-2 worker arenas (never Phase-1 AST vecs!).
        crate::sys::enable_thp(crate::sys::THP_MAX_SIZE_PARALLEL);

        type WorkerVerdicts = (Option<(u32, Verdict)>, Option<(u32, Verdict)>);
        let p2_start = if stats {
            Some(std::time::Instant::now())
        } else {
            None
        };

        let pending = std::mem::take(&mut self.pending_decls);
        let pparams = std::mem::take(&mut self.pending_params);
        let per_worker_hint = (self.file_size / nthreads).max(64 << 10);

        // Proof-carrying Two-Stage Reverse-Tail LPT + Factoring schedule (Graham 1969;
        // Hummel, Schonberg & Flynn, CACM 1992): Phase 1 guarantees `has_forward_const == false`
        // only when every `Const`/`Proj`/`NatLit`/`StrLit` precedes every deferred declaration,
        // making arbitrary-order Phase-2 execution and cross-decl memoization sound without cache
        // flushes. Draining the final user-module tail in reverse (`total-1 .. bulk_end`) starts
        // heavy top-level target theorems first across all cores so no single-core straggler
        // dominates wall time; adversarial forward-ref exports fall back to strict forward order.
        let fine_tail = if allow_reverse_tail {
            (nthreads * 192).min(total / 2).min(2048)
        } else {
            0
        };
        let bulk_end = total - fine_tail;
        let tail_taken = AtomicUsize::new(0);
        let head_cursor = AtomicUsize::new(0);
        let earliest_reject_seq = AtomicUsize::new(self.deferred_decline_seq as usize);
        let seq_tail = if allow_reverse_tail {
            0
        } else {
            (nthreads * 192).min(2048)
        };

        let run_worker_loop = |worker: &mut Kernel| -> WorkerVerdicts {
            let mut best_reject: Option<(u32, Verdict)> = None;
            let mut best_decline: Option<(u32, Verdict)> = None;

            // Stage B first: strictly forward Factoring over `0..bulk_end` warms library caches.
            loop {
                let cur = head_cursor.load(Ordering::Relaxed);
                if cur >= bulk_end {
                    break;
                }
                if (pending[cur].seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed) {
                    break;
                }
                let rem = bulk_end - cur;
                let chunk = if rem <= seq_tail {
                    1
                } else {
                    (rem / (nthreads * 16)).clamp(1, 512)
                };
                let start = head_cursor.fetch_add(chunk, Ordering::Relaxed);
                if start >= bulk_end {
                    break;
                }
                let end = (start + chunk).min(bulk_end);
                for &pd in &pending[start..end] {
                    if (pd.seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed) {
                        break;
                    }
                    let ps = &pparams
                        [pd.params_start as usize..(pd.params_start + pd.params_len) as usize];
                    match worker.check_pending_decl(pd, ps) {
                        Ok(()) => {}
                        Err(e) if e.is_reject() => {
                            earliest_reject_seq.fetch_min(pd.seq as usize, Ordering::Relaxed);
                            if best_reject.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_reject = Some((pd.seq, e));
                            }
                            break;
                        }
                        Err(e) => {
                            if best_decline.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_decline = Some((pd.seq, e));
                            }
                        }
                    }
                }
            }

            if bulk_end < total
                && (pending[bulk_end].seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed)
            {
                return (best_reject, best_decline);
            }

            // Stage A: Reverse-Tail LPT over `bulk_end..total` (`chunk = 1`, hot caches, zero flushes).
            if fine_tail > 0 {
                loop {
                    let taken = tail_taken.fetch_add(1, Ordering::Relaxed);
                    if taken >= fine_tail {
                        break;
                    }
                    let idx = total - 1 - taken;
                    let pd = pending[idx];
                    if (pd.seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed) {
                        continue;
                    }
                    let ps = &pparams
                        [pd.params_start as usize..(pd.params_start + pd.params_len) as usize];
                    match worker.check_pending_decl(pd, ps) {
                        Ok(()) => {}
                        Err(e) if e.is_reject() => {
                            earliest_reject_seq.fetch_min(pd.seq as usize, Ordering::Relaxed);
                            if best_reject.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_reject = Some((pd.seq, e));
                            }
                        }
                        Err(e) => {
                            if best_decline.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_decline = Some((pd.seq, e));
                            }
                        }
                    }
                }
            }
            (best_reject, best_decline)
        };

        let shared = Arc::clone(&self.shared);

        let (best_reject, best_decline) = std::thread::scope(|scope| {
            let max_decl_fuel = self.max_decl_fuel;
            let deadline = self.deadline;
            let mut handles = Vec::with_capacity(nthreads - 1);
            for _ in 1..nthreads {
                let sh = Arc::clone(&shared);
                let lv = self.levels.clone_for_worker();
                let f = &run_worker_loop;
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(crate::sys::worker_stack_size())
                        .spawn_scoped(scope, move || {
                            let mut worker =
                                Kernel::spawn_worker(sh, lv, per_worker_hint, nthreads);
                            worker.max_decl_fuel = max_decl_fuel;
                            worker.deadline = deadline;
                            let res = f(&mut worker);
                            std::mem::forget(worker);
                            res
                        })
                        .expect("failed to spawn worker thread"),
                );
            }

            // Main thread executes as Worker 0.
            self.reserve_worker_tables(per_worker_hint, true, nthreads);
            let mut best_rej: Option<(u32, Verdict)> = None;
            let mut best_dec: Option<(u32, Verdict)> = None;
            let (r0, d0) = run_worker_loop(self);
            if let Some(x) = r0 {
                best_rej = Some(x);
            }
            if let Some(x) = d0 {
                best_dec = Some(x);
            }

            for h in handles {
                let (rj, dc) = h.join().expect("worker thread panicked");
                if let Some((s, v)) = rj {
                    if best_rej.as_ref().is_none_or(|(bs, _)| s < *bs) {
                        best_rej = Some((s, v));
                    }
                }
                if let Some((s, v)) = dc {
                    if best_dec.as_ref().is_none_or(|(bs, _)| s < *bs) {
                        best_dec = Some((s, v));
                    }
                }
            }
            (best_rej, best_dec)
        });
        if let (Some(t0), Some(ps)) = (p2_total_start, p2_start) {
            let total_s = t0.elapsed().as_secs_f64();
            let check_s = ps.elapsed().as_secs_f64();
            let prep_s = (total_s - check_s).max(0.0);
            eprintln!(
                "phase2: total={total_s:.3}s (prep={prep_s:.3}s check={check_s:.3}s decls={total} threads={nthreads})"
            );
        }

        crate::sys::disable_thp();
        self.cur_seq = u32::MAX;
        if let Some((_, v)) = best_reject {
            return Err(v);
        }
        if let Some((_, v)) = best_decline {
            return Err(v);
        }
        Ok(())
    }

    /// Schedule ready declarations in parallel grouped by namespace while preserving exact
    /// deterministic file-order first-error reporting and exit codes.
    pub fn check_decls_parallel_by_namespace(
        &mut self,
        pending: Vec<PendingDecl>,
        pparams: Vec<u32>,
        preserve_main_cache: bool,
    ) -> KResult<()> {
        let total = pending.len();
        if total == 0 {
            return Ok(());
        }
        let nthreads = self.threads.min(total);
        if nthreads <= 1 {
            let mut sorted = pending;
            sorted.sort_unstable_by_key(|pd| pd.seq);
            let mut first_decline: Option<Verdict> = None;
            for pd in sorted {
                let ps =
                    &pparams[pd.params_start as usize..(pd.params_start + pd.params_len) as usize];
                match self.check_pending_decl(pd, ps) {
                    Ok(()) => {}
                    Err(e) if e.is_reject() => {
                        self.cur_seq = u32::MAX;
                        return Err(e);
                    }
                    Err(e) => {
                        if first_decline.is_none() {
                            first_decline = Some(e);
                        }
                    }
                }
            }
            self.cur_seq = u32::MAX;
            return match first_decline {
                Some(e) => Err(e),
                None => Ok(()),
            };
        }

        // Group ready declarations by namespace key so workers maximize intra-namespace cache reuse.
        let mut by_ns: std::collections::HashMap<u32, Vec<PendingDecl>> =
            std::collections::HashMap::new();
        for pd in pending {
            let ns = self.names.namespace_key(pd.name_id);
            by_ns.entry(ns).or_default().push(pd);
        }
        const MAX_BUCKET: usize = 256;
        let mut buckets: Vec<Vec<PendingDecl>> = Vec::with_capacity(by_ns.len());
        for (_, mut group) in by_ns {
            group.sort_unstable_by_key(|pd| pd.seq);
            if group.len() <= MAX_BUCKET {
                buckets.push(group);
            } else {
                for chunk in group.chunks(MAX_BUCKET) {
                    buckets.push(chunk.to_vec());
                }
            }
        }
        // Order buckets by their earliest file-order `seq` so early errors surface immediately
        // and workers mostly traverse increasing `seq`.
        buckets.sort_unstable_by_key(|b| b[0].seq);

        type WorkerVerdicts = (Option<(u32, Verdict)>, Option<(u32, Verdict)>);
        let next_bucket = AtomicUsize::new(0);
        let earliest_reject_seq = AtomicUsize::new(usize::MAX);
        let nbuckets = buckets.len();
        let per_worker_hint = (self.file_size / nthreads).max(64 << 10);

        let run_worker = |worker: &mut Kernel, is_main_hot: bool| -> WorkerVerdicts {
            let mut best_reject: Option<(u32, Verdict)> = None;
            let mut best_decline: Option<(u32, Verdict)> = None;
            let mut last_seq: u32 = 0;
            loop {
                let bi = next_bucket.fetch_add(1, Ordering::Relaxed);
                if bi >= nbuckets {
                    break;
                }
                let bucket = &buckets[bi];
                if (bucket[0].seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed) {
                    break;
                }
                // If moving to an earlier `seq` than previously checked on this worker, flush
                // ephemeral caches so declarations with `seq >= cur_seq` can never leak via cache.
                if !is_main_hot && bucket[0].seq <= last_seq {
                    worker.reset_durable_values();
                }
                for &pd in bucket {
                    if (pd.seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed) {
                        break;
                    }
                    let ps = &pparams
                        [pd.params_start as usize..(pd.params_start + pd.params_len) as usize];
                    match worker.check_pending_decl(pd, ps) {
                        Ok(()) => {}
                        Err(e) if e.is_reject() => {
                            earliest_reject_seq.fetch_min(pd.seq as usize, Ordering::Relaxed);
                            if best_reject.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_reject = Some((pd.seq, e));
                            }
                            break;
                        }
                        Err(e) => {
                            if best_decline.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_decline = Some((pd.seq, e));
                            }
                        }
                    }
                    last_seq = pd.seq;
                }
            }
            (best_reject, best_decline)
        };

        let shared = Arc::clone(&self.shared);
        let base_levels = self.levels.clone();
        let (best_reject, best_decline) = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(nthreads - 1);
            let max_decl_fuel = self.max_decl_fuel;
            let deadline = self.deadline;
            for _ in 1..nthreads {
                let sh = Arc::clone(&shared);
                let lv = base_levels.clone();
                let f = &run_worker;
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(crate::sys::worker_stack_size())
                        .spawn_scoped(scope, move || {
                            let mut worker =
                                Kernel::spawn_worker(sh, lv, per_worker_hint, nthreads);
                            worker.max_decl_fuel = max_decl_fuel;
                            worker.deadline = deadline;
                            f(&mut worker, false)
                        })
                        .expect("failed to spawn worker thread"),
                );
            }

            if !preserve_main_cache {
                self.reserve_worker_tables(per_worker_hint, true, nthreads);
            }
            let (mut best_rej, mut best_dec) = run_worker(self, preserve_main_cache);
            for h in handles {
                let (rj, dc) = h.join().expect("worker thread panicked");
                if let Some((s, v)) = rj {
                    if best_rej.as_ref().is_none_or(|(bs, _)| s < *bs) {
                        best_rej = Some((s, v));
                    }
                }
                if let Some((s, v)) = dc {
                    if best_dec.as_ref().is_none_or(|(bs, _)| s < *bs) {
                        best_dec = Some((s, v));
                    }
                }
            }
            (best_rej, best_dec)
        });

        self.cur_seq = u32::MAX;
        if let Some((_, v)) = best_reject {
            return Err(v);
        }
        if let Some((_, v)) = best_decline {
            return Err(v);
        }
        Ok(())
    }

    /// Check `body` against already-verified `ty`.
    /// When leading lambdas of `body` have the exact same domain AST node ID as leading Pis of `ty`,
    /// skip re-checking the domain (already verified when `ty` was checked!) and bind the canonical local!
    fn check_value_against_type_fast(&mut self, mut body: u32, mut ty: u32) -> FResult<bool> {
        let saved_depth = self.depth;
        let mut env = ENV_EMPTY;
        loop {
            while self.node(body).tag == TermTag::Annot {
                body = self.node(body).a;
            }
            while self.node(ty).tag == TermTag::Annot {
                ty = self.node(ty).a;
            }
            let b = self.node(body);
            let t = self.node(ty);
            if b.tag != TermTag::Lam || t.tag != TermTag::Pi || b.a != t.a {
                break;
            }
            self.tick()?;
            let b_reads = self.node(b.b).reads_zero();
            let t_reads = self.node(t.b).reads_zero();
            let x = if b_reads || t_reads {
                let dom = self.eval(b.a, env, 0)?;
                self.enter_binder_local(dom)
            } else {
                self.enter_unused_binder();
                crate::value::VAL_UNUSED
            };
            env = self.push_env(env, x);
            body = b.b;
            ty = t.b;
        }
        let ok = if self.node(body).tag == TermTag::Lam {
            let expected = self.eval(ty, env, 0)?;
            self.check_lambda(body, env, 0, expected)
        } else {
            let actual = self.infer(body, env, 0, true)?;
            let expected = self.eval(ty, env, 0)?;
            self.def_eq(actual, expected)
        };
        self.restore_depth(saved_depth);
        ok
    }

    pub fn check_value_against_type(&mut self, body: u32, ty: u32) -> KResult<()> {
        let ok = self.check_value_against_type_fast(body, ty);
        if !self.finish_fast(ok)? {
            return Err(Verdict::reject("declaration value type mismatch"));
        }
        Ok(())
    }

    /// General JSON declaration dispatcher (handles `inductive`, `quot`, unsafe/partial, and fallback constants).
    pub fn check_json_decl(&mut self, kind_str: &str, data: &JsonVal) -> KResult<()> {
        match kind_str {
            "inductive" => {
                self.start_declaration();
                match self.with_scratch(|k| k.check_inductive(data)) {
                    Ok(()) => {}
                    Err(e)
                        if e.is_decline()
                            && (self.defer_decls || self.threads > 1)
                            && !self.pending_decls.is_empty() =>
                    {
                        self.deferred_decline_seq = self.deferred_decline_seq.min(self.next_seq);
                        if self.deferred_decline.is_none() {
                            if let VerdictKind::Decline(msg) = e.into_kind() {
                                self.deferred_decline = Some(msg);
                            }
                        }
                    }
                    Err(e) => return Err(e),
                }
                self.decl_count += 1;
                Ok(())
            }
            "quot" => {
                self.start_declaration();
                match self.with_scratch(|k| k.check_quotient(data)) {
                    Ok(()) => {}
                    Err(e)
                        if e.is_decline()
                            && (self.defer_decls || self.threads > 1)
                            && !self.pending_decls.is_empty() =>
                    {
                        self.deferred_decline_seq = self.deferred_decline_seq.min(self.next_seq);
                        if self.deferred_decline.is_none() {
                            if let VerdictKind::Decline(msg) = e.into_kind() {
                                self.deferred_decline = Some(msg);
                            }
                        }
                    }
                    Err(e) => return Err(e),
                }
                self.decl_count += 1;
                Ok(())
            }
            "def" | "thm" | "axiom" | "opaque" => {
                let is_unsafe = data
                    .get("isUnsafe")
                    .and_then(|v| v.as_bool().ok())
                    .unwrap_or(false)
                    || data
                        .get("safety")
                        .and_then(|v| v.as_str().ok())
                        .map(|s| s != "safe")
                        .unwrap_or(false);
                if is_unsafe {
                    let name_id = self.lookup_exp_name(data.req("name")?.as_u32()?)?;
                    if name_id == 0 || self.is_taken(name_id) {
                        return Err(Verdict::reject("duplicate or anonymous unsafe declaration"));
                    }
                    self.shared_mut().unsafe_names.insert(name_id);
                    if self.deferred_decline.is_none() {
                        self.deferred_decline = Some("unsafe or partial declaration".to_string());
                    }
                    return Ok(());
                }
                let kind = match kind_str {
                    "def" => DeclKind::Def,
                    "thm" => DeclKind::Thm,
                    "axiom" => DeclKind::Axiom,
                    "opaque" => DeclKind::Opaque,
                    _ => unreachable!(),
                };
                let raw_name = data.req("name")?.as_u32()?;
                let raw_type = data.req("type")?.as_u32()?;
                let raw_value = if kind == DeclKind::Axiom {
                    None
                } else {
                    Some(data.req("value")?.as_u32()?)
                };
                let lp_arr = data.req("levelParams")?.as_arr()?;
                self.param_buf.clear();
                for x in lp_arr {
                    self.param_buf.push(x.as_u32()?);
                }
                let hint = if kind == DeclKind::Def {
                    parse_hint(data.get("hints"))?
                } else {
                    HINT_OPAQUE
                };
                self.check_constant_fast(kind, raw_name, raw_type, raw_value, hint)
            }
            _ => Err(Verdict::decline(format!(
                "unsupported declaration kind '{kind_str}'"
            ))),
        }
    }
}

pub(crate) fn parse_hint(val: Option<&JsonVal>) -> KResult<u32> {
    let Some(v) = val else {
        return Ok(HINT_OPAQUE);
    };
    match v {
        JsonVal::Str(s) => match s.as_str() {
            "opaque" => Ok(HINT_OPAQUE),
            "abbrev" => Ok(HINT_ABBREV),
            _ => Err(Verdict::reject("unknown hint string")),
        },
        JsonVal::Obj(_) => {
            let reg = v.req("regular")?.as_u32()?;
            Ok(reg.saturating_add(1).min(HINT_ABBREV - 1))
        }
        _ => Err(Verdict::reject("invalid hints field")),
    }
}
