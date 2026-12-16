use crate::ast::{Declaration, TermTag, HINT_ABBREV, HINT_OPAQUE};
use crate::env::{Kernel, PendingDecl, ALPHA_ADAPTIVE_STEPS, HC_DEF};
use crate::error::{KResult, Verdict};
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
        self.fuel = ALPHA_ADAPTIVE_STEPS;
        self.alpha_on = false;
        self.ite_active = 0;
        self.probe_fuel = -1;
        self.probe_exhausted = false;
        self.projection_retry = false;
        self.depth = 0;
        self.binder_keys.clear();
        self.val_stack.clear();
        self.expr_stack.clear();
        self.succ_stack.clear();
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
        if self.threads > 1 {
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
            if kind == DeclKind::Def {
                self.set_head_class(name_id, HC_DEF);
                // Certify native Nat.<op> / ite in Phase 1 (only ~15 defs in Init)
                self.try_certify_def(name_id, seq)?;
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
        self.start_declaration();
        self.enter_params(ps);
        let lev = self.sort_of(ty, ENV_EMPTY, 0, true).map_err(|e| match e {
            Verdict::Reject(s) => {
                Verdict::Reject(format!("{}: {s}", self.names.format_name(name_id)))
            }
            Verdict::Decline(s) => {
                Verdict::Decline(format!("{}: {s}", self.names.format_name(name_id)))
            }
        })?;
        if kind == DeclKind::Thm && !self.levels.ueq(lev, LEVEL_ZERO) {
            return Err(Verdict::reject("theorem type is not a proposition"));
        }
        if raw_value.is_some() {
            self.check_value_against_type(body, ty)
                .map_err(|e| match e {
                    Verdict::Reject(s) => {
                        Verdict::Reject(format!("{}: {s}", self.names.format_name(name_id)))
                    }
                    Verdict::Decline(s) => {
                        Verdict::Decline(format!("{}: {s}", self.names.format_name(name_id)))
                    }
                })?;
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
        if kind == DeclKind::Def {
            self.set_head_class(name_id, HC_DEF);
            self.try_certify_def(name_id, seq)?;
        }
        self.decl_count += 1;
        Ok(())
    }

    /// Check one deferred declaration inside a Phase-2 worker, enforcing strict `d.seq < pd.seq` visibility.
    pub fn check_pending_decl(&mut self, pd: PendingDecl, params: &[u32]) -> KResult<()> {
        self.cur_seq = pd.seq;
        self.start_declaration();
        self.cur_params.clear();
        self.cur_params.extend_from_slice(params);
        self.cur_params_id = pd.params_id;

        let lev = self
            .sort_of(pd.ty, ENV_EMPTY, 0, true)
            .map_err(|e| match e {
                Verdict::Reject(s) => {
                    Verdict::Reject(format!("{}: {s}", self.names.format_name(pd.name_id)))
                }
                Verdict::Decline(s) => {
                    Verdict::Decline(format!("{}: {s}", self.names.format_name(pd.name_id)))
                }
            })?;
        if pd.kind == DeclKind::Thm && !self.levels.ueq(lev, LEVEL_ZERO) {
            return Err(Verdict::reject("theorem type is not a proposition"));
        }
        if pd.kind != DeclKind::Axiom {
            self.check_value_against_type(pd.body, pd.ty)
                .map_err(|e| match e {
                    Verdict::Reject(s) => {
                        Verdict::Reject(format!("{}: {s}", self.names.format_name(pd.name_id)))
                    }
                    Verdict::Decline(s) => {
                        Verdict::Decline(format!("{}: {s}", self.names.format_name(pd.name_id)))
                    }
                })?;
        }
        Ok(())
    }

    /// Phase 2: verify all deferred declarations in parallel using guided contiguous chunks.
    /// Every worker processes chunks in strictly increasing `seq` order, preserving cache soundness
    /// and cross-declaration memo reuse while dynamically load-balancing tail stragglers.
    pub fn finish_parallel_checks(&mut self) -> KResult<()> {
        self.free_phase1_maps();
        let total = self.pending_decls.len();
        if total == 0 {
            return Ok(());
        }
        let nthreads = self.threads.min(total);
        if nthreads <= 1 {
            let pending = std::mem::take(&mut self.pending_decls);
            let pparams = std::mem::take(&mut self.pending_params);
            self.reserve_worker_tables(self.file_size, false);
            let mut first_decline: Option<Verdict> = None;
            for pd in pending {
                let ps =
                    &pparams[pd.params_start as usize..(pd.params_start + pd.params_len) as usize];
                match self.check_pending_decl(pd, ps) {
                    Ok(()) => {}
                    Err(e @ Verdict::Reject(_)) => return Err(e),
                    Err(e @ Verdict::Decline(_)) => {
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

        type WorkerVerdicts = (Option<(u32, Verdict)>, Option<(u32, Verdict)>);
        let p2_start = std::time::Instant::now();

        let pending = std::mem::take(&mut self.pending_decls);
        let pparams = std::mem::take(&mut self.pending_params);
        let per_worker_hint = (self.file_size / nthreads).max(64 << 10);

        let cursor = AtomicUsize::new(0);
        let earliest_reject_seq = AtomicUsize::new(usize::MAX);

        let run_worker_loop = |worker: &mut Kernel| -> WorkerVerdicts {
            let mut best_reject: Option<(u32, Verdict)> = None;
            let mut best_decline: Option<(u32, Verdict)> = None;
            loop {
                // Factoring with fine-grained tail (Hummel, Schonberg & Flynn, CACM 1992):
                // contiguous module-scale chunks early for cache reuse, dropping to single-decl
                // granularity near the tail where top-level heavy target theorems live.
                let cur = cursor.load(Ordering::Relaxed);
                if cur >= total {
                    break;
                }
                if (pending[cur].seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed) {
                    break;
                }
                let rem = total - cur;
                let chunk = if rem <= nthreads * 128 {
                    1
                } else {
                    (rem / (nthreads * 12)).clamp(1, 512)
                };
                let start = cursor.fetch_add(chunk, Ordering::Relaxed);
                if start >= total {
                    break;
                }
                let end = (start + chunk).min(total);
                for &pd in &pending[start..end] {
                    if (pd.seq as usize) >= earliest_reject_seq.load(Ordering::Relaxed) {
                        break;
                    }
                    let ps = &pparams
                        [pd.params_start as usize..(pd.params_start + pd.params_len) as usize];
                    match worker.check_pending_decl(pd, ps) {
                        Ok(()) => {}
                        Err(e @ Verdict::Reject(_)) => {
                            earliest_reject_seq.fetch_min(pd.seq as usize, Ordering::Relaxed);
                            if best_reject.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_reject = Some((pd.seq, e));
                            }
                            break;
                        }
                        Err(e @ Verdict::Decline(_)) => {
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
        let base_levels = self.levels.clone();

        let (best_reject, best_decline) = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(nthreads - 1);
            for _ in 1..nthreads {
                let sh = Arc::clone(&shared);
                let lv = base_levels.clone();
                let f = &run_worker_loop;
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(256 * 1024 * 1024)
                        .spawn_scoped(scope, move || {
                            let mut worker = Kernel::spawn_worker(sh, lv, per_worker_hint);
                            let res = f(&mut worker);
                            std::mem::forget(worker);
                            res
                        })
                        .expect("failed to spawn worker thread"),
                );
            }

            // Main thread executes as Worker 0.
            self.reserve_worker_tables(per_worker_hint, true);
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
        if std::env::var_os("HYPERLEAN_STATS").is_some() {
            eprintln!(
                "phase2: {:.3}s ({total} decls on {nthreads} threads)",
                p2_start.elapsed().as_secs_f64()
            );
        }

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
                    Err(e @ Verdict::Reject(_)) => {
                        self.cur_seq = u32::MAX;
                        return Err(e);
                    }
                    Err(e @ Verdict::Decline(_)) => {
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
                        Err(e @ Verdict::Reject(_)) => {
                            earliest_reject_seq.fetch_min(pd.seq as usize, Ordering::Relaxed);
                            if best_reject.as_ref().is_none_or(|(s, _)| pd.seq < *s) {
                                best_reject = Some((pd.seq, e));
                            }
                            break;
                        }
                        Err(e @ Verdict::Decline(_)) => {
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
            for _ in 1..nthreads {
                let sh = Arc::clone(&shared);
                let lv = base_levels.clone();
                let f = &run_worker;
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(256 * 1024 * 1024)
                        .spawn_scoped(scope, move || {
                            let mut worker = Kernel::spawn_worker(sh, lv, per_worker_hint);
                            f(&mut worker, false)
                        })
                        .expect("failed to spawn worker thread"),
                );
            }

            if !preserve_main_cache {
                self.reserve_worker_tables(per_worker_hint, true);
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
    pub fn check_value_against_type(&mut self, mut body: u32, mut ty: u32) -> KResult<()> {
        let saved_depth = self.depth;
        let mut env = ENV_EMPTY;
        loop {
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
            self.eval(ty, env, 0)
                .and_then(|expected| self.check_lambda(body, env, 0, expected))
        } else {
            self.infer(body, env, 0, true).and_then(|actual| {
                let expected = self.eval(ty, env, 0)?;
                self.def_eq(actual, expected)
            })
        };
        self.restore_depth(saved_depth);
        if !ok? {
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
                    Err(Verdict::Decline(msg))
                        if self.threads > 1 && !self.pending_decls.is_empty() =>
                    {
                        if self.deferred_decline.is_none() {
                            self.deferred_decline = Some(msg);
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
                    Err(Verdict::Decline(msg))
                        if self.threads > 1 && !self.pending_decls.is_empty() =>
                    {
                        if self.deferred_decline.is_none() {
                            self.deferred_decline = Some(msg);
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
