//! Rank 5 & 6 — Parallel Branch Verification & Stateful JSON-RPC Dispatcher (outside the TCB).
//!
//! Provides:
//! - [`IncrementalSession::check_branches_parallel`]: verify multiple candidate proof-branch
//!   suffixes against a base NDJSON export in parallel with deterministic output ordering.
//! - [`RpcServer`]: zero-dependency newline-delimited JSON-RPC handler over stdin/stdout for
//!   `src/bin/hyperlean-rpc.rs`.

use crate::inc::audit::json_escape;
use crate::inc::index::parse_kind_str;
use crate::inc::snapshot::SnapshotId;
use crate::inc::IncrementalSession;
use crate::json::{parse_json, JsonVal};
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Deterministic verification verdict for one candidate branch in [`IncrementalSession::check_branches_parallel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchCheckResult {
    pub index: usize,
    pub exit_code: i32,
    pub message: Option<String>,
    pub checked_decls: usize,
    pub skipped_decls: usize,
    pub cheat_clean: bool,
}

impl BranchCheckResult {
    pub fn to_json(&self) -> String {
        let msg = match &self.message {
            Some(m) => json_escape(m),
            None => "null".to_string(),
        };
        format!(
            "{{\"index\":{},\"exit_code\":{},\"message\":{},\"checked_decls\":{},\"skipped_decls\":{},\"cheat_clean\":{}}}",
            self.index, self.exit_code, msg, self.checked_decls, self.skipped_decls, self.cheat_clean
        )
    }
}

impl IncrementalSession {
    /// Verify multiple candidate NDJSON branch suffixes against `base_ndjson` in parallel using
    /// `max_workers` threads without mutating `self`, returning results in deterministic input order.
    pub fn check_branches_parallel(
        &self,
        base_ndjson: &[u8],
        branches: &[&[u8]],
        max_workers: usize,
    ) -> Vec<BranchCheckResult> {
        let n = branches.len();
        if n == 0 {
            return Vec::new();
        }
        let workers = max_workers.max(1).min(n);
        let next_idx = AtomicUsize::new(0);
        let mut results: Vec<Option<BranchCheckResult>> = vec![None; n];
        let results_mutex = std::sync::Mutex::new(&mut results);

        std::thread::scope(|scope| {
            for _ in 0..workers {
                let next_idx = &next_idx;
                let results_mutex = &results_mutex;
                scope.spawn(move || {
                    let mut sess = IncrementalSession::new(1);
                    let base_rep = sess.check_append(base_ndjson);
                    if let Err(e) = base_rep.verdict {
                        let code = e.code();
                        let msg = Some(e.to_string());
                        loop {
                            let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                            if idx >= n {
                                break;
                            }
                            let mut guard = results_mutex.lock().unwrap();
                            guard[idx] = Some(BranchCheckResult {
                                index: idx,
                                exit_code: code,
                                message: msg.clone(),
                                checked_decls: 0,
                                skipped_decls: 0,
                                cheat_clean: false,
                            });
                        }
                        return;
                    }
                    let base_snap = sess.fork_snapshot();
                    loop {
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= n {
                            break;
                        }
                        let _ = sess.switch_snapshot(base_snap);
                        let branch_snap = sess.fork_snapshot();
                        let _ = sess.switch_snapshot(branch_snap);
                        let (verdict, stats) = sess.check_append_verdict(branches[idx]);
                        let (exit_code, message, cheat_clean) = match verdict {
                            Ok(()) => {
                                let audit = sess.audit_axioms();
                                (0, None, audit.clean_from_cheats)
                            }
                            Err(e) => (e.code(), Some(e.to_string()), false),
                        };
                        let _ = sess.switch_snapshot(base_snap);
                        sess.drop_snapshot(branch_snap);
                        let mut guard = results_mutex.lock().unwrap();
                        guard[idx] = Some(BranchCheckResult {
                            index: idx,
                            exit_code,
                            message,
                            checked_decls: stats.checked_decls,
                            skipped_decls: stats.skipped_decls,
                            cheat_clean,
                        });
                    }
                });
            }
        });

        results
            .into_iter()
            .enumerate()
            .map(|(i, r)| {
                r.unwrap_or(BranchCheckResult {
                    index: i,
                    exit_code: 2,
                    message: Some("branch worker did not run".to_string()),
                    checked_decls: 0,
                    skipped_decls: 0,
                    cheat_clean: false,
                })
            })
            .collect()
    }
}

/// Stateful JSON-RPC server wrapping an [`IncrementalSession`] with zero external dependencies.
pub struct RpcServer {
    session: IncrementalSession,
    base_bytes: Vec<u8>,
    snap_count: usize,
    /// Optional cached NDJSON per snapshot for `check_branches`.
    snap_bytes: HashMap<u64, Vec<u8>>,
}

impl RpcServer {
    pub fn new(threads: usize) -> Self {
        Self {
            session: IncrementalSession::new(threads),
            base_bytes: Vec::new(),
            snap_count: 1,
            snap_bytes: HashMap::new(),
        }
    }

    fn ok_resp(id_json: &str, result_json: &str) -> String {
        format!("{{\"id\":{id_json},\"ok\":true,\"result\":{result_json}}}")
    }

    fn err_resp(id_json: &str, msg: &str) -> String {
        format!(
            "{{\"id\":{id_json},\"ok\":false,\"error\":{}}}",
            json_escape(msg)
        )
    }

    fn read_ndjson_param(obj: &JsonVal) -> Result<Vec<u8>, String> {
        if let Some(s) = obj.get("ndjson").and_then(|v| v.as_str().ok()) {
            return Ok(s.as_bytes().to_vec());
        }
        if let Some(p) = obj.get("path").and_then(|v| v.as_str().ok()) {
            return std::fs::read(p).map_err(|e| format!("failed to read {p}: {e}"));
        }
        Err("expected 'ndjson' or 'path' parameter".to_string())
    }

    /// Handle one JSON-RPC request line. Returns `(response_json_line, should_shutdown)`.
    pub fn handle_line(&mut self, line: &str) -> (String, bool) {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            return (String::new(), false);
        }
        let val = match parse_json(trimmed.as_bytes()) {
            Ok(v) => v,
            Err(e) => return (Self::err_resp("null", &format!("invalid JSON: {e}")), false),
        };
        let id_json = match val.get("id") {
            Some(JsonVal::Int(n)) => n.to_string(),
            Some(JsonVal::Str(s)) => json_escape(s),
            _ => "null".to_string(),
        };
        let method = match val.get("method").and_then(|v| v.as_str().ok()) {
            Some(m) => m,
            None => return (Self::err_resp(&id_json, "missing 'method' string"), false),
        };
        let params = val.get("params").unwrap_or(&val);

        match method {
            "shutdown" => (Self::ok_resp(&id_json, "{\"shutdown\":true}"), true),
            "status" => {
                let res = format!(
                    "{{\"active_snapshot\":{},\"snapshots\":{},\"decls\":{},\"env_epoch\":{}}}",
                    self.session.active_snapshot().0,
                    self.snap_count,
                    self.session.active.ordered_decls.len(),
                    self.session.env_epoch(),
                );
                (Self::ok_resp(&id_json, &res), false)
            }
            "load_base" => match Self::read_ndjson_param(params) {
                Ok(bytes) => {
                    let rep = self.session.reload_diff(&bytes);
                    let exit_code = rep.exit_code();
                    let msg = match &rep.verdict {
                        Ok(()) => {
                            self.base_bytes = bytes.clone();
                            self.snap_bytes
                                .insert(self.session.active_snapshot().0, bytes);
                            "null".to_string()
                        }
                        Err(e) => json_escape(&e.to_string()),
                    };
                    let res = format!(
                        "{{\"exit_code\":{},\"message\":{},\"total_decls\":{},\"checked_decls\":{},\"skipped_decls\":{},\"env_epoch\":{},\"cache_kept_hot\":{}}}",
                        exit_code,
                        msg,
                        rep.stats.total_decls,
                        rep.stats.checked_decls,
                        rep.stats.skipped_decls,
                        rep.stats.env_epoch,
                        rep.stats.cache_kept_hot,
                    );
                    (Self::ok_resp(&id_json, &res), false)
                }
                Err(e) => (Self::err_resp(&id_json, &e), false),
            },
            "reload_diff" => match Self::read_ndjson_param(params) {
                Ok(bytes) => {
                    let rep = self.session.reload_diff(&bytes);
                    let exit_code = rep.exit_code();
                    let msg = match &rep.verdict {
                        Ok(()) => {
                            self.snap_bytes
                                .insert(self.session.active_snapshot().0, bytes);
                            "null".to_string()
                        }
                        Err(e) => json_escape(&e.to_string()),
                    };
                    let res = format!(
                        "{{\"exit_code\":{},\"message\":{},\"total_decls\":{},\"checked_decls\":{},\"skipped_decls\":{},\"env_epoch\":{},\"cache_kept_hot\":{}}}",
                        exit_code,
                        msg,
                        rep.stats.total_decls,
                        rep.stats.checked_decls,
                        rep.stats.skipped_decls,
                        rep.stats.env_epoch,
                        rep.stats.cache_kept_hot,
                    );
                    (Self::ok_resp(&id_json, &res), false)
                }
                Err(e) => (Self::err_resp(&id_json, &e), false),
            },
            "check_append" => match Self::read_ndjson_param(params) {
                Ok(bytes) => {
                    let (verdict, stats) = self.session.check_append_verdict(&bytes);
                    let (exit_code, msg) = match verdict {
                        Ok(()) => {
                            let active_id = self.session.active_snapshot().0;
                            let entry = self.snap_bytes.entry(active_id).or_default();
                            if !entry.is_empty() && !entry.ends_with(b"\n") {
                                entry.push(b'\n');
                            }
                            entry.extend_from_slice(&bytes);
                            (0, "null".to_string())
                        }
                        Err(e) => (e.code(), json_escape(&e.to_string())),
                    };
                    let res = format!(
                        "{{\"exit_code\":{},\"message\":{},\"total_decls\":{},\"checked_decls\":{},\"skipped_decls\":{},\"env_epoch\":{},\"cache_kept_hot\":{}}}",
                        exit_code,
                        msg,
                        stats.total_decls,
                        stats.checked_decls,
                        stats.skipped_decls,
                        stats.env_epoch,
                        stats.cache_kept_hot,
                    );
                    (Self::ok_resp(&id_json, &res), false)
                }
                Err(e) => (Self::err_resp(&id_json, &e), false),
            },
            "fork" => {
                let cur_id = self.session.active_snapshot().0;
                let snap = self.session.fork_snapshot();
                self.snap_count += 1;
                if let Some(buf) = self.snap_bytes.get(&cur_id).cloned() {
                    self.snap_bytes.insert(snap.0, buf);
                }
                let res = format!("{{\"snapshot\":{}}}", snap.0);
                (Self::ok_resp(&id_json, &res), false)
            }
            "switch" => {
                let Some(sid) = params.get("snapshot").and_then(|v| v.as_u64().ok()) else {
                    return (
                        Self::err_resp(&id_json, "missing 'snapshot' integer"),
                        false,
                    );
                };
                match self.session.switch_snapshot(SnapshotId(sid)) {
                    Ok(()) => {
                        let res = format!("{{\"active_snapshot\":{}}}", sid);
                        (Self::ok_resp(&id_json, &res), false)
                    }
                    Err(e) => (Self::err_resp(&id_json, &e), false),
                }
            }
            "drop" => {
                let Some(sid) = params.get("snapshot").and_then(|v| v.as_u64().ok()) else {
                    return (
                        Self::err_resp(&id_json, "missing 'snapshot' integer"),
                        false,
                    );
                };
                let dropped = self.session.drop_snapshot(SnapshotId(sid));
                if dropped {
                    self.snap_count = self.snap_count.saturating_sub(1);
                    self.snap_bytes.remove(&sid);
                }
                let res = format!("{{\"dropped\":{dropped}}}");
                (Self::ok_resp(&id_json, &res), false)
            }
            "audit_axioms" => {
                let rep = self.session.audit_axioms();
                (Self::ok_resp(&id_json, &rep.to_json()), false)
            }
            "search_symbols" => {
                let query = params
                    .get("query")
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or("");
                let kind = params
                    .get("kind")
                    .and_then(|v| v.as_str().ok())
                    .and_then(parse_kind_str);
                let clean_only = params
                    .get("clean_only")
                    .and_then(|v| v.as_bool().ok())
                    .unwrap_or(false);
                let limit = params
                    .get("limit")
                    .and_then(|v| v.as_u64().ok())
                    .unwrap_or(50) as usize;
                let hits = self.session.search_symbols(query, kind, clean_only, limit);
                let mut arr = String::from("[");
                for (i, h) in hits.iter().enumerate() {
                    if i > 0 {
                        arr.push(',');
                    }
                    arr.push_str(&h.to_json());
                }
                arr.push(']');
                (Self::ok_resp(&id_json, &arr), false)
            }
            "decl_info" => {
                let Some(name) = params.get("name").and_then(|v| v.as_str().ok()) else {
                    return (Self::err_resp(&id_json, "missing 'name' string"), false);
                };
                match self.session.decl_info(name) {
                    Some(info) => (Self::ok_resp(&id_json, &info.to_json()), false),
                    None => (Self::ok_resp(&id_json, "null"), false),
                }
            }
            "check_branches" => {
                let Some(arr) = params.get("branches").and_then(|v| v.as_arr().ok()) else {
                    return (Self::err_resp(&id_json, "missing 'branches' array"), false);
                };
                let mut branch_bufs: Vec<Vec<u8>> = Vec::with_capacity(arr.len());
                for item in arr {
                    match item.as_str() {
                        Ok(s) => branch_bufs.push(s.as_bytes().to_vec()),
                        Err(_) => {
                            return (
                                Self::err_resp(&id_json, "each branch must be an NDJSON string"),
                                false,
                            )
                        }
                    }
                }
                let base_owned = if let Ok(b) = Self::read_ndjson_param(params) {
                    b
                } else {
                    self.snap_bytes
                        .get(&self.session.active_snapshot().0)
                        .cloned()
                        .unwrap_or_else(|| self.base_bytes.clone())
                };
                let workers = params
                    .get("workers")
                    .and_then(|v| v.as_u64().ok())
                    .unwrap_or(2) as usize;
                let refs: Vec<&[u8]> = branch_bufs.iter().map(|v| v.as_slice()).collect();
                let results = self
                    .session
                    .check_branches_parallel(&base_owned, &refs, workers);
                let mut out = String::from("[");
                for (i, r) in results.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push_str(&r.to_json());
                }
                out.push(']');
                (Self::ok_resp(&id_json, &out), false)
            }
            other => (
                Self::err_resp(&id_json, &format!("unknown method: {other}")),
                false,
            ),
        }
    }
}
