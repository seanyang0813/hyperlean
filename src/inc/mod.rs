//! Persistent Incremental Layer (outside the Trusted Computing Base).
//!
//! Wraps the zero-overhead Cold Batch Core (`crate::core`) with:
//! - Content-addressed interning (`NameId`/`LevelId`/`ExprId`/`LitId`) across reloads.
//! - Cryptographic topological `sig_hash`/`body_hash` early cutoff (BLAKE3-256):
//!   - `Theorem` and `Opaque` expose `sig_hash` (proof-only edits recheck locally and cut off
//!     downstream invalidation).
//!   - `Def` (including `@[irreducible]` `Def`s), `Inductive`, `Quot`, and `Axiom` expose
//!     `body_hash` (any edit invalidates downstream dependents).
//! - Cache retention rules: keep `Type`/`Whnf` caches hot on pure appends and `Theorem`/`Opaque`
//!   body-only edits; bump `env_epoch` and flush ephemeral `Whnf`/`DefEq`/`Type` caches whenever
//!   any `Def`, `Inductive`, `Quot`, `Axiom`, or signature changes.
//! - Namespace-grouped parallel verification with deterministic file-order first-error reporting.
//! - Lightweight `ForkSnapshot`, `switch_snapshot`, and `DropSnapshot` session branching.

pub mod audit;
pub mod deps;
pub mod disk_cache;
pub mod hash;
pub mod index;
pub mod low_ram;
pub mod rpc;
pub mod snapshot;

use crate::ast::{Declaration, HINT_OPAQUE};
use crate::decl::DeclKind;
use crate::env::{Kernel, PendingDecl, HC_DEF};
use crate::error::{KResult, Verdict};
use crate::inc::deps::{
    compute_topo_hashes, compute_transitive_axioms, extend_transitive_axioms_in_place,
    parse_declarations, CanonicalHasher, ComputedDecl, ParsedDecl,
};
use crate::inc::hash::Hash256;
use crate::inc::snapshot::{
    ExportMapsSnapshot, PrimSnapshot, SnapshotId, SnapshotState, VerifiedDeclEntry,
    VerifiedEnvDelta, VerifiedKind,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Telemetry returned with every incremental or cold check.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IncStats {
    pub total_decls: usize,
    pub checked_decls: usize,
    pub skipped_decls: usize,
    pub env_epoch: u32,
    pub cache_kept_hot: bool,
}

/// Canonical check report used both by callers and by the differential test suite
/// asserting `ReloadDiff(base, E) == CheckCold(E)`.
#[derive(Clone, Debug)]
pub struct CheckReport {
    pub verdict: KResult<()>,
    pub verified_sigs: BTreeMap<String, Hash256>,
    pub transitive_axioms: BTreeMap<String, BTreeSet<String>>,
    pub stats: IncStats,
}

impl CheckReport {
    /// Arena exit code (`0` = accept, `1` = reject, `2` = decline).
    pub fn exit_code(&self) -> i32 {
        match &self.verdict {
            Ok(()) => 0,
            Err(v) => v.code(),
        }
    }

    fn err(v: Verdict, env_epoch: u32, cache_kept_hot: bool) -> Self {
        Self {
            verdict: Err(v),
            verified_sigs: BTreeMap::new(),
            transitive_axioms: BTreeMap::new(),
            stats: IncStats {
                total_decls: 0,
                checked_decls: 0,
                skipped_decls: 0,
                env_epoch,
                cache_kept_hot,
            },
        }
    }
}

/// Run the zero-overhead Cold Batch Core (`Kernel::new(threads)`) on `ndjson` and, on acceptance,
/// extract the canonical verified signatures and transitive axiom map for differential comparison.
pub fn check_cold(ndjson: &[u8], threads: usize) -> CheckReport {
    let mut cold = Kernel::new(threads);
    let verdict = cold.check_bytes(ndjson);
    if let Err(e) = verdict {
        return CheckReport::err(e, cold.env_epoch, false);
    }

    // Extract canonical verified signatures & transitive axioms outside the Cold Batch TCB run.
    let mut ca = Kernel::new_content_addressed(1);
    let decls =
        parse_declarations(&mut ca, ndjson, true).expect("accepted cold export must parse cleanly");
    let mut hasher = CanonicalHasher::new();
    let computed = compute_topo_hashes(&ca, &mut hasher, None, None, &decls);
    let ax_map = compute_transitive_axioms(None, &decls, &computed);

    let mut verified_sigs = BTreeMap::new();
    let mut transitive_axioms = BTreeMap::new();
    for comp in &computed {
        for &(nid, sig_h) in &comp.item_sigs {
            let name_str = ca.names.format_name(nid);
            verified_sigs.insert(name_str.clone(), sig_h);
            let mut ax_strs = BTreeSet::new();
            if let Some(ax_ids) = ax_map.get(&nid) {
                for &aid in ax_ids {
                    ax_strs.insert(ca.names.format_name(aid));
                }
            }
            transitive_axioms.insert(name_str, ax_strs);
        }
    }

    CheckReport {
        verdict: Ok(()),
        verified_sigs,
        transitive_axioms,
        stats: IncStats {
            total_decls: decls.len(),
            checked_decls: decls.len(),
            skipped_decls: 0,
            env_epoch: cold.env_epoch,
            cache_kept_hot: false,
        },
    }
}

/// Persistent Incremental Verification Session wrapping a content-addressed `Kernel`.
pub struct IncrementalSession {
    kernel: Kernel,
    hasher: CanonicalHasher,
    active_id: SnapshotId,
    active: SnapshotState,
    snapshots: HashMap<SnapshotId, SnapshotState>,
    next_snapshot_id: u64,
}

impl IncrementalSession {
    /// Create a new empty incremental verification session with `threads` worker threads.
    pub fn new(threads: usize) -> Self {
        let kernel = Kernel::new_content_addressed(threads);
        let root_id = SnapshotId(0);
        let active = SnapshotState::empty(kernel.env_epoch);
        Self {
            kernel,
            hasher: CanonicalHasher::new(),
            active_id: root_id,
            active,
            snapshots: HashMap::new(),
            next_snapshot_id: 1,
        }
    }

    pub fn env_epoch(&self) -> u32 {
        self.kernel.env_epoch
    }

    pub fn active_snapshot(&self) -> SnapshotId {
        self.active_id
    }

    /// Fork the current committed snapshot into an isolated handle.
    /// Immutable content-addressed slabs remain shared; mutating one branch never affects others.
    pub fn fork_snapshot(&mut self) -> SnapshotId {
        let id = SnapshotId(self.next_snapshot_id);
        self.next_snapshot_id += 1;
        let mut snap = self.active.clone();
        snap.export_maps =
            ExportMapsSnapshot::capture(&self.kernel, self.active.export_maps.has_header);
        self.snapshots.insert(id, snap);
        id
    }

    /// Switch the session's active state to a previously forked snapshot.
    pub fn switch_snapshot(&mut self, id: SnapshotId) -> Result<(), String> {
        if id == self.active_id {
            return Ok(());
        }
        let target = self
            .snapshots
            .remove(&id)
            .ok_or_else(|| format!("unknown snapshot {:?}", id))?;
        let mut prev = std::mem::replace(&mut self.active, target);
        prev.export_maps = ExportMapsSnapshot::capture(&self.kernel, prev.export_maps.has_header);
        if self.active.env_epoch != prev.env_epoch
            || self.active.ordered_decls.len() != prev.ordered_decls.len()
            || !snapshots_same_env(&prev, &self.active)
        {
            self.kernel.flush_ephemeral_caches();
        }
        self.active.install_into(&mut self.kernel);
        self.snapshots.insert(self.active_id, prev);
        self.active_id = id;
        Ok(())
    }

    /// Drop a forked snapshot handle. Returns `false` if unknown or currently active.
    pub fn drop_snapshot(&mut self, id: SnapshotId) -> bool {
        if id == self.active_id {
            return false;
        }
        self.snapshots.remove(&id).is_some()
    }

    /// Materialize the full canonical `(verified_sigs, transitive_axioms)` maps for the active
    /// snapshot (used by `check_append`, `reload_diff`, and differential verification).
    pub fn verified_report(
        &self,
    ) -> (
        BTreeMap<String, Hash256>,
        BTreeMap<String, BTreeSet<String>>,
    ) {
        let mut verified_sigs = BTreeMap::new();
        let mut transitive_axioms = BTreeMap::new();
        for entry in &self.active.ordered_decls {
            for &(nid, sig_h) in &entry.item_sigs {
                let name_str = self.kernel.names.format_name(nid);
                verified_sigs.insert(name_str.clone(), sig_h);
                let mut ax_strs = BTreeSet::new();
                if let Some(ax_ids) = self.active.transitive_axioms.get(&nid) {
                    for &aid in ax_ids {
                        ax_strs.insert(self.kernel.names.format_name(aid));
                    }
                }
                transitive_axioms.insert(name_str, ax_strs);
            }
        }
        (verified_sigs, transitive_axioms)
    }

    /// Progressively append NDJSON records and return only `(verdict, IncStats)` without
    /// materializing the full O(N) string signature/axiom maps — ideal for tight AI proof loops.
    pub fn check_append_verdict(&mut self, delta_ndjson: &[u8]) -> (KResult<()>, IncStats) {
        let expect_header = !self.active.export_maps.has_header;
        self.kernel.file_size = self.kernel.file_size.saturating_add(delta_ndjson.len());

        // Lightweight O(1) export-map checkpoint for rollback (zero cloning of dense exp_* vecs!).
        let prev_exp_names_len = self.kernel.exp_names.len();
        let prev_exp_levels_len = self.kernel.exp_levels.len();
        let prev_exp_terms_len = self.kernel.exp_terms.len();
        let prev_name_dense = self.kernel.name_ids.dense_len;
        let prev_level_dense = self.kernel.level_ids.dense_len;
        let prev_term_dense = self.kernel.term_ids.dense_len;
        let prev_name_sparse = self.kernel.name_ids.sparse.clone();
        let prev_level_sparse = self.kernel.level_ids.sparse.clone();
        let prev_term_sparse = self.kernel.term_ids.sparse.clone();
        let prev_next_seq = self.kernel.next_seq;

        let restore_maps = |k: &mut Kernel| {
            k.exp_names.truncate(prev_exp_names_len);
            k.exp_levels.truncate(prev_exp_levels_len);
            k.exp_terms.truncate(prev_exp_terms_len);
            k.name_ids.dense_len = prev_name_dense;
            k.level_ids.dense_len = prev_level_dense;
            k.term_ids.dense_len = prev_term_dense;
            k.name_ids.sparse = prev_name_sparse;
            k.level_ids.sparse = prev_level_sparse;
            k.term_ids.sparse = prev_term_sparse;
            k.next_seq = prev_next_seq;
        };

        let decls = match parse_declarations(&mut self.kernel, delta_ndjson, expect_header) {
            Ok(d) => d,
            Err(e) => {
                restore_maps(&mut self.kernel);
                return (
                    Err(e),
                    IncStats {
                        env_epoch: self.kernel.env_epoch,
                        cache_kept_hot: true,
                        ..Default::default()
                    },
                );
            }
        };

        let computed = compute_topo_hashes(
            &self.kernel,
            &mut self.hasher,
            Some(&self.active.exposed_map),
            Some(&self.active.taken),
            &decls,
        );

        let base_seq = prev_next_seq;
        let exec = self.verify_decl_list(&decls, &computed, base_seq, true, false);
        match exec {
            Ok((new_entries, checked_decls, skipped_decls)) => {
                extend_transitive_axioms_in_place(
                    &mut self.active.transitive_axioms,
                    &decls,
                    &computed,
                );
                for entry in new_entries {
                    let idx = self.active.ordered_decls.len();
                    self.active.by_primary.insert(entry.primary_name, idx);
                    for &nid in &entry.all_names {
                        self.active.exposed_map.insert(nid, entry.exposed_hash);
                        self.active.taken.insert(nid);
                    }
                    self.active.ordered_decls.push(entry);
                }
                self.active.export_maps.has_header = true;
                self.active.export_maps.next_seq = self.kernel.next_seq;
                self.active.env_epoch = self.kernel.env_epoch;

                (
                    Ok(()),
                    IncStats {
                        total_decls: self.active.ordered_decls.len(),
                        checked_decls,
                        skipped_decls: self
                            .active
                            .ordered_decls
                            .len()
                            .saturating_sub(checked_decls)
                            .max(skipped_decls),
                        env_epoch: self.kernel.env_epoch,
                        cache_kept_hot: true,
                    },
                )
            }
            Err((verdict, touched_env)) => {
                if touched_env {
                    self.kernel.flush_ephemeral_caches();
                }
                self.kernel.shared_mut().clear_declarations();
                for entry in &self.active.ordered_decls {
                    entry.env_delta.apply(&mut self.kernel, entry.seq);
                }
                restore_maps(&mut self.kernel);
                self.kernel.cur_seq = u32::MAX;
                self.kernel.deferred_decline = None;
                self.kernel.deferred_decline_seq = u32::MAX;
                (
                    Err(verdict),
                    IncStats {
                        env_epoch: self.kernel.env_epoch,
                        cache_kept_hot: !touched_env,
                        ..Default::default()
                    },
                )
            }
        }
    }

    /// Progressively append NDJSON records (header on first call, delta records on subsequent
    /// calls) to the current snapshot, keeping `Type`/`Whnf` caches hot and checking only the
    /// newly appended declarations.
    pub fn check_append(&mut self, delta_ndjson: &[u8]) -> CheckReport {
        let (verdict, stats) = self.check_append_verdict(delta_ndjson);
        match verdict {
            Ok(()) => self.build_report(stats),
            Err(e) => CheckReport::err(e, stats.env_epoch, stats.cache_kept_hot),
        }
    }

    /// Reload a complete NDJSON export and diff it against the active snapshot, returning only
    /// `(verdict, IncStats)` without materializing full string signature/axiom maps.
    pub fn reload_diff_verdict(&mut self, full_ndjson: &[u8]) -> (KResult<()>, IncStats) {
        let prev_maps =
            ExportMapsSnapshot::capture(&self.kernel, self.active.export_maps.has_header);
        self.kernel.reset_export_maps();
        self.kernel.file_size = full_ndjson.len();

        let decls = match parse_declarations(&mut self.kernel, full_ndjson, true) {
            Ok(d) => d,
            Err(e) => {
                prev_maps.restore(&mut self.kernel);
                return (
                    Err(e),
                    IncStats {
                        env_epoch: self.kernel.env_epoch,
                        cache_kept_hot: true,
                        ..Default::default()
                    },
                );
            }
        };

        let computed = compute_topo_hashes(&self.kernel, &mut self.hasher, None, None, &decls);
        let can_keep_cache_hot = self.can_keep_cache_hot(&decls, &computed);

        if !can_keep_cache_hot {
            self.kernel.flush_ephemeral_caches();
            self.kernel.shared_mut().clear_declarations();
        }

        let exec = self.verify_decl_list(&decls, &computed, 1, can_keep_cache_hot, true);
        match exec {
            Ok((entries, checked_decls, skipped_decls)) => {
                let mut by_primary = HashMap::with_capacity(entries.len());
                let mut exposed_map = HashMap::with_capacity(entries.len() * 2);
                let mut taken = HashSet::with_capacity(entries.len() * 2);
                for (idx, entry) in entries.iter().enumerate() {
                    by_primary.insert(entry.primary_name, idx);
                    for &nid in &entry.all_names {
                        exposed_map.insert(nid, entry.exposed_hash);
                        taken.insert(nid);
                    }
                }
                let transitive_axioms = compute_transitive_axioms(None, &decls, &computed);
                let mut empty_maps = ExportMapsSnapshot::empty();
                empty_maps.has_header = true;
                empty_maps.next_seq = self.kernel.next_seq;
                self.active = SnapshotState {
                    ordered_decls: entries,
                    by_primary,
                    exposed_map,
                    taken,
                    transitive_axioms,
                    export_maps: empty_maps,
                    env_epoch: self.kernel.env_epoch,
                };

                (
                    Ok(()),
                    IncStats {
                        total_decls: decls.len(),
                        checked_decls,
                        skipped_decls,
                        env_epoch: self.kernel.env_epoch,
                        cache_kept_hot: can_keep_cache_hot,
                    },
                )
            }
            Err((verdict, touched_env)) => {
                if !can_keep_cache_hot || touched_env {
                    self.kernel.flush_ephemeral_caches();
                }
                self.kernel.shared_mut().clear_declarations();
                for entry in &self.active.ordered_decls {
                    entry.env_delta.apply(&mut self.kernel, entry.seq);
                }
                prev_maps.restore(&mut self.kernel);
                self.kernel.cur_seq = u32::MAX;
                self.kernel.deferred_decline = None;
                self.kernel.deferred_decline_seq = u32::MAX;
                (
                    Err(verdict),
                    IncStats {
                        env_epoch: self.kernel.env_epoch,
                        cache_kept_hot: can_keep_cache_hot && !touched_env,
                        ..Default::default()
                    },
                )
            }
        }
    }

    /// Reload a complete NDJSON export and diff it against the active snapshot.
    ///
    /// - Keeps `Type`/`Whnf` caches hot if only appends or `Theorem`/`Opaque` body-only edits
    ///   occurred.
    /// - Bumps `env_epoch` and flushes ephemeral `Whnf`/`DefEq`/`Type` caches completely if any
    ///   `Def` (including `@[irreducible]`), `Inductive`, `Quot`, `Axiom`, or signature changed,
    ///   or if declarations were deleted/reordered/inserted earlier.
    /// - Skips re-checking a declaration ONLY when its topological `body_hash` (incorporating all
    ///   semantically relevant transitive dependency hashes) is identical to the verified snapshot.
    pub fn reload_diff(&mut self, full_ndjson: &[u8]) -> CheckReport {
        let (verdict, stats) = self.reload_diff_verdict(full_ndjson);
        match verdict {
            Ok(()) => self.build_report(stats),
            Err(e) => CheckReport::err(e, stats.env_epoch, stats.cache_kept_hot),
        }
    }

    /// True iff `decls` only appends new declarations and/or edits `Theorem`/`Opaque` proof bodies
    /// relative to `self.active` (zero changes to any `Def`, `Inductive`, `Quot`, `Axiom`, or
    /// declaration signature, and zero deletions/reorders/prefix insertions).
    fn can_keep_cache_hot(&self, decls: &[ParsedDecl], computed: &[ComputedDecl]) -> bool {
        if self.active.ordered_decls.is_empty() {
            return true;
        }
        if decls.len() < self.active.ordered_decls.len() {
            return false;
        }
        for (old, (decl, comp)) in self
            .active
            .ordered_decls
            .iter()
            .zip(decls.iter().zip(computed.iter()))
        {
            if comp.duplicate_or_anon {
                return false;
            }
            let new_kind = match decl {
                ParsedDecl::Constant { kind, .. } => VerifiedKind::from(*kind),
                ParsedDecl::Inductive { .. } => VerifiedKind::Inductive,
                ParsedDecl::Quot { .. } => VerifiedKind::Quot,
                ParsedDecl::Unsafe { .. } => return false,
            };
            if new_kind != old.kind || decl.primary_name() != old.primary_name {
                return false;
            }
            match old.kind {
                VerifiedKind::Thm | VerifiedKind::Opaque => {
                    if comp.sig_hash != old.sig_hash {
                        return false;
                    }
                }
                VerifiedKind::Def
                | VerifiedKind::Axiom
                | VerifiedKind::Inductive
                | VerifiedKind::Quot => {
                    if comp.body_hash != old.body_hash {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Verify a list of parsed declarations (`ReloadDiff` when `allow_reuse == true`, `CheckAppend`
    /// when `allow_reuse == false`), skipping declarations with identical `body_hash` in
    /// `self.active` and scheduling ready constants in parallel grouped by namespace with
    /// deterministic file-order first-error reporting.
    ///
    /// On error returns `Err((verdict, touched_env))` where `touched_env` is true if any
    /// non-proof declaration (`Def`, `Inductive`, `Quot`, `Axiom`) was installed during the attempt.
    fn verify_decl_list(
        &mut self,
        decls: &[ParsedDecl],
        computed: &[ComputedDecl],
        start_seq: u32,
        cache_kept_hot: bool,
        allow_reuse: bool,
    ) -> Result<(Vec<VerifiedDeclEntry>, usize, usize), (Verdict, bool)> {
        let mut entries = Vec::with_capacity(decls.len());
        let mut pending: Vec<PendingDecl> = Vec::new();
        let mut pending_params: Vec<u32> = Vec::new();
        let mut checked_decls: usize = 0;
        let mut skipped_decls: usize = 0;
        let mut touched_env = false;

        let mut earliest_p1_reject: Option<(u32, Verdict)> = None;
        let mut earliest_p1_decline: Option<(u32, Verdict)> = None;

        let prefix_already_installed = if allow_reuse && cache_kept_hot {
            self.active.ordered_decls.len()
        } else {
            0
        };

        for (idx, (decl, comp)) in decls.iter().zip(computed.iter()).enumerate() {
            let seq = start_seq + idx as u32;
            self.kernel.next_seq = seq;

            match decl {
                ParsedDecl::Unsafe { names, reason } => {
                    if comp.duplicate_or_anon {
                        earliest_p1_reject = Some((
                            seq,
                            Verdict::reject("duplicate or anonymous unsafe declaration"),
                        ));
                        break;
                    }
                    for &nid in names {
                        self.kernel.shared_mut().unsafe_names.insert(nid);
                    }
                    if earliest_p1_decline.is_none() {
                        earliest_p1_decline = Some((seq, Verdict::decline(reason.clone())));
                    }
                    self.kernel.next_seq = seq + 1;
                    continue;
                }
                ParsedDecl::Inductive {
                    all_names,
                    raw_json,
                    ..
                } => {
                    if comp.duplicate_or_anon {
                        earliest_p1_reject = Some((
                            seq,
                            Verdict::reject("duplicate or anonymous inductive item"),
                        ));
                        break;
                    }
                    let primary = decl.primary_name();
                    let reusable = if allow_reuse && !comp.has_invalid_dep {
                        self.active
                            .by_primary
                            .get(&primary)
                            .map(|&oi| &self.active.ordered_decls[oi])
                            .filter(|old| {
                                old.kind == VerifiedKind::Inductive
                                    && old.body_hash == comp.body_hash
                            })
                            .cloned()
                    } else {
                        None
                    };

                    if let Some(old) = reusable {
                        if idx >= prefix_already_installed {
                            old.env_delta.apply(&mut self.kernel, seq);
                        }
                        self.kernel.next_seq = seq + 1;
                        skipped_decls += 1;
                        entries.push(VerifiedDeclEntry {
                            primary_name: primary,
                            kind: VerifiedKind::Inductive,
                            sig_hash: comp.sig_hash,
                            body_hash: comp.body_hash,
                            exposed_hash: comp.exposed_hash,
                            seq,
                            all_names: all_names.clone(),
                            item_sigs: comp.item_sigs.clone(),
                            direct_deps: merge_deps(&comp.direct_sig_deps, &comp.direct_body_deps),
                            env_delta: old.env_delta,
                        });
                    } else {
                        touched_env = true;
                        let before = PrimSnapshot::capture(&self.kernel);
                        self.kernel.start_declaration();
                        self.kernel.cur_seq = u32::MAX;
                        match self.kernel.with_scratch(|k| k.check_inductive(raw_json)) {
                            Ok(()) => {
                                let delta =
                                    VerifiedEnvDelta::capture(&self.kernel, all_names, before);
                                checked_decls += 1;
                                entries.push(VerifiedDeclEntry {
                                    primary_name: primary,
                                    kind: VerifiedKind::Inductive,
                                    sig_hash: comp.sig_hash,
                                    body_hash: comp.body_hash,
                                    exposed_hash: comp.exposed_hash,
                                    seq,
                                    all_names: all_names.clone(),
                                    item_sigs: comp.item_sigs.clone(),
                                    direct_deps: merge_deps(
                                        &comp.direct_sig_deps,
                                        &comp.direct_body_deps,
                                    ),
                                    env_delta: delta,
                                });
                            }
                            Err(e) if e.is_reject() => {
                                earliest_p1_reject = Some((seq, e));
                                break;
                            }
                            Err(e) => {
                                if earliest_p1_decline.is_none() {
                                    earliest_p1_decline = Some((seq, e));
                                }
                            }
                        }
                        self.kernel.next_seq = seq + 1;
                    }
                }
                ParsedDecl::Quot { name, raw_json, .. } => {
                    if comp.duplicate_or_anon {
                        earliest_p1_reject =
                            Some((seq, Verdict::reject("incorrect or duplicate quotient name")));
                        break;
                    }
                    let reusable = if allow_reuse && !comp.has_invalid_dep {
                        self.active
                            .by_primary
                            .get(name)
                            .map(|&oi| &self.active.ordered_decls[oi])
                            .filter(|old| {
                                old.kind == VerifiedKind::Quot && old.body_hash == comp.body_hash
                            })
                            .cloned()
                    } else {
                        None
                    };
                    if let Some(old) = reusable {
                        if idx >= prefix_already_installed {
                            old.env_delta.apply(&mut self.kernel, seq);
                        }
                        self.kernel.next_seq = seq + 1;
                        skipped_decls += 1;
                        entries.push(VerifiedDeclEntry {
                            primary_name: *name,
                            kind: VerifiedKind::Quot,
                            sig_hash: comp.sig_hash,
                            body_hash: comp.body_hash,
                            exposed_hash: comp.exposed_hash,
                            seq,
                            all_names: vec![*name],
                            item_sigs: comp.item_sigs.clone(),
                            direct_deps: merge_deps(&comp.direct_sig_deps, &comp.direct_body_deps),
                            env_delta: old.env_delta,
                        });
                    } else {
                        touched_env = true;
                        let before = PrimSnapshot::capture(&self.kernel);
                        self.kernel.start_declaration();
                        self.kernel.cur_seq = u32::MAX;
                        match self.kernel.with_scratch(|k| k.check_quotient(raw_json)) {
                            Ok(()) => {
                                let delta =
                                    VerifiedEnvDelta::capture(&self.kernel, &[*name], before);
                                checked_decls += 1;
                                entries.push(VerifiedDeclEntry {
                                    primary_name: *name,
                                    kind: VerifiedKind::Quot,
                                    sig_hash: comp.sig_hash,
                                    body_hash: comp.body_hash,
                                    exposed_hash: comp.exposed_hash,
                                    seq,
                                    all_names: vec![*name],
                                    item_sigs: comp.item_sigs.clone(),
                                    direct_deps: merge_deps(
                                        &comp.direct_sig_deps,
                                        &comp.direct_body_deps,
                                    ),
                                    env_delta: delta,
                                });
                            }
                            Err(e) if e.is_reject() => {
                                earliest_p1_reject = Some((seq, e));
                                break;
                            }
                            Err(e) => {
                                if earliest_p1_decline.is_none() {
                                    earliest_p1_decline = Some((seq, e));
                                }
                            }
                        }
                        self.kernel.next_seq = seq + 1;
                    }
                }
                ParsedDecl::Constant {
                    kind,
                    name,
                    params,
                    params_id,
                    ty,
                    value,
                    hint,
                } => {
                    if comp.duplicate_or_anon {
                        earliest_p1_reject =
                            Some((seq, Verdict::reject("duplicate or anonymous declaration")));
                        break;
                    }
                    let vkind = VerifiedKind::from(*kind);
                    let reusable = if allow_reuse && !comp.has_invalid_dep {
                        self.active
                            .by_primary
                            .get(name)
                            .map(|&oi| &self.active.ordered_decls[oi])
                            .filter(|old| old.kind == vkind && old.body_hash == comp.body_hash)
                            .cloned()
                    } else {
                        None
                    };

                    if let Some(old) = reusable {
                        if idx >= prefix_already_installed {
                            old.env_delta.apply(&mut self.kernel, seq);
                        }
                        self.kernel.next_seq = seq + 1;
                        skipped_decls += 1;
                        entries.push(VerifiedDeclEntry {
                            primary_name: *name,
                            kind: vkind,
                            sig_hash: comp.sig_hash,
                            body_hash: comp.body_hash,
                            exposed_hash: comp.exposed_hash,
                            seq,
                            all_names: vec![*name],
                            item_sigs: comp.item_sigs.clone(),
                            direct_deps: merge_deps(&comp.direct_sig_deps, &comp.direct_body_deps),
                            env_delta: old.env_delta,
                        });
                    } else {
                        if decl.exposes_body() {
                            touched_env = true;
                        }
                        let body = value.unwrap_or(0);
                        let delta = if idx < prefix_already_installed {
                            // Theorem/Opaque body-only edit in hot prefix: Declaration in SharedEnv
                            // already has body=0, exact same ty/params_id/seq!
                            self.active.ordered_decls[idx].env_delta.clone()
                        } else {
                            let before = PrimSnapshot::capture(&self.kernel);
                            let d = Declaration {
                                params_id: *params_id,
                                ty: *ty,
                                body: if *kind == DeclKind::Def { body } else { 0 },
                                height: if *kind == DeclKind::Def {
                                    *hint
                                } else {
                                    HINT_OPAQUE
                                },
                                seq,
                            };
                            self.kernel.shared_mut().decls.insert(*name, d);
                            self.kernel.classify_and_set_sort_class(*name, *ty);
                            if *kind == DeclKind::Def {
                                self.kernel.set_head_class(*name, HC_DEF);
                                if let Err(e) = self.kernel.try_certify_def(*name, seq) {
                                    earliest_p1_reject = Some((seq, e));
                                    break;
                                }
                            }
                            VerifiedEnvDelta::capture(&self.kernel, &[*name], before)
                        };
                        self.kernel.next_seq = seq + 1;

                        let pd = PendingDecl {
                            seq,
                            kind: *kind,
                            name_id: *name,
                            params_start: pending_params.len() as u32,
                            params_len: params.len() as u32,
                            params_id: *params_id,
                            ty: *ty,
                            body,
                        };
                        checked_decls += 1;

                        // If hot caches are kept alive AND this declaration references a missing or
                        // forward constant, check it in isolated scratch so hot caches from later
                        // declarations can never mask an unknown/forward reference!
                        if cache_kept_hot && comp.has_invalid_dep {
                            let ps = params.clone();
                            let res = self.kernel.with_scratch(|k| k.check_pending_decl(pd, &ps));
                            self.kernel.cur_seq = u32::MAX;
                            match res {
                                Ok(()) => {}
                                Err(e) if e.is_reject() => {
                                    earliest_p1_reject = Some((seq, e));
                                    break;
                                }
                                Err(e) => {
                                    if earliest_p1_decline.is_none() {
                                        earliest_p1_decline = Some((seq, e));
                                    }
                                }
                            }
                        } else {
                            pending_params.extend_from_slice(params);
                            pending.push(pd);
                        }

                        entries.push(VerifiedDeclEntry {
                            primary_name: *name,
                            kind: vkind,
                            sig_hash: comp.sig_hash,
                            body_hash: comp.body_hash,
                            exposed_hash: comp.exposed_hash,
                            seq,
                            all_names: vec![*name],
                            item_sigs: comp.item_sigs.clone(),
                            direct_deps: merge_deps(&comp.direct_sig_deps, &comp.direct_body_deps),
                            env_delta: delta,
                        });
                    }
                }
            }
        }

        // Phase 2: check all ready declarations (with seq < earliest_p1_reject) grouped by
        // namespace in parallel, preserving exact deterministic file-order first-error reporting.
        let p2_res = if !pending.is_empty() {
            self.kernel
                .check_decls_parallel_by_namespace(pending, pending_params, cache_kept_hot)
        } else {
            Ok(())
        };

        // Combine Phase 1 & Phase 2 verdicts deterministically:
        // All `pending` decls have `seq < earliest_p1_reject.seq` because Phase 1 stopped on
        // `earliest_p1_reject`. Thus any Phase 2 `Reject` is strictly earlier in file order.
        match p2_res {
            Err(e) if e.is_reject() => return Err((e, touched_env)),
            Err(e) => {
                if let Some((_, rej)) = earliest_p1_reject {
                    return Err((rej, touched_env));
                }
                if let Some((_, dec)) = earliest_p1_decline {
                    return Err((dec, touched_env));
                }
                return Err((e, touched_env));
            }
            Ok(()) => {}
        }
        if let Some((_, rej)) = earliest_p1_reject {
            return Err((rej, touched_env));
        }
        if let Some((_, dec)) = earliest_p1_decline {
            return Err((dec, touched_env));
        }

        Ok((entries, checked_decls, skipped_decls))
    }

    fn build_report(&self, stats: IncStats) -> CheckReport {
        let (verified_sigs, transitive_axioms) = self.verified_report();
        CheckReport {
            verdict: Ok(()),
            verified_sigs,
            transitive_axioms,
            stats,
        }
    }
}

fn snapshots_same_env(a: &SnapshotState, b: &SnapshotState) -> bool {
    if a.ordered_decls.len() != b.ordered_decls.len() {
        return false;
    }
    a.ordered_decls
        .iter()
        .zip(b.ordered_decls.iter())
        .all(|(x, y)| {
            x.primary_name == y.primary_name && x.kind == y.kind && x.exposed_hash == y.exposed_hash
        })
}

pub(crate) fn merge_deps(
    sig: &[crate::ast::NameId],
    body: &[crate::ast::NameId],
) -> Vec<crate::ast::NameId> {
    let mut out = Vec::with_capacity(sig.len() + body.len());
    out.extend_from_slice(sig);
    out.extend_from_slice(body);
    out.sort_unstable();
    out.dedup();
    out
}
