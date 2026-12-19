//! Rank 1 — Anti-Cheat Axiom Auditing & Dependency Witness Chains (outside the TCB).
//!
//! Classifies every axiom in a verified environment into:
//! - `Standard`: `propext`, `Quot.sound`, `Classical.choice`
//! - `Cheat`: `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`
//! - `Custom`: any other user-declared axiom
//!
//! Computes exact BFS shortest dependency witness chains (`decl -> ... -> axiom`) from every
//! non-axiom declaration that transitively depends on a `Cheat` or `Custom` axiom.

use crate::ast::NameId;
use crate::env::Kernel;
use crate::error::KResult;
use crate::inc::deps::{
    compute_topo_hashes, compute_transitive_axioms, parse_declarations, CanonicalHasher,
};
use crate::inc::snapshot::VerifiedKind;
use crate::inc::IncrementalSession;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// Classification of an axiom for anti-cheat auditing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AxiomCategory {
    Standard,
    Cheat,
    Custom,
}

impl AxiomCategory {
    pub fn as_str(self) -> &'static str {
        match self {
            AxiomCategory::Standard => "standard",
            AxiomCategory::Cheat => "cheat",
            AxiomCategory::Custom => "custom",
        }
    }
}

/// Classify a Lean 4 axiom name into `Standard`, `Cheat`, or `Custom`.
pub fn classify_axiom(name: &str) -> AxiomCategory {
    match name {
        "propext" | "Quot.sound" | "Classical.choice" => AxiomCategory::Standard,
        "sorryAx" | "Lean.ofReduceBool" | "Lean.trustCompiler" => AxiomCategory::Cheat,
        _ => AxiomCategory::Custom,
    }
}

/// Structured anti-cheat axiom audit report.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AxiomAuditReport {
    pub total_decls: usize,
    pub axioms: BTreeMap<String, AxiomCategory>,
    pub standard_axioms: BTreeSet<String>,
    pub cheat_axioms: BTreeSet<String>,
    pub custom_axioms: BTreeSet<String>,
    /// For each non-axiom declaration that transitively depends on at least one `Cheat` or
    /// `Custom` axiom, a BFS-shortest dependency witness chain `[decl, ..., offending_axiom]`.
    pub flagged_decls: BTreeMap<String, Vec<String>>,
    /// True iff no `Cheat` axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) exist.
    pub clean_from_cheats: bool,
    /// True iff no `Cheat` AND no `Custom` axioms exist (only `Standard` axioms allowed).
    pub strict_clean: bool,
}

/// Escape a string for JSON output (zero external crates).
pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl AxiomAuditReport {
    /// Human-readable audit summary for CLI `--audit`.
    pub fn format_human(&self) -> String {
        let mut s = String::new();
        use std::fmt::Write;
        let _ = writeln!(
            s,
            "axiom-audit: decls={} axioms={} standard={} cheat={} custom={} clean_from_cheats={} strict_clean={}",
            self.total_decls,
            self.axioms.len(),
            self.standard_axioms.len(),
            self.cheat_axioms.len(),
            self.custom_axioms.len(),
            self.clean_from_cheats,
            self.strict_clean,
        );
        if !self.cheat_axioms.is_empty() {
            let list: Vec<&str> = self.cheat_axioms.iter().map(|x| x.as_str()).collect();
            let _ = writeln!(s, "  cheat_axioms: {}", list.join(", "));
        }
        if !self.custom_axioms.is_empty() {
            let list: Vec<&str> = self.custom_axioms.iter().map(|x| x.as_str()).collect();
            let _ = writeln!(s, "  custom_axioms: {}", list.join(", "));
        }
        if !self.standard_axioms.is_empty() {
            let list: Vec<&str> = self.standard_axioms.iter().map(|x| x.as_str()).collect();
            let _ = writeln!(s, "  standard_axioms: {}", list.join(", "));
        }
        for (decl, chain) in &self.flagged_decls {
            let _ = writeln!(s, "  witness[{decl}]: {}", chain.join(" -> "));
        }
        s
    }

    /// Machine-readable JSON serialization for CLI `--audit-json` and `hyperlean-rpc`.
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(256);
        use std::fmt::Write;
        let _ = write!(
            out,
            "{{\"total_decls\":{},\"clean_from_cheats\":{},\"strict_clean\":{},",
            self.total_decls, self.clean_from_cheats, self.strict_clean
        );
        out.push_str("\"standard_axioms\":[");
        for (i, a) in self.standard_axioms.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&json_escape(a));
        }
        out.push_str("],\"cheat_axioms\":[");
        for (i, a) in self.cheat_axioms.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&json_escape(a));
        }
        out.push_str("],\"custom_axioms\":[");
        for (i, a) in self.custom_axioms.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&json_escape(a));
        }
        out.push_str("],\"flagged_decls\":{");
        for (i, (decl, chain)) in self.flagged_decls.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&json_escape(decl));
            out.push_str(":[");
            for (j, step) in chain.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str(&json_escape(step));
            }
            out.push(']');
        }
        out.push_str("}}");
        out
    }
}

/// Compute BFS shortest witness chain from `start` to any target node in `targets` using `adj`.
fn bfs_witness(
    start: NameId,
    targets: &BTreeSet<NameId>,
    adj: &HashMap<NameId, Vec<NameId>>,
) -> Option<Vec<NameId>> {
    if targets.contains(&start) {
        return Some(vec![start]);
    }
    let mut visited: HashMap<NameId, NameId> = HashMap::new();
    let mut queue: VecDeque<NameId> = VecDeque::new();
    visited.insert(start, 0);
    queue.push_back(start);
    while let Some(cur) = queue.pop_front() {
        let Some(neighbors) = adj.get(&cur) else {
            continue;
        };
        for &next in neighbors {
            if visited.contains_key(&next) {
                continue;
            }
            visited.insert(next, cur);
            if targets.contains(&next) {
                let mut chain = vec![next];
                let mut p = cur;
                while p != 0 {
                    chain.push(p);
                    p = visited[&p];
                }
                chain.reverse();
                return Some(chain);
            }
            queue.push_back(next);
        }
    }
    None
}

impl IncrementalSession {
    /// Run anti-cheat axiom auditing over the active verified snapshot.
    pub fn audit_axioms(&self) -> AxiomAuditReport {
        let mut report = AxiomAuditReport {
            total_decls: self.active.ordered_decls.len(),
            ..Default::default()
        };
        let mut adj: HashMap<NameId, Vec<NameId>> =
            HashMap::with_capacity(self.active.ordered_decls.len());
        let mut offending_ids: BTreeSet<NameId> = BTreeSet::new();
        let mut non_axiom_items: Vec<NameId> = Vec::new();

        for entry in &self.active.ordered_decls {
            for &nid in &entry.all_names {
                adj.insert(nid, entry.direct_deps.clone());
            }
            if entry.kind == VerifiedKind::Axiom {
                let name = self.kernel.names.format_name(entry.primary_name);
                let cat = classify_axiom(&name);
                report.axioms.insert(name.clone(), cat);
                match cat {
                    AxiomCategory::Standard => {
                        report.standard_axioms.insert(name);
                    }
                    AxiomCategory::Cheat => {
                        report.cheat_axioms.insert(name);
                        offending_ids.insert(entry.primary_name);
                    }
                    AxiomCategory::Custom => {
                        report.custom_axioms.insert(name);
                        offending_ids.insert(entry.primary_name);
                    }
                }
            } else {
                for &(nid, _) in &entry.item_sigs {
                    non_axiom_items.push(nid);
                }
            }
        }

        if !offending_ids.is_empty() {
            for nid in non_axiom_items {
                let has_offending = self
                    .active
                    .transitive_axioms
                    .get(&nid)
                    .is_some_and(|axs| axs.iter().any(|a| offending_ids.contains(a)));
                if !has_offending {
                    continue;
                }
                let chain_ids = bfs_witness(nid, &offending_ids, &adj).unwrap_or_else(|| {
                    let first_ax = self.active.transitive_axioms[&nid]
                        .iter()
                        .copied()
                        .find(|a| offending_ids.contains(a))
                        .unwrap_or(nid);
                    vec![nid, first_ax]
                });
                let decl_name = self.kernel.names.format_name(nid);
                let chain_strs = chain_ids
                    .into_iter()
                    .map(|id| self.kernel.names.format_name(id))
                    .collect();
                report.flagged_decls.insert(decl_name, chain_strs);
            }
        }

        report.clean_from_cheats = report.cheat_axioms.is_empty();
        report.strict_clean = report.cheat_axioms.is_empty() && report.custom_axioms.is_empty();
        report
    }
}

/// Verify an NDJSON export using the Cold Batch Core (`Kernel`) and, if accepted, produce an
/// anti-cheat [`AxiomAuditReport`] outside the TCB.
pub fn audit_ndjson(ndjson: &[u8], threads: usize) -> KResult<AxiomAuditReport> {
    let mut cold = Kernel::new(threads);
    cold.check_bytes(ndjson)?;

    let mut ca = Kernel::new_content_addressed(1);
    let decls = parse_declarations(&mut ca, ndjson, true)?;
    let mut hasher = CanonicalHasher::new();
    let computed = compute_topo_hashes(&ca, &mut hasher, None, None, &decls);
    let ax_map = compute_transitive_axioms(None, &decls, &computed);

    let mut report = AxiomAuditReport {
        total_decls: decls.len(),
        ..Default::default()
    };
    let mut adj: HashMap<NameId, Vec<NameId>> = HashMap::with_capacity(decls.len());
    let mut offending_ids: BTreeSet<NameId> = BTreeSet::new();
    let mut non_axiom_items: Vec<NameId> = Vec::new();

    for (decl, comp) in decls.iter().zip(computed.iter()) {
        let deps = crate::inc::merge_deps(&comp.direct_sig_deps, &comp.direct_body_deps);
        for &(nid, _) in &comp.item_sigs {
            adj.insert(nid, deps.clone());
        }
        if decl.is_axiom() {
            let primary = decl.primary_name();
            let name = ca.names.format_name(primary);
            let cat = classify_axiom(&name);
            report.axioms.insert(name.clone(), cat);
            match cat {
                AxiomCategory::Standard => {
                    report.standard_axioms.insert(name);
                }
                AxiomCategory::Cheat => {
                    report.cheat_axioms.insert(name);
                    offending_ids.insert(primary);
                }
                AxiomCategory::Custom => {
                    report.custom_axioms.insert(name);
                    offending_ids.insert(primary);
                }
            }
        } else {
            for &(nid, _) in &comp.item_sigs {
                non_axiom_items.push(nid);
            }
        }
    }

    if !offending_ids.is_empty() {
        for nid in non_axiom_items {
            let has_offending = ax_map
                .get(&nid)
                .is_some_and(|axs| axs.iter().any(|a| offending_ids.contains(a)));
            if !has_offending {
                continue;
            }
            let chain_ids = bfs_witness(nid, &offending_ids, &adj).unwrap_or_else(|| {
                let first_ax = ax_map[&nid]
                    .iter()
                    .copied()
                    .find(|a| offending_ids.contains(a))
                    .unwrap_or(nid);
                vec![nid, first_ax]
            });
            let decl_name = ca.names.format_name(nid);
            let chain_strs = chain_ids
                .into_iter()
                .map(|id| ca.names.format_name(id))
                .collect();
            report.flagged_decls.insert(decl_name, chain_strs);
        }
    }

    report.clean_from_cheats = report.cheat_axioms.is_empty();
    report.strict_clean = report.cheat_axioms.is_empty() && report.custom_axioms.is_empty();
    Ok(report)
}
