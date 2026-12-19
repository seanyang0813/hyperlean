//! Rank 9 — Fast Premise Retrieval & Symbol Indexing (outside the TCB).
//!
//! Provides deterministic symbol search (`search_symbols`) and full declaration metadata lookup
//! (`decl_info`: canonical hashes, direct/reverse dependencies, transitive axioms, cheat-clean flag)
//! over an active `IncrementalSession`.

use crate::inc::audit::{classify_axiom, json_escape, AxiomCategory};
use crate::inc::hash::Hash256;
use crate::inc::snapshot::VerifiedKind;
use crate::inc::IncrementalSession;

/// Format a 256-bit BLAKE3 hash as lowercase hex.
pub fn hex_hash(h: &Hash256) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &b in h {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

/// Convert `VerifiedKind` to a canonical lowercase string tag.
pub fn kind_str(k: VerifiedKind) -> &'static str {
    match k {
        VerifiedKind::Def => "def",
        VerifiedKind::Thm => "thm",
        VerifiedKind::Opaque => "opaque",
        VerifiedKind::Axiom => "axiom",
        VerifiedKind::Inductive => "inductive",
        VerifiedKind::Quot => "quot",
    }
}

/// Parse a lowercase kind filter string into `VerifiedKind`.
pub fn parse_kind_str(s: &str) -> Option<VerifiedKind> {
    match s {
        "def" => Some(VerifiedKind::Def),
        "thm" | "theorem" => Some(VerifiedKind::Thm),
        "opaque" => Some(VerifiedKind::Opaque),
        "axiom" => Some(VerifiedKind::Axiom),
        "inductive" => Some(VerifiedKind::Inductive),
        "quot" => Some(VerifiedKind::Quot),
        _ => None,
    }
}

/// Compact search hit returned by [`IncrementalSession::search_symbols`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSummary {
    pub name: String,
    pub kind: VerifiedKind,
    pub seq: u32,
    pub sig_hash: String,
    pub cheat_clean: bool,
}

impl SymbolSummary {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"name\":{},\"kind\":{},\"seq\":{},\"sig_hash\":{},\"cheat_clean\":{}}}",
            json_escape(&self.name),
            json_escape(kind_str(self.kind)),
            self.seq,
            json_escape(&self.sig_hash),
            self.cheat_clean,
        )
    }
}

/// Detailed declaration metadata returned by [`IncrementalSession::decl_info`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclInfo {
    pub name: String,
    pub kind: VerifiedKind,
    pub seq: u32,
    pub sig_hash: String,
    pub body_hash: String,
    pub exposed_hash: String,
    pub direct_deps: Vec<String>,
    pub reverse_deps: Vec<String>,
    pub transitive_axioms: Vec<String>,
    pub cheat_clean: bool,
}

impl DeclInfo {
    pub fn to_json(&self) -> String {
        let fmt_arr = |items: &[String]| -> String {
            let mut s = String::from("[");
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    s.push(',');
                }
                s.push_str(&json_escape(item));
            }
            s.push(']');
            s
        };
        format!(
            "{{\"name\":{},\"kind\":{},\"seq\":{},\"sig_hash\":{},\"body_hash\":{},\"exposed_hash\":{},\"direct_deps\":{},\"reverse_deps\":{},\"transitive_axioms\":{},\"cheat_clean\":{}}}",
            json_escape(&self.name),
            json_escape(kind_str(self.kind)),
            self.seq,
            json_escape(&self.sig_hash),
            json_escape(&self.body_hash),
            json_escape(&self.exposed_hash),
            fmt_arr(&self.direct_deps),
            fmt_arr(&self.reverse_deps),
            fmt_arr(&self.transitive_axioms),
            self.cheat_clean,
        )
    }
}

/// Rank a case-insensitive match of `query_lower` against `name_lower`:
/// `0` = exact match, `1` = prefix match, `2` = dot-segment match, `3` = substring match.
fn match_rank(name_lower: &str, query_lower: &str) -> Option<u8> {
    if query_lower.is_empty() {
        return Some(3);
    }
    if name_lower == query_lower {
        return Some(0);
    }
    if name_lower.starts_with(query_lower) {
        return Some(1);
    }
    if name_lower
        .split('.')
        .any(|seg| seg.starts_with(query_lower))
    {
        return Some(2);
    }
    if name_lower.contains(query_lower) {
        return Some(3);
    }
    None
}

impl IncrementalSession {
    fn is_nid_cheat_clean(&self, nid: u32) -> bool {
        let Some(axs) = self.active.transitive_axioms.get(&nid) else {
            return true;
        };
        !axs.iter()
            .any(|&aid| classify_axiom(&self.kernel.names.format_name(aid)) == AxiomCategory::Cheat)
    }

    /// Search verified declarations in the active snapshot by case-insensitive query string,
    /// optional `kind` filter, and `clean_only` (exclude declarations depending on cheat axioms).
    /// Results are ranked deterministically: exact > prefix > segment > substring, then by name.
    pub fn search_symbols(
        &self,
        query: &str,
        kind: Option<VerifiedKind>,
        clean_only: bool,
        limit: usize,
    ) -> Vec<SymbolSummary> {
        let q = query.to_ascii_lowercase();
        let mut scored: Vec<(u8, SymbolSummary)> = Vec::new();
        for entry in &self.active.ordered_decls {
            if let Some(k) = kind {
                if entry.kind != k {
                    continue;
                }
            }
            for &(nid, sig_h) in &entry.item_sigs {
                let name = self.kernel.names.format_name(nid);
                let name_lower = name.to_ascii_lowercase();
                let Some(rank) = match_rank(&name_lower, &q) else {
                    continue;
                };
                let cheat_clean = self.is_nid_cheat_clean(nid);
                if clean_only && !cheat_clean {
                    continue;
                }
                scored.push((
                    rank,
                    SymbolSummary {
                        name,
                        kind: entry.kind,
                        seq: entry.seq,
                        sig_hash: hex_hash(&sig_h),
                        cheat_clean,
                    },
                ));
            }
        }
        scored.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.name.cmp(&b.1.name)));
        if limit > 0 && scored.len() > limit {
            scored.truncate(limit);
        }
        scored.into_iter().map(|(_, s)| s).collect()
    }

    /// Look up full metadata (hashes, direct/reverse dependencies, transitive axioms, cheat-clean
    /// status) for a verified symbol by its dotted Lean name.
    pub fn decl_info(&self, name: &str) -> Option<DeclInfo> {
        let mut target_nid = None;
        let mut target_entry = None;
        let mut target_sig_hash = [0u8; 32];
        for entry in &self.active.ordered_decls {
            for &(nid, sig_h) in &entry.item_sigs {
                if self.kernel.names.format_name(nid) == name {
                    target_nid = Some(nid);
                    target_entry = Some(entry);
                    target_sig_hash = sig_h;
                    break;
                }
            }
            if target_nid.is_some() {
                break;
            }
        }
        let nid = target_nid?;
        let entry = target_entry?;

        let mut direct_deps: Vec<String> = entry
            .direct_deps
            .iter()
            .map(|&d| self.kernel.names.format_name(d))
            .collect();
        direct_deps.sort();
        direct_deps.dedup();

        let mut reverse_deps: Vec<String> = Vec::new();
        for other in &self.active.ordered_decls {
            if other.direct_deps.contains(&nid) {
                for &(onid, _) in &other.item_sigs {
                    if onid != nid {
                        reverse_deps.push(self.kernel.names.format_name(onid));
                    }
                }
            }
        }
        reverse_deps.sort();
        reverse_deps.dedup();

        let mut transitive_axioms: Vec<String> = self
            .active
            .transitive_axioms
            .get(&nid)
            .map(|set| {
                set.iter()
                    .map(|&aid| self.kernel.names.format_name(aid))
                    .collect()
            })
            .unwrap_or_default();
        transitive_axioms.sort();

        let cheat_clean = !transitive_axioms
            .iter()
            .any(|a| classify_axiom(a) == AxiomCategory::Cheat);

        Some(DeclInfo {
            name: name.to_string(),
            kind: entry.kind,
            seq: entry.seq,
            sig_hash: hex_hash(&target_sig_hash),
            body_hash: hex_hash(&entry.body_hash),
            exposed_hash: hex_hash(&entry.exposed_hash),
            direct_deps,
            reverse_deps,
            transitive_axioms,
            cheat_clean,
        })
    }
}
