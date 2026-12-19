//! Snapshot management and kernel-derived environment delta persistence for the
//! Persistent Incremental Layer (`ForkSnapshot`, `DropSnapshot`, `switch_snapshot`, rollback).

use crate::ast::{CtorMeta, Declaration, DenseIdMap, FamilyMeta, NameId, RecInfo, StructInfo};
use crate::decl::DeclKind;
use crate::env::{Kernel, NatOp};
use crate::inc::hash::Hash256;
use std::collections::{BTreeSet, HashMap, HashSet};

/// Opaque handle to a forked incremental verification snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SnapshotId(pub u64);

/// Kind tag for a verified declaration block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifiedKind {
    Def,
    Thm,
    Opaque,
    Axiom,
    Inductive,
    Quot,
}

impl From<DeclKind> for VerifiedKind {
    fn from(k: DeclKind) -> Self {
        match k {
            DeclKind::Def => VerifiedKind::Def,
            DeclKind::Thm => VerifiedKind::Thm,
            DeclKind::Opaque => VerifiedKind::Opaque,
            DeclKind::Axiom => VerifiedKind::Axiom,
        }
    }
}

/// Kernel-derived environment registrations produced when a declaration block is certified by the
/// TCB. Re-applied verbatim (with updated `seq`) when a verified declaration is skipped on
/// `ReloadDiff` or when switching/rolling back snapshots.
#[derive(Clone, Debug, Default)]
pub struct VerifiedEnvDelta {
    pub decls: Vec<(NameId, Declaration, u8, u8)>,
    pub recursors: Vec<(NameId, RecInfo)>,
    pub structures: Vec<(NameId, StructInfo)>,
    pub constructors: Vec<(NameId, CtorMeta)>,
    pub families: Vec<(NameId, FamilyMeta)>,
    pub cert_nat: Option<(NameId, NameId, NameId)>,
    pub cert_bool: Option<(NameId, NameId, NameId)>,
    pub cert_string: Option<NameId>,
    pub cert_byte_array: Option<NameId>,
    pub cert_dec: Option<(NameId, NameId)>,
    pub cert_quot: Option<(u8, NameId)>,
    pub cert_nat_op: Option<(NameId, NatOp)>,
    pub cert_ite: Option<NameId>,
}

/// Snapshot of kernel primitive handles prior to running `check_inductive` / `check_quotient`
/// so we can record exactly which primitives were certified by that block.
#[derive(Clone, Copy, Default)]
pub struct PrimSnapshot {
    pub nat_ty: u32,
    pub bool_ty: u32,
    pub string_ty: u32,
    pub byte_array_ty: u32,
    pub dec_is_true: u32,
    pub quot_ty: u32,
    pub quot_mk: u32,
    pub quot_lift: u32,
    pub quot_ind: u32,
    pub ite_const: u32,
}

impl PrimSnapshot {
    pub fn capture(k: &Kernel) -> Self {
        Self {
            nat_ty: k.nat_ty,
            bool_ty: k.bool_ty,
            string_ty: k.string_ty,
            byte_array_ty: k.byte_array_ty,
            dec_is_true: k.dec_is_true,
            quot_ty: k.quot_ty,
            quot_mk: k.quot_mk,
            quot_lift: k.quot_lift,
            quot_ind: k.quot_ind,
            ite_const: k.ite_const,
        }
    }
}

impl VerifiedEnvDelta {
    /// Capture everything registered into `k.shared` for `names` since `before`.
    pub fn capture(k: &Kernel, names: &[NameId], before: PrimSnapshot) -> Self {
        let mut delta = Self::default();
        for &nid in names {
            if let Some(&d) = k.decls.get(nid) {
                delta
                    .decls
                    .push((nid, d, k.head_class(nid), k.sort_class(nid)));
            }
            if let Some(r) = k.recursors.get(nid) {
                delta.recursors.push((nid, r.clone()));
            }
            if let Some(&s) = k.structures.get(nid) {
                delta.structures.push((nid, s));
            }
            if let Some(&c) = k.constructors.get(nid) {
                delta.constructors.push((nid, c));
            }
            if let Some(f) = k.families.get(nid) {
                delta.families.push((nid, f.clone()));
            }
            if let Some(&op) = k.native_nat_ops.get(nid) {
                delta.cert_nat_op = Some((nid, op));
            }
        }
        if before.nat_ty == 0 && k.nat_ty != 0 {
            delta.cert_nat = Some((k.nat_ty, k.nat_zero, k.nat_succ));
        }
        if before.bool_ty == 0 && k.bool_ty != 0 {
            delta.cert_bool = Some((k.bool_ty, k.bool_false, k.bool_true));
        }
        if before.string_ty == 0 && k.string_ty != 0 {
            delta.cert_string = Some(k.string_ty);
        }
        if before.byte_array_ty == 0 && k.byte_array_ty != 0 {
            delta.cert_byte_array = Some(k.byte_array_ty);
        }
        if before.dec_is_true == 0 && k.dec_is_true != 0 {
            delta.cert_dec = Some((k.dec_is_true, k.dec_is_false));
        }
        if before.quot_ty == 0 && k.quot_ty != 0 {
            delta.cert_quot = Some((0, k.quot_ty));
        } else if before.quot_mk == 0 && k.quot_mk != 0 {
            delta.cert_quot = Some((1, k.quot_mk));
        } else if before.quot_lift == 0 && k.quot_lift != 0 {
            delta.cert_quot = Some((2, k.quot_lift));
        } else if before.quot_ind == 0 && k.quot_ind != 0 {
            delta.cert_quot = Some((3, k.quot_ind));
        }
        if before.ite_const == 0 && k.ite_const != 0 {
            delta.cert_ite = Some(k.ite_const);
        }
        delta
    }

    /// Re-install this verified declaration's kernel metadata into `k.shared` at sequence `seq`.
    pub fn apply(&self, k: &mut Kernel, seq: u32) {
        for &(nid, mut d, hc, sc) in &self.decls {
            d.seq = seq;
            k.shared_mut().decls.insert(nid, d);
            k.set_head_class(nid, hc);
            if sc != crate::env::SC_UNKNOWN {
                k.set_sort_class(nid, sc);
            }
        }
        let sh = k.shared_mut();
        for (nid, r) in &self.recursors {
            sh.recursors.insert(*nid, r.clone());
        }
        for &(nid, s) in &self.structures {
            sh.structures.insert(nid, s);
        }
        for &(nid, c) in &self.constructors {
            sh.constructors.insert(nid, c);
        }
        for (nid, f) in &self.families {
            sh.families.insert(*nid, f.clone());
        }
        if let Some((nty, nz, ns)) = self.cert_nat {
            sh.nat_ty = nty;
            sh.nat_seq = seq;
            sh.nat_zero = nz;
            sh.nat_succ = ns;
        }
        if let Some((bty, bf, bt)) = self.cert_bool {
            sh.bool_ty = bty;
            sh.bool_false = bf;
            sh.bool_true = bt;
        }
        if let Some(sty) = self.cert_string {
            sh.string_ty = sty;
            sh.string_seq = seq;
        }
        if let Some(bty) = self.cert_byte_array {
            sh.byte_array_ty = bty;
            sh.byte_array_seq = seq;
        }
        if let Some((dt, df)) = self.cert_dec {
            sh.dec_is_true = dt;
            sh.dec_is_false = df;
        }
        if let Some((kind, qid)) = self.cert_quot {
            match kind {
                0 => sh.quot_ty = qid,
                1 => sh.quot_mk = qid,
                2 => sh.quot_lift = qid,
                3 => sh.quot_ind = qid,
                _ => {}
            }
        }
        if let Some((nid, op)) = self.cert_nat_op {
            sh.native_nat_ops.insert(nid, op);
        }
        if let Some(nid) = self.cert_ite {
            sh.ite_const = nid;
            sh.ite_seq = seq;
        }
    }
}

/// Verified state for one declaration block in a snapshot.
#[derive(Clone, Debug)]
pub struct VerifiedDeclEntry {
    pub primary_name: NameId,
    pub kind: VerifiedKind,
    pub sig_hash: Hash256,
    pub body_hash: Hash256,
    pub exposed_hash: Hash256,
    pub seq: u32,
    pub all_names: Vec<NameId>,
    pub item_sigs: Vec<(NameId, Hash256)>,
    pub direct_deps: Vec<NameId>,
    pub env_delta: VerifiedEnvDelta,
}

/// Saved per-stream `lean4export` ID mapping state so `CheckAppend` and `ForkSnapshot` can resume
/// appending directly to an open export stream without re-reading the prefix.
#[derive(Clone)]
pub struct ExportMapsSnapshot {
    pub name_ids: DenseIdMap,
    pub exp_names: Vec<u32>,
    pub level_ids: DenseIdMap,
    pub exp_levels: Vec<u32>,
    pub term_ids: DenseIdMap,
    pub exp_terms: Vec<u32>,
    pub next_seq: u32,
    pub has_header: bool,
}

impl ExportMapsSnapshot {
    pub fn empty() -> Self {
        let mut name_ids = DenseIdMap::new();
        name_ids.register(0, 0);
        let mut level_ids = DenseIdMap::new();
        level_ids.register(0, 0);
        Self {
            name_ids,
            exp_names: vec![0],
            level_ids,
            exp_levels: vec![0],
            term_ids: DenseIdMap::new(),
            exp_terms: Vec::new(),
            next_seq: 1,
            has_header: false,
        }
    }

    pub fn capture(k: &Kernel, has_header: bool) -> Self {
        Self {
            name_ids: k.name_ids.clone(),
            exp_names: k.exp_names.clone(),
            level_ids: k.level_ids.clone(),
            exp_levels: k.exp_levels.clone(),
            term_ids: k.term_ids.clone(),
            exp_terms: k.exp_terms.clone(),
            next_seq: k.next_seq,
            has_header,
        }
    }

    pub fn restore(&self, k: &mut Kernel) {
        k.name_ids = self.name_ids.clone();
        k.exp_names = self.exp_names.clone();
        k.level_ids = self.level_ids.clone();
        k.exp_levels = self.exp_levels.clone();
        k.term_ids = self.term_ids.clone();
        k.exp_terms = self.exp_terms.clone();
        k.next_seq = self.next_seq;
    }
}

/// Committed verification snapshot (lightweight cloneable state; shares immutable slabs).
#[derive(Clone)]
pub struct SnapshotState {
    pub ordered_decls: Vec<VerifiedDeclEntry>,
    pub by_primary: HashMap<NameId, usize>,
    pub exposed_map: HashMap<NameId, Hash256>,
    pub taken: HashSet<NameId>,
    pub transitive_axioms: HashMap<NameId, BTreeSet<NameId>>,
    pub export_maps: ExportMapsSnapshot,
    pub env_epoch: u32,
}

impl SnapshotState {
    pub fn empty(env_epoch: u32) -> Self {
        Self {
            ordered_decls: Vec::new(),
            by_primary: HashMap::new(),
            exposed_map: HashMap::new(),
            taken: HashSet::new(),
            transitive_axioms: HashMap::new(),
            export_maps: ExportMapsSnapshot::empty(),
            env_epoch,
        }
    }

    /// Re-install all verified declarations from this snapshot into `k.shared` and restore
    /// its export maps.
    pub fn install_into(&self, k: &mut Kernel) {
        k.shared_mut().clear_declarations();
        for entry in &self.ordered_decls {
            entry.env_delta.apply(k, entry.seq);
        }
        self.export_maps.restore(k);
        k.cur_seq = u32::MAX;
        k.deferred_decline = None;
        k.deferred_decline_seq = u32::MAX;
    }
}
