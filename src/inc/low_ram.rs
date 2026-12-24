//! Streaming Low-RAM Target-Cone Slicer (`--only`, `--slice-out`) & Bounded-RAM Partitioned
//! Whole-File Verifier (`--low-ram`, `--mem-budget-mb`, `--partition-decls`).
//!
//! Designed for low-RAM machines verifying large Lean 4 NDJSON exports (e.g. `Init`, `Std`,
//! `Mathlib`) without holding the entire file or full AST/value heap in RAM simultaneously:
//! 1. **Pass 1 (`ScanIndex::scan_file`)**: Streams line-by-line via `BufReader<File>`, recording
//!    compact line-index & dependency metadata (~25–45 MB for a 332 MB `init.ndjson` export).
//! 2. **Target-Cone Slicing (`slice_target_cone`, `verify_only_targets`)**: Computes the exact
//!    transitive declaration/expression/level/name cone for `--only <NAME>` targets and streams
//!    out a standalone valid NDJSON slice (optionally saved via `--slice-out <FILE>`) for
//!    verification in a small fresh `Kernel`.
//! 3. **Partitioned Whole-File Verification (`verify_low_ram`)**: Exploits Lean's theorem opacity
//!    to verify declarations in consecutive topological waves `W_0, W_1, ...`. Already-verified
//!    upstream `Thm`/`Opaque` declarations needed by later waves are stubbed as `axiom`s (evicting
//!    their proof bodies and all proof-only `ie` expressions from RAM), unrelated upstream `Def`s
//!    are omitted, already-verified upstream `Def`/`Axiom`s are installed without re-checking, and
//!    each wave's `Kernel` + slice buffer are dropped immediately before starting the next wave.

use crate::env::Kernel;
use crate::error::{KResult, Verdict};
use crate::inc::disk_cache::{check_with_optional_cache_and_skips, DiskCache};
use crate::json::parse_json;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;

const DENSE_LIMIT: usize = 4_000_000;

/// Dense-with-sparse-fallback table indexed by raw `lean4export` `u32` IDs.
struct IdTable<T> {
    dense: Vec<Option<T>>,
    sparse: HashMap<u32, T>,
}

impl<T> IdTable<T> {
    fn new() -> Self {
        Self {
            dense: Vec::new(),
            sparse: HashMap::new(),
        }
    }

    #[inline]
    fn insert(&mut self, id: u32, val: T) {
        let idx = id as usize;
        if idx < DENSE_LIMIT {
            if idx >= self.dense.len() {
                self.dense.resize_with(idx + 1, || None);
            }
            self.dense[idx] = Some(val);
        } else {
            self.sparse.insert(id, val);
        }
    }

    #[inline]
    fn get(&self, id: u32) -> Option<&T> {
        let idx = id as usize;
        if idx < self.dense.len() {
            self.dense[idx].as_ref()
        } else if idx >= DENSE_LIMIT {
            self.sparse.get(&id)
        } else {
            None
        }
    }
}

/// Compact visited-ID set matching `IdTable` (1 byte per dense ID + sparse fallback).
struct IdSet {
    dense: Vec<bool>,
    sparse: HashSet<u32>,
}

impl IdSet {
    fn with_dense_len(len: usize) -> Self {
        Self {
            dense: vec![false; len],
            sparse: HashSet::new(),
        }
    }

    #[inline]
    fn insert(&mut self, id: u32) -> bool {
        let idx = id as usize;
        if idx < self.dense.len() {
            if self.dense[idx] {
                false
            } else {
                self.dense[idx] = true;
                true
            }
        } else {
            self.sparse.insert(id)
        }
    }
}

#[derive(Clone, Copy)]
struct NameRec {
    line_idx: u32,
    parent: u32,
}

#[derive(Clone, Copy)]
struct LevelRec {
    line_idx: u32,
    a: u32,
    b: u32,
    param_name: u32,
}

const ET_OTHER: u8 = 0;
const ET_CONST: u8 = 1;
const ET_PROJ: u8 = 2;
const ET_NAT_LIT: u8 = 3;
const ET_STR_LIT: u8 = 4;
const ET_BA_LIT: u8 = 5;

#[derive(Clone, Copy)]
struct ExprRec {
    line_idx: u32,
    tag: u8,
    name_id: u32,
    child_start: u32,
    child_len: u16,
    level_start: u32,
    level_len: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclRecKind {
    Axiom,
    Def,
    Thm,
    Opaque,
    Inductive,
    Quot,
    Unsafe,
}

struct DeclRec {
    line_idx: u32,
    kind: DeclRecKind,
    primary_name: u32,
    primary_name_str: String,
    all_names: Vec<u32>,
    param_names: Vec<u32>,
    sig_exprs: Vec<u32>,
    body_exprs: Vec<u32>,
    ty_expr: u32,
}

/// Compact streaming index built in Pass 1 over an NDJSON export file.
pub struct ScanIndex {
    line_count: usize,
    header_line: Option<usize>,
    names: IdTable<NameRec>,
    levels: IdTable<LevelRec>,
    exprs: IdTable<ExprRec>,
    expr_children: Vec<u32>,
    expr_levels: Vec<u32>,
    decls: Vec<DeclRec>,
    /// Export name ID -> declaration index in `decls` (includes inductive ctors & recs).
    name_to_decl: HashMap<u32, usize>,
    /// Full dotted Lean name string -> export name ID (for declared names).
    str_to_exp_name: HashMap<String, u32>,
}

/// Telemetry for `--only` target-cone verification.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SliceStats {
    pub source_decls: usize,
    pub kept_decls: usize,
    pub kept_lines: usize,
    pub source_lines: usize,
    pub slice_bytes: usize,
    pub stubbed_proofs: usize,
}

/// Telemetry for `--low-ram` partitioned whole-file verification.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LowRamStats {
    pub total_decls: usize,
    pub waves: usize,
    pub total_checked: usize,
    pub cache_hits: usize,
    pub stubbed_proofs: usize,
    pub peak_slice_bytes: usize,
}

impl ScanIndex {
    pub fn total_decls(&self) -> usize {
        self.decls.len()
    }

    /// Pass 1: Stream an NDJSON export file line-by-line with a single reusable line buffer,
    /// building a compact dependency index without retaining raw JSON or full ASTs.
    pub fn scan_file(path: &Path) -> KResult<Self> {
        let file = File::open(path)
            .map_err(|e| Verdict::decline(format!("cannot open {}: {e}", path.display())))?;
        let mut reader = BufReader::with_capacity(256 * 1024, file);
        let mut line_buf: Vec<u8> = Vec::with_capacity(4096);

        let mut line_count: usize = 0;
        let mut header_line: Option<usize> = None;
        let mut names = IdTable::new();
        let mut levels = IdTable::new();
        let mut exprs = IdTable::new();
        let mut expr_children = Vec::new();
        let mut expr_levels = Vec::new();
        let mut decls = Vec::new();
        let mut name_to_decl = HashMap::new();
        let mut str_to_exp_name = HashMap::new();

        // Temporary name-string table used during Pass 1 to format dotted Lean names, then dropped!
        let mut tmp_name_strs: IdTable<String> = IdTable::new();
        tmp_name_strs.insert(0, String::new());

        loop {
            line_buf.clear();
            let n = reader
                .read_until(b'\n', &mut line_buf)
                .map_err(|e| Verdict::decline(format!("read error: {e}")))?;
            if n == 0 {
                break;
            }
            let line_idx = line_count;
            line_count += 1;

            // Trim whitespace
            let trimmed = trim_ascii(&line_buf);
            if trimmed.is_empty() {
                continue;
            }
            let val = parse_json(trimmed)?;
            let obj = val.as_obj()?;
            if obj.is_empty() {
                return Err(Verdict::reject(format!("line {}: empty JSON object", line_idx + 1)));
            }

            if val.get("meta").is_some() {
                if header_line.is_none() {
                    header_line = Some(line_idx);
                }
                continue;
            }

            if let Some(in_v) = val.get("in") {
                let id = in_v.as_u32()?;
                let (parent, formatted) = if let Some(s_obj) = val.get("str") {
                    let pre = s_obj.req("pre")?.as_u32()?;
                    let s = s_obj.req("str")?.as_str()?;
                    let p_str = tmp_name_strs.get(pre).map(|x| x.as_str()).unwrap_or("");
                    let full = if p_str.is_empty() {
                        s.to_string()
                    } else {
                        format!("{p_str}.{s}")
                    };
                    (pre, full)
                } else if let Some(n_obj) = val.get("num") {
                    let pre = n_obj.req("pre")?.as_u32()?;
                    let num_s = match n_obj.req("i")? {
                        crate::json::JsonVal::Int(i) => i.to_string(),
                        crate::json::JsonVal::BigInt(b) => format!("{:?}", b.limbs),
                        _ => return Err(Verdict::reject("invalid numeric name")),
                    };
                    let p_str = tmp_name_strs.get(pre).map(|x| x.as_str()).unwrap_or("");
                    let full = if p_str.is_empty() {
                        num_s
                    } else {
                        format!("{p_str}.{num_s}")
                    };
                    (pre, full)
                } else {
                    return Err(Verdict::reject("unknown name record"));
                };
                names.insert(
                    id,
                    NameRec {
                        line_idx: line_idx as u32,
                        parent,
                    },
                );
                tmp_name_strs.insert(id, formatted);
                continue;
            }

            if let Some(il_v) = val.get("il") {
                let id = il_v.as_u32()?;
                let (a, b, param_name) = if let Some(s) = val.get("succ") {
                    (s.as_u32()?, 0, 0)
                } else if let Some(arr) = val.get("max") {
                    let sl = arr.as_arr()?;
                    if sl.len() != 2 {
                        return Err(Verdict::reject("level max expects 2 args"));
                    }
                    (sl[0].as_u32()?, sl[1].as_u32()?, 0)
                } else if let Some(arr) = val.get("imax") {
                    let sl = arr.as_arr()?;
                    if sl.len() != 2 {
                        return Err(Verdict::reject("level imax expects 2 args"));
                    }
                    (sl[0].as_u32()?, sl[1].as_u32()?, 0)
                } else if let Some(p) = val.get("param") {
                    (0, 0, p.as_u32()?)
                } else {
                    return Err(Verdict::reject("unknown level record"));
                };
                levels.insert(
                    id,
                    LevelRec {
                        line_idx: line_idx as u32,
                        a,
                        b,
                        param_name,
                    },
                );
                continue;
            }

            if let Some(ie_v) = val.get("ie") {
                let id = ie_v.as_u32()?;
                let child_start = expr_children.len() as u32;
                let level_start = expr_levels.len() as u32;
                let mut tag = ET_OTHER;
                let mut name_id = 0u32;

                if val.get("bvar").is_some() {
                    // no children
                } else if let Some(sv) = val.get("sort") {
                    expr_levels.push(sv.as_u32()?);
                } else if let Some(cv) = val.get("const") {
                    tag = ET_CONST;
                    name_id = cv.req("name")?.as_u32()?;
                    for lv in cv.req("us")?.as_arr()? {
                        expr_levels.push(lv.as_u32()?);
                    }
                } else if let Some(av) = val.get("app") {
                    expr_children.push(av.req("fn")?.as_u32()?);
                    expr_children.push(av.req("arg")?.as_u32()?);
                } else if let Some(lv) = val.get("lam") {
                    name_id = lv.req("name")?.as_u32()?;
                    expr_children.push(lv.req("type")?.as_u32()?);
                    expr_children.push(lv.req("body")?.as_u32()?);
                } else if let Some(fv) = val.get("forallE") {
                    name_id = fv.req("name")?.as_u32()?;
                    expr_children.push(fv.req("type")?.as_u32()?);
                    expr_children.push(fv.req("body")?.as_u32()?);
                } else if let Some(lev) = val.get("letE") {
                    name_id = lev.req("name")?.as_u32()?;
                    expr_children.push(lev.req("type")?.as_u32()?);
                    expr_children.push(lev.req("value")?.as_u32()?);
                    expr_children.push(lev.req("body")?.as_u32()?);
                } else if let Some(pv) = val.get("proj") {
                    tag = ET_PROJ;
                    name_id = pv.req("typeName")?.as_u32()?;
                    expr_children.push(pv.req("struct")?.as_u32()?);
                } else if val.get("natVal").is_some() {
                    tag = ET_NAT_LIT;
                } else if val.get("strVal").is_some() {
                    tag = ET_STR_LIT;
                } else if val.get("byteArrayVal").is_some() {
                    tag = ET_BA_LIT;
                } else if let Some(mv) = val.get("mdata") {
                    expr_children.push(mv.req("expr")?.as_u32()?);
                } else {
                    return Err(Verdict::reject("unknown expression record"));
                }

                let child_len = (expr_children.len() as u32 - child_start) as u16;
                let level_len = (expr_levels.len() as u32 - level_start) as u16;
                exprs.insert(
                    id,
                    ExprRec {
                        line_idx: line_idx as u32,
                        tag,
                        name_id,
                        child_start,
                        child_len,
                        level_start,
                        level_len,
                    },
                );
                continue;
            }

            // Declaration record
            let (kind_str, data) = &obj[0];
            let decl_idx = decls.len();
            match kind_str.as_str() {
                "axiom" | "def" | "thm" | "opaque" => {
                    let is_unsafe = data
                        .get("isUnsafe")
                        .and_then(|v| v.as_bool().ok())
                        .unwrap_or(false)
                        || data
                            .get("safety")
                            .and_then(|v| v.as_str().ok())
                            .map(|s| s == "unsafe" || s == "partial")
                            .unwrap_or(false);
                    let name = data.req("name")?.as_u32()?;
                    let name_str = tmp_name_strs
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| format!("<name:{name}>"));
                    let mut param_names = Vec::new();
                    if let Some(arr) = data.get("levelParams").and_then(|v| v.as_arr().ok()) {
                        for x in arr {
                            param_names.push(x.as_u32()?);
                        }
                    }
                    let ty = data.req("type")?.as_u32()?;
                    let mut sig_exprs = vec![ty];
                    let mut body_exprs = Vec::new();
                    if kind_str != "axiom" {
                        if let Some(val_v) = data.get("value") {
                            let ve = val_v.as_u32()?;
                            if kind_str == "def" {
                                sig_exprs.push(ve);
                            } else {
                                body_exprs.push(ve);
                            }
                        }
                    }
                    let kind = if is_unsafe {
                        DeclRecKind::Unsafe
                    } else {
                        match kind_str.as_str() {
                            "axiom" => DeclRecKind::Axiom,
                            "def" => DeclRecKind::Def,
                            "thm" => DeclRecKind::Thm,
                            "opaque" => DeclRecKind::Opaque,
                            _ => unreachable!(),
                        }
                    };
                    name_to_decl.entry(name).or_insert(decl_idx);
                    str_to_exp_name.entry(name_str.clone()).or_insert(name);
                    decls.push(DeclRec {
                        line_idx: line_idx as u32,
                        kind,
                        primary_name: name,
                        primary_name_str: name_str,
                        all_names: vec![name],
                        param_names,
                        sig_exprs,
                        body_exprs,
                        ty_expr: ty,
                    });
                }
                "inductive" => {
                    let types_arr = data.req("types")?.as_arr()?;
                    let is_unsafe = types_arr.iter().any(|t| {
                        t.get("isUnsafe")
                            .and_then(|v| v.as_bool().ok())
                            .unwrap_or(false)
                    });
                    let mut all_names = Vec::new();
                    let mut param_names = Vec::new();
                    let mut sig_exprs = Vec::new();
                    for t in types_arr {
                        all_names.push(t.req("name")?.as_u32()?);
                        for x in t.req("levelParams")?.as_arr()? {
                            param_names.push(x.as_u32()?);
                        }
                        sig_exprs.push(t.req("type")?.as_u32()?);
                    }
                    if let Some(ctors_arr) = data.get("ctors").and_then(|v| v.as_arr().ok()) {
                        for c in ctors_arr {
                            all_names.push(c.req("name")?.as_u32()?);
                            for x in c.req("levelParams")?.as_arr()? {
                                param_names.push(x.as_u32()?);
                            }
                            sig_exprs.push(c.req("type")?.as_u32()?);
                        }
                    }
                    if let Some(recs_arr) = data.get("recs").and_then(|v| v.as_arr().ok()) {
                        for r in recs_arr {
                            all_names.push(r.req("name")?.as_u32()?);
                            for x in r.req("levelParams")?.as_arr()? {
                                param_names.push(x.as_u32()?);
                            }
                            sig_exprs.push(r.req("type")?.as_u32()?);
                            if let Some(rules) = r.get("rules").and_then(|v| v.as_arr().ok()) {
                                for rule in rules {
                                    sig_exprs.push(rule.req("rhs")?.as_u32()?);
                                }
                            }
                        }
                    }
                    let primary_name = *all_names.first().unwrap_or(&0);
                    let primary_name_str = tmp_name_strs
                        .get(primary_name)
                        .cloned()
                        .unwrap_or_else(|| format!("<ind:{primary_name}>"));
                    for &nid in &all_names {
                        name_to_decl.entry(nid).or_insert(decl_idx);
                        if let Some(s) = tmp_name_strs.get(nid) {
                            str_to_exp_name.entry(s.clone()).or_insert(nid);
                        }
                    }
                    decls.push(DeclRec {
                        line_idx: line_idx as u32,
                        kind: if is_unsafe {
                            DeclRecKind::Unsafe
                        } else {
                            DeclRecKind::Inductive
                        },
                        primary_name,
                        primary_name_str,
                        all_names,
                        param_names,
                        sig_exprs,
                        body_exprs: Vec::new(),
                        ty_expr: 0,
                    });
                }
                "quot" => {
                    let name = data.req("name")?.as_u32()?;
                    let name_str = tmp_name_strs
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| format!("<quot:{name}>"));
                    let mut param_names = Vec::new();
                    for x in data.req("levelParams")?.as_arr()? {
                        param_names.push(x.as_u32()?);
                    }
                    let ty = data.req("type")?.as_u32()?;
                    name_to_decl.entry(name).or_insert(decl_idx);
                    str_to_exp_name.entry(name_str.clone()).or_insert(name);
                    decls.push(DeclRec {
                        line_idx: line_idx as u32,
                        kind: DeclRecKind::Quot,
                        primary_name: name,
                        primary_name_str: name_str,
                        all_names: vec![name],
                        param_names,
                        sig_exprs: vec![ty],
                        body_exprs: Vec::new(),
                        ty_expr: ty,
                    });
                }
                _ => {
                    return Err(Verdict::reject(format!(
                        "line {}: unknown declaration kind '{}'",
                        line_idx + 1,
                        kind_str
                    )));
                }
            }
        }

        if line_count == 0 {
            return Err(Verdict::reject("empty export"));
        }

        Ok(Self {
            line_count,
            header_line,
            names,
            levels,
            exprs,
            expr_children,
            expr_levels,
            decls,
            name_to_decl,
            str_to_exp_name,
        })
    }

    /// Resolve a dotted Lean name string to its declaration index in `self.decls`.
    pub fn find_decl(&self, name: &str) -> Option<usize> {
        let &exp_nid = self.str_to_exp_name.get(name)?;
        self.name_to_decl.get(&exp_nid).copied()
    }

    fn pull_named_decl(
        &self,
        name: &str,
        kept_decls: &mut [bool],
        decl_worklist: &mut Vec<usize>,
    ) {
        if let Some(didx) = self.find_decl(name) {
            if !kept_decls[didx] {
                kept_decls[didx] = true;
                decl_worklist.push(didx);
            }
        }
    }

    fn mark_name(&self, mut nid: u32, visited: &mut IdSet, needed_lines: &mut [bool]) {
        while nid != 0 && visited.insert(nid) {
            if let Some(nr) = self.names.get(nid) {
                needed_lines[nr.line_idx as usize] = true;
                nid = nr.parent;
            } else {
                break;
            }
        }
    }

    fn mark_level(
        &self,
        root_lid: u32,
        visited_levels: &mut IdSet,
        visited_names: &mut IdSet,
        needed_lines: &mut [bool],
        lstack: &mut Vec<u32>,
    ) {
        if root_lid == 0 || !visited_levels.insert(root_lid) {
            return;
        }
        lstack.push(root_lid);
        while let Some(lid) = lstack.pop() {
            if let Some(lr) = self.levels.get(lid) {
                needed_lines[lr.line_idx as usize] = true;
                if lr.param_name != 0 {
                    self.mark_name(lr.param_name, visited_names, needed_lines);
                }
                if lr.a != 0 && visited_levels.insert(lr.a) {
                    lstack.push(lr.a);
                }
                if lr.b != 0 && visited_levels.insert(lr.b) {
                    lstack.push(lr.b);
                }
            }
        }
    }

    /// Compute the minimal set of needed lines + stubbed theorem lines for `target_decl_indices`,
    /// where any declaration index `d` with `stub_eligible(d) == true` (an already-verified
    /// upstream `Thm`/`Opaque`) has its proof body omitted and is emitted as an `axiom`.
    fn compute_slice_plan<F>(
        &self,
        target_decl_indices: &[usize],
        stub_eligible: F,
    ) -> (Vec<bool>, HashMap<u32, usize>, usize, usize)
    where
        F: Fn(usize, &DeclRec) -> bool,
    {
        let mut needed_lines = vec![false; self.line_count];
        if let Some(h) = self.header_line {
            needed_lines[h] = true;
        }
        let mut kept_decls = vec![false; self.decls.len()];
        let mut decl_worklist = Vec::with_capacity(target_decl_indices.len() * 2);
        for &didx in target_decl_indices {
            if didx < self.decls.len() && !kept_decls[didx] {
                kept_decls[didx] = true;
                decl_worklist.push(didx);
            }
        }

        let mut visited_names = IdSet::with_dense_len(self.names.dense.len());
        let mut visited_levels = IdSet::with_dense_len(self.levels.dense.len());
        let mut visited_exprs = IdSet::with_dense_len(self.exprs.dense.len());
        let mut estack: Vec<u32> = Vec::with_capacity(1024);
        let mut lstack: Vec<u32> = Vec::with_capacity(64);
        let mut stub_decl_lines: HashMap<u32, usize> = HashMap::new();
        let mut kept_count = 0usize;

        let mut pulled_nat = false;
        let mut pulled_str = false;
        let mut pulled_ba = false;
        let mut pulled_quot = false;

        while let Some(didx) = decl_worklist.pop() {
            kept_count += 1;
            let d = &self.decls[didx];
            let is_stub = stub_eligible(didx, d);
            needed_lines[d.line_idx as usize] = true;
            if is_stub {
                stub_decl_lines.insert(d.line_idx, didx);
            }
            for &nid in &d.all_names {
                self.mark_name(nid, &mut visited_names, &mut needed_lines);
            }
            for &pid in &d.param_names {
                self.mark_name(pid, &mut visited_names, &mut needed_lines);
            }
            if d.kind == DeclRecKind::Quot && !pulled_quot {
                pulled_quot = true;
                for qn in ["Eq", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
                    self.pull_named_decl(qn, &mut kept_decls, &mut decl_worklist);
                }
            }
            for &eid in &d.sig_exprs {
                if visited_exprs.insert(eid) {
                    estack.push(eid);
                }
            }
            if !is_stub {
                for &eid in &d.body_exprs {
                    if visited_exprs.insert(eid) {
                        estack.push(eid);
                    }
                }
            }

            while let Some(eid) = estack.pop() {
                let Some(er) = self.exprs.get(eid) else {
                    continue;
                };
                needed_lines[er.line_idx as usize] = true;
                if er.name_id != 0 {
                    self.mark_name(er.name_id, &mut visited_names, &mut needed_lines);
                }
                if er.tag == ET_CONST || er.tag == ET_PROJ {
                    if let Some(&dep_idx) = self.name_to_decl.get(&er.name_id) {
                        if !kept_decls[dep_idx] {
                            kept_decls[dep_idx] = true;
                            decl_worklist.push(dep_idx);
                        }
                    }
                } else if er.tag == ET_NAT_LIT && !pulled_nat {
                    pulled_nat = true;
                    self.pull_named_decl("Nat", &mut kept_decls, &mut decl_worklist);
                } else if er.tag == ET_STR_LIT && !pulled_str {
                    pulled_str = true;
                    for sn in [
                        "Nat",
                        "Char",
                        "List",
                        "Char.ofNat",
                        "String",
                        "String.ofList",
                        "ByteArray",
                        "Array",
                        "UInt8",
                        "UInt8.ofNat",
                    ] {
                        self.pull_named_decl(sn, &mut kept_decls, &mut decl_worklist);
                    }
                } else if er.tag == ET_BA_LIT && !pulled_ba {
                    pulled_ba = true;
                    for bn in ["Nat", "List", "Array", "UInt8", "UInt8.ofNat", "ByteArray"] {
                        self.pull_named_decl(bn, &mut kept_decls, &mut decl_worklist);
                    }
                }

                let ls = er.level_start as usize;
                let le = ls + er.level_len as usize;
                for &lid in &self.expr_levels[ls..le] {
                    self.mark_level(
                        lid,
                        &mut visited_levels,
                        &mut visited_names,
                        &mut needed_lines,
                        &mut lstack,
                    );
                }

                let cs = er.child_start as usize;
                let ce = cs + er.child_len as usize;
                for &cid in &self.expr_children[cs..ce] {
                    if visited_exprs.insert(cid) {
                        estack.push(cid);
                    }
                }
            }
        }

        let stub_count = stub_decl_lines.len();
        (needed_lines, stub_decl_lines, kept_count, stub_count)
    }

    /// Pass 2: Stream `source_path` sequentially once, emitting only needed lines (and compact
    /// `axiom` stubs for `stub_decl_lines`) into `out`.
    fn emit_slice_to_writer<W: Write>(
        &self,
        source_path: &Path,
        needed_lines: &[bool],
        stub_decl_lines: &HashMap<u32, usize>,
        out: &mut W,
    ) -> KResult<(usize, usize)> {
        let file = File::open(source_path)
            .map_err(|e| Verdict::decline(format!("cannot reopen {}: {e}", source_path.display())))?;
        let mut reader = BufReader::with_capacity(256 * 1024, file);
        let mut line_buf = Vec::with_capacity(4096);
        let mut line_idx: usize = 0;
        let mut kept_lines: usize = 0;
        let mut written_bytes: usize = 0;

        loop {
            line_buf.clear();
            let n = reader
                .read_until(b'\n', &mut line_buf)
                .map_err(|e| Verdict::decline(format!("read error: {e}")))?;
            if n == 0 {
                break;
            }
            if line_idx < needed_lines.len() && needed_lines[line_idx] {
                kept_lines += 1;
                if let Some(&didx) = stub_decl_lines.get(&(line_idx as u32)) {
                    let d = &self.decls[didx];
                    let mut stub = String::with_capacity(64 + d.param_names.len() * 6);
                    stub.push_str("{\"axiom\":{\"name\":");
                    stub.push_str(&d.primary_name.to_string());
                    stub.push_str(",\"levelParams\":[");
                    for (i, pid) in d.param_names.iter().enumerate() {
                        if i > 0 {
                            stub.push(',');
                        }
                        stub.push_str(&pid.to_string());
                    }
                    stub.push_str("],\"type\":");
                    stub.push_str(&d.ty_expr.to_string());
                    stub.push_str("}}\n");
                    out.write_all(stub.as_bytes())
                        .map_err(|e| Verdict::decline(format!("write error: {e}")))?;
                    written_bytes += stub.len();
                } else {
                    out.write_all(&line_buf)
                        .map_err(|e| Verdict::decline(format!("write error: {e}")))?;
                    written_bytes += line_buf.len();
                    if !line_buf.ends_with(b"\n") {
                        out.write_all(b"\n")
                            .map_err(|e| Verdict::decline(format!("write error: {e}")))?;
                        written_bytes += 1;
                    }
                }
            }
            line_idx += 1;
        }
        Ok((kept_lines, written_bytes))
    }
}

/// Extract the minimal self-contained NDJSON dependency cone for `targets` (`--only`), optionally
/// writing it to `slice_out` (`--slice-out`), and verify it in a fresh `Kernel` (or via
/// `cache_dir` if provided).
pub fn verify_only_targets(
    source_path: &Path,
    targets: &[String],
    slice_out: Option<&Path>,
    cache_dir: Option<&Path>,
    threads: usize,
    max_steps: Option<i64>,
    timeout_ms: Option<u64>,
) -> (KResult<()>, SliceStats) {
    let index = match ScanIndex::scan_file(source_path) {
        Ok(i) => i,
        Err(e) => return (Err(e), SliceStats::default()),
    };

    let mut target_indices = Vec::with_capacity(targets.len());
    for t in targets {
        match index.find_decl(t) {
            Some(idx) => target_indices.push(idx),
            None => {
                return (
                    Err(Verdict::reject(format!("target declaration not found: {t}"))),
                    SliceStats {
                        source_decls: index.decls.len(),
                        source_lines: index.line_count,
                        ..Default::default()
                    },
                );
            }
        }
    }

    let (needed_lines, stub_decl_lines, kept_decls, stubbed_proofs) =
        index.compute_slice_plan(&target_indices, |_, _| false);

    let mut slice_bytes = Vec::new();
    let (kept_lines, written_bytes) = match index.emit_slice_to_writer(
        source_path,
        &needed_lines,
        &stub_decl_lines,
        &mut slice_bytes,
    ) {
        Ok(v) => v,
        Err(e) => {
            return (
                Err(e),
                SliceStats {
                    source_decls: index.decls.len(),
                    source_lines: index.line_count,
                    ..Default::default()
                },
            );
        }
    };

    // Drop ScanIndex before allocating the verification Kernel to minimize Peak RSS!
    let source_decls = index.decls.len();
    let source_lines = index.line_count;
    drop(index);

    if let Some(out_path) = slice_out {
        let res = File::create(out_path).and_then(|f| {
            let mut w = BufWriter::new(f);
            w.write_all(&slice_bytes)?;
            w.flush()
        });
        if let Err(e) = res {
            return (
                Err(Verdict::decline(format!(
                    "cannot write slice to {}: {e}",
                    out_path.display()
                ))),
                SliceStats {
                    source_decls,
                    kept_decls,
                    kept_lines,
                    source_lines,
                    slice_bytes: written_bytes,
                    stubbed_proofs,
                },
            );
        }
    }

    let verdict = if let Some(cdir) = cache_dir {
        crate::inc::disk_cache::check_with_disk_cache(
            &slice_bytes,
            cdir,
            threads,
            max_steps,
            timeout_ms,
        )
        .0
    } else {
        let mut kernel = Kernel::new(threads);
        if let Some(steps) = max_steps {
            kernel.set_max_steps(steps);
        }
        if let Some(ms) = timeout_ms {
            kernel.set_timeout_ms(ms);
        }
        kernel.check_bytes(&slice_bytes)
    };

    (
        verdict,
        SliceStats {
            source_decls,
            kept_decls,
            kept_lines,
            source_lines,
            slice_bytes: written_bytes,
            stubbed_proofs,
        },
    )
}

/// Verify an entire NDJSON export under bounded RAM (`--low-ram`) by partitioning declarations
/// into topological waves of `<= partition_decls` declarations, stubbing already-verified
/// upstream `Thm`/`Opaque` proof bodies as `axiom`s between waves, and dropping each wave's
/// `Kernel` and slice buffer immediately.
pub fn verify_low_ram(
    source_path: &Path,
    mem_budget_mb: usize,
    partition_decls_opt: Option<usize>,
    cache_dir: Option<&Path>,
    threads: usize,
    max_steps: Option<i64>,
    timeout_ms: Option<u64>,
) -> (KResult<()>, LowRamStats) {
    let index = match ScanIndex::scan_file(source_path) {
        Ok(i) => i,
        Err(e) => return (Err(e), LowRamStats::default()),
    };

    let total_decls = index.decls.len();
    if total_decls == 0 {
        return (Ok(()), LowRamStats::default());
    }

    let wave_size = partition_decls_opt
        .unwrap_or_else(|| (mem_budget_mb.saturating_mul(8)).clamp(250, 4000))
        .max(1);

    let mut disk_cache = cache_dir.map(DiskCache::load);
    let mut verified_non_proof_names: HashSet<String> = HashSet::new();

    let mut stats = LowRamStats {
        total_decls,
        ..Default::default()
    };
    let mut first_decline: Option<Verdict> = None;

    let mut wave_start = 0usize;
    while wave_start < total_decls {
        let wave_end = (wave_start + wave_size).min(total_decls);
        stats.waves += 1;

        let targets: Vec<usize> = (wave_start..wave_end).collect();
        let (needed_lines, stub_decl_lines, _kept, stub_cnt) =
            index.compute_slice_plan(&targets, |didx, d| {
                didx < wave_start
                    && matches!(d.kind, DeclRecKind::Thm | DeclRecKind::Opaque)
            });
        stats.stubbed_proofs += stub_cnt;

        let mut slice_bytes = Vec::new();
        let written = match index.emit_slice_to_writer(
            source_path,
            &needed_lines,
            &stub_decl_lines,
            &mut slice_bytes,
        ) {
            Ok((_, b)) => b,
            Err(e) => return (Err(e), stats),
        };
        if written > stats.peak_slice_bytes {
            stats.peak_slice_bytes = written;
        }

        let (wave_res, wave_stats) = check_with_optional_cache_and_skips(
            &slice_bytes,
            disk_cache.as_mut(),
            Some(&verified_non_proof_names),
            threads,
            max_steps,
            timeout_ms,
        );
        stats.total_checked += wave_stats.checked_decls;
        stats.cache_hits += wave_stats.cache_hits;

        // Explicitly drop wave slice immediately to keep Peak RSS bounded!
        drop(slice_bytes);

        match wave_res {
            Ok(()) => {}
            Err(v) if v.is_reject() => return (Err(v), stats),
            Err(v) => {
                if first_decline.is_none() {
                    first_decline = Some(v);
                }
            }
        }

        // Record verified Def/Axiom names from this wave so later waves skip re-checking them.
        for d in &index.decls[wave_start..wave_end] {
            if matches!(d.kind, DeclRecKind::Def | DeclRecKind::Axiom) {
                verified_non_proof_names.insert(d.primary_name_str.clone());
            }
        }

        wave_start = wave_end;
    }

    if let Some(dec) = first_decline {
        return (Err(dec), stats);
    }

    if let (Some(cdir), Some(c)) = (cache_dir, disk_cache.as_ref()) {
        let _ = c.save(cdir);
    }

    (Ok(()), stats)
}

#[inline]
fn trim_ascii(mut b: &[u8]) -> &[u8] {
    while let Some(&first) = b.first() {
        if first.is_ascii_whitespace() {
            b = &b[1..];
        } else {
            break;
        }
    }
    while let Some(&last) = b.last() {
        if last.is_ascii_whitespace() {
            b = &b[..b.len() - 1];
        } else {
            break;
        }
    }
    b
}
