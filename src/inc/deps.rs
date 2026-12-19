//! Content-addressed canonical hashing, NDJSON declaration parsing, dependency extraction,
//! topological `sig_hash`/`body_hash` computation, and transitive axiom tracking.
//!
//! All identities and hashes are keyed strictly on immutable canonical slab IDs
//! (`NameId`, `LevelId`, `ExprId`, `LitId`), never on raw `lean4export` integer IDs.

use crate::ast::{ExprId, LevelId, NameId, TermTag, HINT_OPAQUE};
use crate::decl::{parse_hint, DeclKind};
use crate::env::Kernel;
use crate::error::{KResult, Verdict};
use crate::inc::hash::{Blake3 as Hasher, Hash256};
use crate::json::JsonVal;
use crate::level::{LevelStore, LevelTag};
use crate::name::{NameComponent, NamePool};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Memoized canonical BLAKE3-256 hasher over immutable `NamePool`, `LevelStore`, and `Expr` slabs.
pub struct CanonicalHasher {
    name_hashes: Vec<Option<Hash256>>,
    level_hashes: Vec<Option<Hash256>>,
    level_list_hashes: Vec<Option<Hash256>>,
    expr_hashes: Vec<Option<Hash256>>,
}

impl CanonicalHasher {
    pub fn new() -> Self {
        Self {
            name_hashes: Vec::with_capacity(4096),
            level_hashes: Vec::with_capacity(512),
            level_list_hashes: Vec::with_capacity(512),
            expr_hashes: Vec::with_capacity(16384),
        }
    }

    pub fn hash_name(&mut self, names: &NamePool, id: NameId) -> Hash256 {
        let idx = id as usize;
        if idx < self.name_hashes.len() {
            if let Some(h) = self.name_hashes[idx] {
                return h;
            }
        }
        // Iterative chain walk to avoid deep recursion on long dotted names.
        let mut chain = Vec::new();
        let mut cur = id;
        loop {
            let ci = cur as usize;
            if ci < self.name_hashes.len() && self.name_hashes[ci].is_some() {
                break;
            }
            chain.push(cur);
            match names.component(cur) {
                NameComponent::Anonymous => break,
                NameComponent::Str(p, _)
                | NameComponent::Num(p, _)
                | NameComponent::BigNum(p, _) => {
                    cur = p;
                }
            }
        }
        for &nid in chain.iter().rev() {
            let mut h = Hasher::new();
            match names.component(nid) {
                NameComponent::Anonymous => {
                    h.update(b"N0");
                }
                NameComponent::Str(p, bytes) => {
                    let ph = self.name_hashes[p as usize].expect("parent hashed");
                    h.update(b"NS");
                    h.update(&ph);
                    h.update(&(bytes.len() as u32).to_le_bytes());
                    h.update(bytes);
                }
                NameComponent::Num(p, val) => {
                    let ph = self.name_hashes[p as usize].expect("parent hashed");
                    h.update(b"NN");
                    h.update(&ph);
                    h.update(&val.to_le_bytes());
                }
                NameComponent::BigNum(p, limbs) => {
                    let ph = self.name_hashes[p as usize].expect("parent hashed");
                    h.update(b"NB");
                    h.update(&ph);
                    h.update(&(limbs.len() as u32).to_le_bytes());
                    for &limb in limbs {
                        h.update(&limb.to_le_bytes());
                    }
                }
            }
            let out = h.finalize();
            let ni = nid as usize;
            if ni >= self.name_hashes.len() {
                self.name_hashes.resize(ni + 1, None);
            }
            self.name_hashes[ni] = Some(out);
        }
        self.name_hashes[idx].expect("hashed")
    }

    pub fn hash_level(&mut self, names: &NamePool, levels: &LevelStore, id: LevelId) -> Hash256 {
        let idx = id as usize;
        if idx < self.level_hashes.len() {
            if let Some(h) = self.level_hashes[idx] {
                return h;
            }
        }
        let mut stack: Vec<(LevelId, bool)> = vec![(id, false)];
        while let Some((cur, expanded)) = stack.pop() {
            let ci = cur as usize;
            if ci < self.level_hashes.len() && self.level_hashes[ci].is_some() {
                continue;
            }
            let node = levels.nodes[ci];
            if !expanded {
                stack.push((cur, true));
                match node.tag {
                    LevelTag::Zero | LevelTag::Param => {}
                    LevelTag::Succ => stack.push((node.a, false)),
                    LevelTag::Max | LevelTag::IMax => {
                        stack.push((node.b, false));
                        stack.push((node.a, false));
                    }
                }
            } else {
                let mut h = Hasher::new();
                match node.tag {
                    LevelTag::Zero => h.update(b"L0"),
                    LevelTag::Succ => {
                        let ah = self.level_hashes[node.a as usize].expect("child hashed");
                        h.update(b"LS");
                        h.update(&ah);
                    }
                    LevelTag::Max => {
                        // LevelStore::mk_max orders operands by internal LevelId; flatten
                        // associative Max nodes and sort by canonical child hash so level hashes
                        // are 100% invariant to interning order across sessions.
                        let mut parts = Vec::with_capacity(4);
                        let mut mstack = vec![node.a, node.b];
                        while let Some(mid) = mstack.pop() {
                            let mn = levels.nodes[mid as usize];
                            if mn.tag == LevelTag::Max {
                                mstack.push(mn.a);
                                mstack.push(mn.b);
                            } else {
                                parts.push(
                                    self.level_hashes[mid as usize].expect("max leaf hashed"),
                                );
                            }
                        }
                        parts.sort_unstable();
                        parts.dedup();
                        h.update(b"LM");
                        h.update(&(parts.len() as u32).to_le_bytes());
                        for p in parts {
                            h.update(&p);
                        }
                    }
                    LevelTag::IMax => {
                        let ah = self.level_hashes[node.a as usize].expect("a hashed");
                        let bh = self.level_hashes[node.b as usize].expect("b hashed");
                        h.update(b"LI");
                        h.update(&ah);
                        h.update(&bh);
                    }
                    LevelTag::Param => {
                        let nh = self.hash_name(names, node.a);
                        h.update(b"LP");
                        h.update(&nh);
                    }
                }
                let out = h.finalize();
                if ci >= self.level_hashes.len() {
                    self.level_hashes.resize(ci + 1, None);
                }
                self.level_hashes[ci] = Some(out);
            }
        }
        self.level_hashes[idx].expect("level hashed")
    }

    pub fn hash_level_list(
        &mut self,
        names: &NamePool,
        levels: &LevelStore,
        list_id: u32,
    ) -> Hash256 {
        let idx = list_id as usize;
        if idx < self.level_list_hashes.len() {
            if let Some(h) = self.level_list_hashes[idx] {
                return h;
            }
        }
        let slice = levels.list_slice(list_id);
        let mut h = Hasher::new();
        h.update(b"LL");
        h.update(&(slice.len() as u32).to_le_bytes());
        for &lid in slice {
            let lh = self.hash_level(names, levels, lid);
            h.update(&lh);
        }
        let out = h.finalize();
        if idx >= self.level_list_hashes.len() {
            self.level_list_hashes.resize(idx + 1, None);
        }
        self.level_list_hashes[idx] = Some(out);
        out
    }

    pub fn hash_name_list(&mut self, names: &NamePool, list: &[NameId]) -> Hash256 {
        let mut h = Hasher::new();
        h.update(b"NL");
        h.update(&(list.len() as u32).to_le_bytes());
        for &nid in list {
            let nh = self.hash_name(names, nid);
            h.update(&nh);
        }
        h.finalize()
    }

    pub fn hash_expr(&mut self, k: &Kernel, id: ExprId) -> Hash256 {
        if id == 0 {
            return Hasher::new().finalize();
        }
        let idx = id as usize;
        if idx < self.expr_hashes.len() {
            if let Some(h) = self.expr_hashes[idx] {
                return h;
            }
        }
        let mut stack: Vec<(ExprId, bool)> = vec![(id, false)];
        while let Some((cur, expanded)) = stack.pop() {
            let ci = cur as usize;
            if ci < self.expr_hashes.len() && self.expr_hashes[ci].is_some() {
                continue;
            }
            let n = k.node(cur);
            if !expanded {
                stack.push((cur, true));
                match n.tag {
                    TermTag::Bound
                    | TermTag::Sort
                    | TermTag::Const
                    | TermTag::NatLit
                    | TermTag::StrLit
                    | TermTag::ByteArrayLit => {}
                    TermTag::App | TermTag::Lam | TermTag::Pi => {
                        stack.push((n.b, false));
                        stack.push((n.a, false));
                    }
                    TermTag::Let => {
                        stack.push((n.c, false));
                        stack.push((n.b, false));
                        stack.push((n.a, false));
                    }
                    TermTag::Proj => stack.push((n.c, false)),
                    TermTag::Annot => stack.push((n.a, false)),
                }
            } else {
                let mut h = Hasher::new();
                match n.tag {
                    TermTag::Bound => {
                        h.update(b"EB");
                        h.update(&n.a.to_le_bytes());
                    }
                    TermTag::Sort => {
                        let lh = self.hash_level(&k.names, &k.levels, n.a);
                        h.update(b"ES");
                        h.update(&lh);
                    }
                    TermTag::Const => {
                        let nh = self.hash_name(&k.names, n.a);
                        let ush = self.hash_level_list(&k.names, &k.levels, n.b);
                        h.update(b"EC");
                        h.update(&nh);
                        h.update(&ush);
                    }
                    TermTag::App => {
                        let ah = self.expr_hashes[n.a as usize].expect("fn hashed");
                        let bh = self.expr_hashes[n.b as usize].expect("arg hashed");
                        h.update(b"EA");
                        h.update(&ah);
                        h.update(&bh);
                    }
                    TermTag::Lam => {
                        let ah = self.expr_hashes[n.a as usize].expect("dom hashed");
                        let bh = self.expr_hashes[n.b as usize].expect("body hashed");
                        h.update(b"EL");
                        h.update(&ah);
                        h.update(&bh);
                    }
                    TermTag::Pi => {
                        let ah = self.expr_hashes[n.a as usize].expect("dom hashed");
                        let bh = self.expr_hashes[n.b as usize].expect("body hashed");
                        h.update(b"EP");
                        h.update(&ah);
                        h.update(&bh);
                    }
                    TermTag::Let => {
                        let ah = self.expr_hashes[n.a as usize].expect("ty hashed");
                        let bh = self.expr_hashes[n.b as usize].expect("val hashed");
                        let ch = self.expr_hashes[n.c as usize].expect("body hashed");
                        h.update(b"ET");
                        h.update(&ah);
                        h.update(&bh);
                        h.update(&ch);
                    }
                    TermTag::Proj => {
                        let nh = self.hash_name(&k.names, n.a);
                        let ch = self.expr_hashes[n.c as usize].expect("struct hashed");
                        h.update(b"EJ");
                        h.update(&nh);
                        h.update(&n.b.to_le_bytes());
                        h.update(&ch);
                    }
                    TermTag::NatLit => {
                        let s = k.literals[n.a as usize].as_bytes();
                        h.update(b"EN");
                        h.update(&(s.len() as u32).to_le_bytes());
                        h.update(s);
                    }
                    TermTag::StrLit => {
                        let s = k.literals[n.a as usize].as_bytes();
                        h.update(b"ER");
                        h.update(&(s.len() as u32).to_le_bytes());
                        h.update(s);
                    }
                    TermTag::ByteArrayLit => {
                        let s = &k.byte_literals[n.a as usize];
                        h.update(b"EY");
                        h.update(&(s.len() as u32).to_le_bytes());
                        h.update(s);
                    }
                    TermTag::Annot => {
                        let ah = self.expr_hashes[n.a as usize].expect("annot hashed");
                        h.update(b"EO");
                        h.update(&ah);
                    }
                }
                let out = h.finalize();
                if ci >= self.expr_hashes.len() {
                    self.expr_hashes.resize(ci + 1, None);
                }
                self.expr_hashes[ci] = Some(out);
            }
        }
        self.expr_hashes[idx].expect("expr hashed")
    }
}

impl Default for CanonicalHasher {
    fn default() -> Self {
        Self::new()
    }
}

/// Decoded inductive type item using canonical slab IDs.
#[derive(Clone, Debug)]
pub struct IndTypeItem {
    pub name: NameId,
    pub params: Vec<NameId>,
    pub ty: ExprId,
    pub all: Vec<NameId>,
    pub ctors: Vec<NameId>,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub flags: Option<[bool; 5]>,
}

/// Decoded inductive constructor item using canonical slab IDs.
#[derive(Clone, Debug)]
pub struct IndCtorItem {
    pub name: NameId,
    pub params: Vec<NameId>,
    pub ty: ExprId,
    pub induct: NameId,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
}

/// Decoded recursor computation rule using canonical slab IDs.
#[derive(Clone, Debug)]
pub struct IndRecRuleItem {
    pub ctor: NameId,
    pub nfields: u32,
    pub rhs: ExprId,
}

/// Decoded inductive recursor item using canonical slab IDs.
#[derive(Clone, Debug)]
pub struct IndRecItem {
    pub name: NameId,
    pub params: Vec<NameId>,
    pub ty: ExprId,
    pub all: Vec<NameId>,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub k: bool,
    pub rules: Vec<IndRecRuleItem>,
}

/// Decoded top-level declaration from an NDJSON export, using canonical slab IDs.
#[derive(Clone, Debug)]
pub enum ParsedDecl {
    Constant {
        kind: DeclKind,
        name: NameId,
        params: Vec<NameId>,
        params_id: u32,
        ty: ExprId,
        value: Option<ExprId>,
        hint: u32,
    },
    Inductive {
        types: Vec<IndTypeItem>,
        ctors: Vec<IndCtorItem>,
        recs: Vec<IndRecItem>,
        all_names: Vec<NameId>,
        raw_json: JsonVal,
    },
    Quot {
        kind: String,
        name: NameId,
        params: Vec<NameId>,
        ty: ExprId,
        raw_json: JsonVal,
    },
    Unsafe {
        names: Vec<NameId>,
        reason: String,
    },
}

impl ParsedDecl {
    /// Primary identifier for this declaration block (first inductive type for `Inductive`).
    pub fn primary_name(&self) -> NameId {
        match self {
            ParsedDecl::Constant { name, .. } | ParsedDecl::Quot { name, .. } => *name,
            ParsedDecl::Inductive { all_names, .. }
            | ParsedDecl::Unsafe {
                names: all_names, ..
            } => all_names.first().copied().unwrap_or(0),
        }
    }

    /// True if this declaration can affect reduction, typing, or environment structure of
    /// downstream declarations (i.e. anything other than `Theorem` or `Opaque`).
    pub fn exposes_body(&self) -> bool {
        !matches!(
            self,
            ParsedDecl::Constant {
                kind: DeclKind::Thm | DeclKind::Opaque,
                ..
            }
        )
    }

    pub fn is_axiom(&self) -> bool {
        matches!(
            self,
            ParsedDecl::Constant {
                kind: DeclKind::Axiom,
                ..
            }
        )
    }
}

/// Topological hashes and dependency metadata for one `ParsedDecl`.
#[derive(Clone, Debug)]
pub struct ComputedDecl {
    pub sig_hash: Hash256,
    pub body_hash: Hash256,
    pub exposed_hash: Hash256,
    pub direct_sig_deps: Vec<NameId>,
    pub direct_body_deps: Vec<NameId>,
    pub has_invalid_dep: bool,
    pub duplicate_or_anon: bool,
    /// Per-constant canonical signature hashes `(name_id, verified_sig_hash)` for reporting.
    pub item_sigs: Vec<(NameId, Hash256)>,
}

fn parse_level_params(k: &Kernel, arr: &[JsonVal]) -> KResult<Vec<NameId>> {
    let mut ps = Vec::with_capacity(arr.len());
    for x in arr {
        let p = k.lookup_exp_name(x.as_u32()?)?;
        if p == 0 || ps.contains(&p) {
            return Err(Verdict::reject("invalid universe parameters"));
        }
        ps.push(p);
    }
    Ok(ps)
}

/// Parse an NDJSON stream into `Vec<ParsedDecl>`, interning all names, levels, literals, and
/// expressions into `k`'s immutable content-addressed slabs.
pub fn parse_declarations(
    k: &mut Kernel,
    data: &[u8],
    expect_header: bool,
) -> KResult<Vec<ParsedDecl>> {
    let mut decls = Vec::new();
    k.parse_stream_items(
        data,
        expect_header,
        |k, kind_str, data, _line_no| match kind_str {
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
                    let name = k.lookup_exp_name(data.req("name")?.as_u32()?)?;
                    decls.push(ParsedDecl::Unsafe {
                        names: vec![name],
                        reason: "unsafe or partial declaration".to_string(),
                    });
                    return Ok(());
                }
                let kind = match kind_str {
                    "def" => DeclKind::Def,
                    "thm" => DeclKind::Thm,
                    "axiom" => DeclKind::Axiom,
                    "opaque" => DeclKind::Opaque,
                    _ => unreachable!(),
                };
                let name = k.lookup_exp_name(data.req("name")?.as_u32()?)?;
                let lp_arr = data.req("levelParams")?.as_arr()?;
                let params = parse_level_params(k, lp_arr)?;
                let params_id = k.levels.intern_list(&params);
                let ty = k.lookup_exp_term(data.req("type")?.as_u32()?)?;
                let value = if kind == DeclKind::Axiom {
                    None
                } else {
                    Some(k.lookup_exp_term(data.req("value")?.as_u32()?)?)
                };
                let hint = if kind == DeclKind::Def {
                    parse_hint(data.get("hints"))?
                } else {
                    HINT_OPAQUE
                };
                decls.push(ParsedDecl::Constant {
                    kind,
                    name,
                    params,
                    params_id,
                    ty,
                    value,
                    hint,
                });
                Ok(())
            }
            "inductive" => {
                let types_arr = data.req("types")?.as_arr()?;
                if types_arr.is_empty() {
                    return Err(Verdict::reject("empty inductive block"));
                }
                let is_unsafe = types_arr.iter().any(|t| {
                    t.get("isUnsafe")
                        .and_then(|v| v.as_bool().ok())
                        .unwrap_or(false)
                });
                if is_unsafe {
                    let mut names = Vec::new();
                    for key in ["types", "ctors", "recs"] {
                        if let Some(arr) = data.get(key).and_then(|v| v.as_arr().ok()) {
                            for item in arr {
                                names.push(k.lookup_exp_name(item.req("name")?.as_u32()?)?);
                            }
                        }
                    }
                    decls.push(ParsedDecl::Unsafe {
                        names,
                        reason: "unsafe inductive declaration".to_string(),
                    });
                    return Ok(());
                }
                let mut types = Vec::with_capacity(types_arr.len());
                let mut all_names = Vec::new();
                for t in types_arr {
                    let name = k.lookup_exp_name(t.req("name")?.as_u32()?)?;
                    let params = parse_level_params(k, t.req("levelParams")?.as_arr()?)?;
                    let ty = k.lookup_exp_term(t.req("type")?.as_u32()?)?;
                    let mut all = Vec::new();
                    for x in t.req("all")?.as_arr()? {
                        all.push(k.lookup_exp_name(x.as_u32()?)?);
                    }
                    let mut ctor_names = Vec::new();
                    for x in t.req("ctors")?.as_arr()? {
                        ctor_names.push(k.lookup_exp_name(x.as_u32()?)?);
                    }
                    all_names.push(name);
                    let flags = if t.get("isImpredicative").is_some() {
                        Some([
                            t.req("isImpredicative")?.as_bool()?,
                            t.req("isK")?.as_bool()?,
                            t.req("hasProjections")?.as_bool()?,
                            t.req("hasEta")?.as_bool()?,
                            t.req("hasLargeElim")?.as_bool()?,
                        ])
                    } else {
                        None
                    };
                    types.push(IndTypeItem {
                        name,
                        params,
                        ty,
                        all,
                        ctors: ctor_names,
                        num_params: t.req("numParams")?.as_u32()?,
                        num_indices: t.req("numIndices")?.as_u32()?,
                        num_nested: t.req("numNested")?.as_u32()?,
                        is_rec: t.req("isRec")?.as_bool()?,
                        is_reflexive: t
                            .get("isReflexive")
                            .and_then(|v| v.as_bool().ok())
                            .unwrap_or(false),
                        flags,
                    });
                }
                let ctors_arr = data.req("ctors")?.as_arr()?;
                let mut ctors = Vec::with_capacity(ctors_arr.len());
                for c in ctors_arr {
                    let name = k.lookup_exp_name(c.req("name")?.as_u32()?)?;
                    let params = parse_level_params(k, c.req("levelParams")?.as_arr()?)?;
                    let ty = k.lookup_exp_term(c.req("type")?.as_u32()?)?;
                    let induct = k.lookup_exp_name(c.req("induct")?.as_u32()?)?;
                    all_names.push(name);
                    ctors.push(IndCtorItem {
                        name,
                        params,
                        ty,
                        induct,
                        cidx: c.req("cidx")?.as_u32()?,
                        num_params: c.req("numParams")?.as_u32()?,
                        num_fields: c.req("numFields")?.as_u32()?,
                    });
                }
                let recs_arr = data.req("recs")?.as_arr()?;
                let mut recs = Vec::with_capacity(recs_arr.len());
                for r in recs_arr {
                    let name = k.lookup_exp_name(r.req("name")?.as_u32()?)?;
                    let params = parse_level_params(k, r.req("levelParams")?.as_arr()?)?;
                    let ty = k.lookup_exp_term(r.req("type")?.as_u32()?)?;
                    let mut all = Vec::new();
                    for x in r.req("all")?.as_arr()? {
                        all.push(k.lookup_exp_name(x.as_u32()?)?);
                    }
                    let rules_arr = r.req("rules")?.as_arr()?;
                    let mut rules = Vec::with_capacity(rules_arr.len());
                    for rule in rules_arr {
                        rules.push(IndRecRuleItem {
                            ctor: k.lookup_exp_name(rule.req("ctor")?.as_u32()?)?,
                            nfields: rule.req("nfields")?.as_u32()?,
                            rhs: k.lookup_exp_term(rule.req("rhs")?.as_u32()?)?,
                        });
                    }
                    all_names.push(name);
                    recs.push(IndRecItem {
                        name,
                        params,
                        ty,
                        all,
                        num_params: r.req("numParams")?.as_u32()?,
                        num_indices: r.req("numIndices")?.as_u32()?,
                        num_motives: r.req("numMotives")?.as_u32()?,
                        num_minors: r.req("numMinors")?.as_u32()?,
                        k: r.req("k")?.as_bool()?,
                        rules,
                    });
                }
                decls.push(ParsedDecl::Inductive {
                    types,
                    ctors,
                    recs,
                    all_names,
                    raw_json: data.clone(),
                });
                Ok(())
            }
            "quot" => {
                let kind = data.req("kind")?.as_str()?.to_owned();
                let name = k.lookup_exp_name(data.req("name")?.as_u32()?)?;
                let lp_arr = data.req("levelParams")?.as_arr()?;
                let mut params = Vec::with_capacity(lp_arr.len());
                for x in lp_arr {
                    params.push(k.lookup_exp_name(x.as_u32()?)?);
                }
                let ty = k.lookup_exp_term(data.req("type")?.as_u32()?)?;
                decls.push(ParsedDecl::Quot {
                    kind,
                    name,
                    params,
                    ty,
                    raw_json: data.clone(),
                });
                Ok(())
            }
            _ => Err(Verdict::decline(format!(
                "unsupported declaration kind '{kind_str}'"
            ))),
        },
    )?;
    Ok(decls)
}

/// Extract all constant/projection dependencies and literal flags from a slice of `ExprId`s.
struct ExprDepCollector {
    visited: HashSet<ExprId>,
    stack: Vec<ExprId>,
}

impl ExprDepCollector {
    fn new() -> Self {
        Self {
            visited: HashSet::with_capacity(256),
            stack: Vec::with_capacity(256),
        }
    }

    fn collect(
        &mut self,
        k: &Kernel,
        roots: &[ExprId],
        out_deps: &mut BTreeSet<NameId>,
    ) -> (bool, bool) {
        self.visited.clear();
        self.stack.clear();
        for &r in roots {
            if r != 0 {
                self.stack.push(r);
            }
        }
        let mut uses_nat = false;
        let mut uses_str = false;
        while let Some(id) = self.stack.pop() {
            if !self.visited.insert(id) {
                continue;
            }
            let n = k.node(id);
            match n.tag {
                TermTag::Const => {
                    out_deps.insert(n.a);
                }
                TermTag::Proj => {
                    out_deps.insert(n.a);
                    self.stack.push(n.c);
                }
                TermTag::App | TermTag::Lam | TermTag::Pi => {
                    self.stack.push(n.a);
                    self.stack.push(n.b);
                }
                TermTag::Let => {
                    self.stack.push(n.a);
                    self.stack.push(n.b);
                    self.stack.push(n.c);
                }
                TermTag::Annot => {
                    self.stack.push(n.a);
                }
                TermTag::NatLit => {
                    uses_nat = true;
                }
                TermTag::StrLit | TermTag::ByteArrayLit => {
                    uses_str = true;
                }
                TermTag::Bound | TermTag::Sort => {}
            }
        }
        (uses_nat, uses_str)
    }
}

fn lookup_dotted_name(k: &Kernel, parts: &[&[u8]]) -> Option<NameId> {
    let mut cur = 0u32;
    for p in parts {
        cur = k.names.lookup_str(cur, p)?;
    }
    Some(cur)
}

fn add_implicit_prelude_deps(
    k: &Kernel,
    uses_nat: bool,
    uses_str: bool,
    deps: &mut BTreeSet<NameId>,
    has_missing_prelude: &mut bool,
) {
    if uses_nat || uses_str {
        const NAT_PATHS: &[&[&[u8]]] = &[&[b"Nat"], &[b"Nat", b"zero"], &[b"Nat", b"succ"]];
        for path in NAT_PATHS {
            if let Some(id) = lookup_dotted_name(k, path) {
                deps.insert(id);
            } else {
                *has_missing_prelude = true;
            }
        }
    }
    if uses_str {
        if k.export_version >= (3, 2) {
            for path in [&[b"String".as_slice()][..], &[b"ByteArray".as_slice()][..]] {
                if let Some(id) = lookup_dotted_name(k, path) {
                    deps.insert(id);
                }
            }
        } else {
            const STR_PATHS: &[&[&[u8]]] = &[
                &[b"String"],
                &[b"Char"],
                &[b"List"],
                &[b"List", b"nil"],
                &[b"List", b"cons"],
                &[b"Char", b"ofNat"],
                &[b"String", b"ofList"],
            ];
            for path in STR_PATHS {
                if let Some(id) = lookup_dotted_name(k, path) {
                    deps.insert(id);
                } else {
                    *has_missing_prelude = true;
                }
            }
        }
    }
}

fn verified_item_sig(
    k: &Kernel,
    hasher: &mut CanonicalHasher,
    name: NameId,
    params: &[NameId],
    ty: ExprId,
) -> Hash256 {
    let mut h = Hasher::new();
    h.update(b"VSIG");
    h.update(&hasher.hash_name(&k.names, name));
    h.update(&hasher.hash_name_list(&k.names, params));
    h.update(&hasher.hash_expr(k, ty));
    h.finalize()
}

fn hash_dep_list(
    k: &Kernel,
    hasher: &mut CanonicalHasher,
    deps: &BTreeSet<NameId>,
    base_exposed: Option<&HashMap<NameId, Hash256>>,
    local_exposed: &HashMap<NameId, Hash256>,
    h: &mut Hasher,
) -> bool {
    // Sort deterministically by canonical name hash (never by slab ID or export ID!).
    let mut keyed: Vec<(Hash256, NameId)> = deps
        .iter()
        .map(|&d| (hasher.hash_name(&k.names, d), d))
        .collect();
    keyed.sort_unstable_by_key(|(nh, _)| *nh);

    h.update(&(keyed.len() as u32).to_le_bytes());
    let mut has_invalid = false;
    for (nh, dep_id) in keyed {
        h.update(&nh);
        if let Some(eh) = local_exposed
            .get(&dep_id)
            .or_else(|| base_exposed.and_then(|b| b.get(&dep_id)))
        {
            h.update(&[1u8]);
            h.update(eh);
        } else {
            has_invalid = true;
            h.update(&[0u8; 33]);
        }
    }
    has_invalid
}

#[inline]
fn mark_taken(base: Option<&HashSet<NameId>>, local: &mut HashSet<NameId>, id: NameId) -> bool {
    if id == 0 || base.is_some_and(|b| b.contains(&id)) {
        return false;
    }
    local.insert(id)
}

/// Compute topological `sig_hash`, `body_hash`, and `exposed_hash` for every declaration in `decls`.
///
/// Early-cutoff exposure contract:
/// - `Theorem` and `Opaque` expose `sig_hash` to downstream deps.
/// - `Def` (including `@[irreducible]` `Def`s!), `Inductive`, `Quot`, and `Axiom` expose `body_hash`.
pub fn compute_topo_hashes(
    k: &Kernel,
    hasher: &mut CanonicalHasher,
    base_exposed: Option<&HashMap<NameId, Hash256>>,
    base_taken: Option<&HashSet<NameId>>,
    decls: &[ParsedDecl],
) -> Vec<ComputedDecl> {
    let mut exposed_map: HashMap<NameId, Hash256> = HashMap::with_capacity(decls.len() * 2);
    let mut taken: HashSet<NameId> = HashSet::with_capacity(decls.len() * 2);
    let mut collector = ExprDepCollector::new();
    let mut out = Vec::with_capacity(decls.len());

    for decl in decls {
        match decl {
            ParsedDecl::Constant {
                kind,
                name,
                params,
                ty,
                value,
                hint,
                ..
            } => {
                let duplicate_or_anon = !mark_taken(base_taken, &mut taken, *name);
                let mut sig_deps = BTreeSet::new();
                let mut missing_prelude = false;
                let (nat_s, str_s) = collector.collect(k, &[*ty], &mut sig_deps);
                add_implicit_prelude_deps(k, nat_s, str_s, &mut sig_deps, &mut missing_prelude);

                let mut body_deps = sig_deps.clone();
                if let Some(val) = value {
                    let (nat_b, str_b) = collector.collect(k, &[*val], &mut body_deps);
                    add_implicit_prelude_deps(
                        k,
                        nat_b,
                        str_b,
                        &mut body_deps,
                        &mut missing_prelude,
                    );
                }

                let mut sh = Hasher::new();
                sh.update(match kind {
                    DeclKind::Def => b"DEF_SIG",
                    DeclKind::Thm => b"THM_SIG",
                    DeclKind::Opaque => b"OPQ_SIG",
                    DeclKind::Axiom => b"AXM_SIG",
                });
                sh.update(&hasher.hash_name(&k.names, *name));
                sh.update(&hasher.hash_name_list(&k.names, params));
                sh.update(&hasher.hash_expr(k, *ty));
                let inv_sig =
                    hash_dep_list(k, hasher, &sig_deps, base_exposed, &exposed_map, &mut sh);
                let sig_hash = sh.finalize();

                let mut bh = Hasher::new();
                bh.update(match kind {
                    DeclKind::Def => b"DEF_BDY",
                    DeclKind::Thm => b"THM_BDY",
                    DeclKind::Opaque => b"OPQ_BDY",
                    DeclKind::Axiom => b"AXM_BDY",
                });
                bh.update(&sig_hash);
                if *kind == DeclKind::Def {
                    bh.update(&hint.to_le_bytes());
                }
                if let Some(val) = value {
                    bh.update(&hasher.hash_expr(k, *val));
                }
                let inv_body =
                    hash_dep_list(k, hasher, &body_deps, base_exposed, &exposed_map, &mut bh);
                let body_hash = bh.finalize();

                let exposed_hash = match kind {
                    DeclKind::Thm | DeclKind::Opaque => sig_hash,
                    // Def (including @[irreducible] Defs with HINT_OPAQUE) and Axiom expose body_hash!
                    DeclKind::Def | DeclKind::Axiom => body_hash,
                };
                if !duplicate_or_anon {
                    exposed_map.insert(*name, exposed_hash);
                }
                let vsig = verified_item_sig(k, hasher, *name, params, *ty);
                out.push(ComputedDecl {
                    sig_hash,
                    body_hash,
                    exposed_hash,
                    direct_sig_deps: sig_deps.into_iter().collect(),
                    direct_body_deps: body_deps.into_iter().collect(),
                    has_invalid_dep: missing_prelude || inv_sig || inv_body,
                    duplicate_or_anon,
                    item_sigs: vec![(*name, vsig)],
                });
            }
            ParsedDecl::Inductive {
                types,
                ctors,
                recs,
                all_names,
                ..
            } => {
                let mut duplicate_or_anon = false;
                let mut block_names = HashSet::with_capacity(all_names.len());
                for &nid in all_names {
                    if !mark_taken(base_taken, &mut taken, nid) {
                        duplicate_or_anon = true;
                    }
                    block_names.insert(nid);
                }
                let mut roots = Vec::with_capacity(types.len() + ctors.len() + recs.len() * 2);
                for t in types {
                    roots.push(t.ty);
                }
                for c in ctors {
                    roots.push(c.ty);
                }
                for r in recs {
                    roots.push(r.ty);
                    for rule in &r.rules {
                        roots.push(rule.rhs);
                    }
                }
                let mut ext_deps = BTreeSet::new();
                let mut missing_prelude = false;
                let (uses_nat, uses_str) = collector.collect(k, &roots, &mut ext_deps);
                add_implicit_prelude_deps(
                    k,
                    uses_nat,
                    uses_str,
                    &mut ext_deps,
                    &mut missing_prelude,
                );
                // Remove intra-block self references before hashing external deps.
                ext_deps.retain(|d| !block_names.contains(d));

                let mut bh = Hasher::new();
                bh.update(b"IND_BLK");
                bh.update(&(types.len() as u32).to_le_bytes());
                for t in types {
                    bh.update(&hasher.hash_name(&k.names, t.name));
                    bh.update(&hasher.hash_name_list(&k.names, &t.params));
                    bh.update(&hasher.hash_expr(k, t.ty));
                    bh.update(&hasher.hash_name_list(&k.names, &t.all));
                    bh.update(&hasher.hash_name_list(&k.names, &t.ctors));
                    bh.update(&t.num_params.to_le_bytes());
                    bh.update(&t.num_indices.to_le_bytes());
                    bh.update(&t.num_nested.to_le_bytes());
                    bh.update(&[t.is_rec as u8, t.is_reflexive as u8]);
                    if let Some(f) = t.flags {
                        bh.update(&[
                            1u8, f[0] as u8, f[1] as u8, f[2] as u8, f[3] as u8, f[4] as u8,
                        ]);
                    }
                }
                bh.update(&(ctors.len() as u32).to_le_bytes());
                for c in ctors {
                    bh.update(&hasher.hash_name(&k.names, c.name));
                    bh.update(&hasher.hash_name_list(&k.names, &c.params));
                    bh.update(&hasher.hash_expr(k, c.ty));
                    bh.update(&hasher.hash_name(&k.names, c.induct));
                    bh.update(&c.cidx.to_le_bytes());
                    bh.update(&c.num_params.to_le_bytes());
                    bh.update(&c.num_fields.to_le_bytes());
                }
                bh.update(&(recs.len() as u32).to_le_bytes());
                for r in recs {
                    bh.update(&hasher.hash_name(&k.names, r.name));
                    bh.update(&hasher.hash_name_list(&k.names, &r.params));
                    bh.update(&hasher.hash_expr(k, r.ty));
                    bh.update(&hasher.hash_name_list(&k.names, &r.all));
                    bh.update(&r.num_params.to_le_bytes());
                    bh.update(&r.num_indices.to_le_bytes());
                    bh.update(&r.num_motives.to_le_bytes());
                    bh.update(&r.num_minors.to_le_bytes());
                    bh.update(&[r.k as u8]);
                    bh.update(&(r.rules.len() as u32).to_le_bytes());
                    for rule in &r.rules {
                        bh.update(&hasher.hash_name(&k.names, rule.ctor));
                        bh.update(&rule.nfields.to_le_bytes());
                        bh.update(&hasher.hash_expr(k, rule.rhs));
                    }
                }
                let inv = hash_dep_list(k, hasher, &ext_deps, base_exposed, &exposed_map, &mut bh);
                let body_hash = bh.finalize();

                if !duplicate_or_anon {
                    for &nid in all_names {
                        exposed_map.insert(nid, body_hash);
                    }
                }
                let mut item_sigs = Vec::with_capacity(all_names.len());
                for t in types {
                    item_sigs.push((
                        t.name,
                        verified_item_sig(k, hasher, t.name, &t.params, t.ty),
                    ));
                }
                for c in ctors {
                    item_sigs.push((
                        c.name,
                        verified_item_sig(k, hasher, c.name, &c.params, c.ty),
                    ));
                }
                for r in recs {
                    item_sigs.push((
                        r.name,
                        verified_item_sig(k, hasher, r.name, &r.params, r.ty),
                    ));
                }
                let deps_vec: Vec<NameId> = ext_deps.into_iter().collect();
                out.push(ComputedDecl {
                    sig_hash: body_hash,
                    body_hash,
                    exposed_hash: body_hash,
                    direct_sig_deps: deps_vec.clone(),
                    direct_body_deps: deps_vec,
                    has_invalid_dep: missing_prelude || inv,
                    duplicate_or_anon,
                    item_sigs,
                });
            }
            ParsedDecl::Quot {
                kind,
                name,
                params,
                ty,
                ..
            } => {
                let duplicate_or_anon = !mark_taken(base_taken, &mut taken, *name);
                let mut deps = BTreeSet::new();
                let mut missing_prelude = false;
                let (uses_nat, uses_str) = collector.collect(k, &[*ty], &mut deps);
                add_implicit_prelude_deps(k, uses_nat, uses_str, &mut deps, &mut missing_prelude);
                // Quot depends structurally on Eq / Eq.refl and prior Quot declarations.
                const EQ_PATHS: &[&[&[u8]]] = &[&[b"Eq"], &[b"Eq", b"refl"]];
                for path in EQ_PATHS {
                    if let Some(id) = lookup_dotted_name(k, path) {
                        deps.insert(id);
                    } else {
                        missing_prelude = true;
                    }
                }
                if kind != "type" {
                    if let Some(qid) = lookup_dotted_name(k, &[b"Quot"]) {
                        deps.insert(qid);
                    } else {
                        missing_prelude = true;
                    }
                }
                if matches!(kind.as_str(), "lift" | "ind") {
                    if let Some(qmk) = lookup_dotted_name(k, &[b"Quot", b"mk"]) {
                        deps.insert(qmk);
                    } else {
                        missing_prelude = true;
                    }
                }

                let mut sh = Hasher::new();
                sh.update(b"QUOT_SIG");
                sh.update(&(kind.len() as u32).to_le_bytes());
                sh.update(kind.as_bytes());
                sh.update(&hasher.hash_name(&k.names, *name));
                sh.update(&hasher.hash_name_list(&k.names, params));
                sh.update(&hasher.hash_expr(k, *ty));
                let inv = hash_dep_list(k, hasher, &deps, base_exposed, &exposed_map, &mut sh);
                let sig_hash = sh.finalize();

                if !duplicate_or_anon {
                    exposed_map.insert(*name, sig_hash);
                }
                let vsig = verified_item_sig(k, hasher, *name, params, *ty);
                let deps_vec: Vec<NameId> = deps.into_iter().collect();
                out.push(ComputedDecl {
                    sig_hash,
                    body_hash: sig_hash,
                    exposed_hash: sig_hash,
                    direct_sig_deps: deps_vec.clone(),
                    direct_body_deps: deps_vec,
                    has_invalid_dep: missing_prelude || inv,
                    duplicate_or_anon,
                    item_sigs: vec![(*name, vsig)],
                });
            }
            ParsedDecl::Unsafe { names, .. } => {
                let mut duplicate_or_anon = false;
                for &nid in names {
                    if !mark_taken(base_taken, &mut taken, nid) {
                        duplicate_or_anon = true;
                    }
                }
                let zero = [0u8; 32];
                out.push(ComputedDecl {
                    sig_hash: zero,
                    body_hash: zero,
                    exposed_hash: zero,
                    direct_sig_deps: Vec::new(),
                    direct_body_deps: Vec::new(),
                    has_invalid_dep: true,
                    duplicate_or_anon,
                    item_sigs: Vec::new(),
                });
            }
        }
    }
    out
}

/// Propagate exact transitive axiom sets in topological order across the declaration DAG.
/// Note: even when a `Theorem`/`Opaque` proof edit triggers early cutoff (skipping downstream
/// TCB re-checking), transitive axioms still propagate across `direct_body_deps` so reports
/// remain 100% identical to `CheckCold(E)`.
pub fn compute_transitive_axioms(
    base: Option<&HashMap<NameId, BTreeSet<NameId>>>,
    decls: &[ParsedDecl],
    computed: &[ComputedDecl],
) -> HashMap<NameId, BTreeSet<NameId>> {
    let mut ax_map: HashMap<NameId, BTreeSet<NameId>> = match base {
        Some(m) => m.clone(),
        None => HashMap::with_capacity(decls.len() * 2),
    };
    extend_transitive_axioms_in_place(&mut ax_map, decls, computed);
    ax_map
}

/// Extend an existing transitive-axiom map in place for newly appended declarations (`CheckAppend`).
pub fn extend_transitive_axioms_in_place(
    ax_map: &mut HashMap<NameId, BTreeSet<NameId>>,
    decls: &[ParsedDecl],
    computed: &[ComputedDecl],
) {
    for (decl, comp) in decls.iter().zip(computed.iter()) {
        let mut set = BTreeSet::new();
        for &dep in &comp.direct_body_deps {
            if let Some(dep_ax) = ax_map.get(&dep) {
                set.extend(dep_ax.iter().copied());
            }
        }
        match decl {
            ParsedDecl::Constant {
                kind: DeclKind::Axiom,
                name,
                ..
            } => {
                set.insert(*name);
                ax_map.insert(*name, set);
            }
            ParsedDecl::Constant { name, .. } | ParsedDecl::Quot { name, .. } => {
                ax_map.insert(*name, set);
            }
            ParsedDecl::Inductive { all_names, .. } => {
                for &nid in all_names {
                    ax_map.insert(nid, set.clone());
                }
            }
            ParsedDecl::Unsafe { .. } => {}
        }
    }
}
