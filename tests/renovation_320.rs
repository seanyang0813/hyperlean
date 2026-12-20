//! Comprehensive end-to-end tests for Lean v4.38.0-rc1 kernel logic renovation
//! (`lean4#14977`) and NDJSON export format `3.2.0`:
//! - Per-inductive feature flags (`isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim`) (`#16595`)
//! - Optional `isReflexive` and empty recursor `rules: []` when `!hasLargeElim`
//! - Complete universe level comparison (`#15198`)
//! - Extended eta rules: unit-like eta (incl. nested & `S22` memoization), partial ctor eta,
//!   partial recursor eta, and proof-major eta without normalizing proofs (`#15371`–`#15374`, `#16896`)
//! - Proof-irrelevance ordering before `whnf_core` (`#15103`)
//! - Quotients living strictly in `Sort (max 1 u)` in `3.2.0` (`#15023`) while preserving `3.1.0` compat
//! - Byte array literals (`byteArrayVal`), `ByteArray.size`, `ByteArray.getAsNat!`,
//!   `ByteArray.data` projection, `String.toByteArray` UTF-8 projection (`#16917`)
//! - Strict `natVal` (`0|[1-9][0-9]*`) and strict valid Unicode checks (`#16877`)

use hyperlean::inc::check_cold;
use std::cell::RefCell;

fn assert_accept(name: &str, text: &str) {
    let r1 = check_cold(text.as_bytes(), 1);
    assert_eq!(
        r1.exit_code(),
        0,
        "expected ACCEPT (-j 1) for '{name}', got {:?}",
        r1.verdict
    );
    let r2 = check_cold(text.as_bytes(), 2);
    assert_eq!(
        r2.exit_code(),
        0,
        "expected ACCEPT (-j 2) for '{name}', got {:?}",
        r2.verdict
    );
}

fn assert_reject(name: &str, text: &str) {
    let r1 = check_cold(text.as_bytes(), 1);
    assert_eq!(
        r1.exit_code(),
        1,
        "expected REJECT (-j 1) for '{name}', got {:?}",
        r1.verdict
    );
    let r2 = check_cold(text.as_bytes(), 2);
    assert_eq!(
        r2.exit_code(),
        1,
        "expected REJECT (-j 2) for '{name}', got {:?}",
        r2.verdict
    );
}

struct BuilderState {
    lines: Vec<String>,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
}

/// Minimal NDJSON export builder for readable, self-contained 3.2.0 / 3.1.0 test cases.
struct ExportBuilder {
    st: RefCell<BuilderState>,
}

impl ExportBuilder {
    fn new(version: &str) -> Self {
        Self {
            st: RefCell::new(BuilderState {
                lines: vec![format!(
                    r#"{{"meta":{{"format":{{"version":"{version}"}}}}}}"#
                )],
                next_name: 1,
                next_level: 1,
                next_expr: 0,
            }),
        }
    }

    fn name(&self, pre: u32, s: &str) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_name;
        st.next_name += 1;
        st.lines.push(format!(
            r#"{{"in":{id},"str":{{"pre":{pre},"str":"{s}"}}}}"#
        ));
        id
    }

    fn raw_line(&self, s: impl Into<String>) {
        self.st.borrow_mut().lines.push(s.into());
    }

    fn succ(&self, l: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_level;
        st.next_level += 1;
        st.lines.push(format!(r#"{{"il":{id},"succ":{l}}}"#));
        id
    }

    fn max(&self, a: u32, b: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_level;
        st.next_level += 1;
        st.lines.push(format!(r#"{{"il":{id},"max":[{a},{b}]}}"#));
        id
    }

    fn imax(&self, a: u32, b: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_level;
        st.next_level += 1;
        st.lines.push(format!(r#"{{"il":{id},"imax":[{a},{b}]}}"#));
        id
    }

    fn param(&self, name: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_level;
        st.next_level += 1;
        st.lines.push(format!(r#"{{"il":{id},"param":{name}}}"#));
        id
    }

    fn sort(&self, l: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines.push(format!(r#"{{"ie":{id},"sort":{l}}}"#));
        id
    }

    fn bvar(&self, i: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines.push(format!(r#"{{"ie":{id},"bvar":{i}}}"#));
        id
    }

    fn cnst(&self, name: u32, us: &[u32]) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        let us_s = us
            .iter()
            .map(|u| u.to_string())
            .collect::<Vec<_>>()
            .join(",");
        st.lines.push(format!(
            r#"{{"ie":{id},"const":{{"name":{name},"us":[{us_s}]}}}}"#
        ));
        id
    }

    fn app(&self, f: u32, a: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines
            .push(format!(r#"{{"ie":{id},"app":{{"fn":{f},"arg":{a}}}}}"#));
        id
    }

    fn pi(&self, name: u32, ty: u32, body: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines.push(format!(
            r#"{{"ie":{id},"forallE":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"default"}}}}"#
        ));
        id
    }

    fn lam(&self, name: u32, ty: u32, body: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines.push(format!(
            r#"{{"ie":{id},"lam":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"default"}}}}"#
        ));
        id
    }

    fn proj(&self, type_name: u32, idx: u32, s: u32) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines.push(format!(
            r#"{{"ie":{id},"proj":{{"typeName":{type_name},"idx":{idx},"struct":{s}}}}}"#
        ));
        id
    }

    fn nat_lit(&self, raw: &str) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines.push(format!(r#"{{"ie":{id},"natVal":"{raw}"}}"#));
        id
    }

    fn str_lit(&self, raw_json_escaped: &str) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines
            .push(format!(r#"{{"ie":{id},"strVal":"{raw_json_escaped}"}}"#));
        id
    }

    fn byte_array_lit(&self, raw_json_escaped: &str) -> u32 {
        let mut st = self.st.borrow_mut();
        let id = st.next_expr;
        st.next_expr += 1;
        st.lines.push(format!(
            r#"{{"ie":{id},"byteArrayVal":"{raw_json_escaped}"}}"#
        ));
        id
    }

    fn add_eq(&self) -> (u32, u32, u32) {
        let n_u = self.name(0, "u");
        let n_u1 = self.name(0, "u_1");
        let n_eq = self.name(0, "Eq");
        let n_refl = self.name(n_eq, "refl");
        let n_rec = self.name(n_eq, "rec");
        let lu = self.param(n_u);
        let lu1 = self.param(n_u1);
        let prop = self.sort(0);
        let sort_u = self.sort(lu);
        let sort_u1 = self.sort(lu1);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let b3 = self.bvar(3);

        // Eq.{u} : (α : Sort u) → (a : α) → α → Prop
        let eq_t2 = self.pi(0, b1, prop);
        let eq_t1 = self.pi(0, b0, eq_t2);
        let eq_ty = self.pi(0, sort_u, eq_t1);

        // Eq.refl.{u} : (α : Sort u) → (a : α) → Eq.{u} α a a
        let eq_c = self.cnst(n_eq, &[lu]);
        let eq_b1 = self.app(eq_c, b1);
        let eq_b1_b0 = self.app(eq_b1, b0);
        let eq_b1_b0_b0 = self.app(eq_b1_b0, b0);
        let refl_t1 = self.pi(0, b0, eq_b1_b0_b0);
        let refl_ty = self.pi(0, sort_u, refl_t1);

        // Eq.rec.{u_1, u} : (α : Sort u) → (a : α) → (motive : (x : α) → Eq α a x → Sort u_1) →
        //                   motive a (Eq.refl α a) → (x : α) → (h : Eq α a x) → motive x h
        // Motive domain under (α:b1, a:b0): (x : α) → Eq α a x → Sort u_1
        let eq_b2 = self.app(eq_c, b2);
        let eq_b2_b1 = self.app(eq_b2, b1);
        let eq_b2_b1_b0 = self.app(eq_b2_b1, b0);
        let mot_inner = self.pi(0, eq_b2_b1_b0, sort_u1);
        let mot_dom = self.pi(0, b1, mot_inner);

        // Minor domain under (α:b2, a:b1, m:b0): m a (Eq.refl α a)
        let refl_c = self.cnst(n_refl, &[lu]);
        let refl_b2_b1 = self.app(self.app(refl_c, b2), b1);
        let m_a = self.app(b0, b1);
        let minor_dom = self.app(m_a, refl_b2_b1);

        // Result under (α:b3, a:b2, m:b1, r:b0): (x : α) → (h : Eq α a x) → m x h
        // Under (α:b4, a:b3, m:b2, r:b1, x:b0): Eq α a x
        let b4 = self.bvar(4);
        let eq_b4_b3_b0 = self.app(self.app(self.app(eq_c, b4), b3), b0);
        // Under (α:b5, a:b4, m:b3, r:b2, x:b1, h:b0): m x h = b3 b1 b0
        let m_x_h = self.app(self.app(b3, b1), b0);
        let rec_r2 = self.pi(0, eq_b4_b3_b0, m_x_h);
        let rec_r1 = self.pi(0, b3, rec_r2);
        let rec_p4 = self.pi(0, minor_dom, rec_r1);
        let rec_p3 = self.pi(0, mot_dom, rec_p4);
        let rec_p2 = self.pi(0, b0, rec_p3);
        let rec_ty = self.pi(0, sort_u, rec_p2);

        // Rule rhs: fun α a m r => r
        let rhs3 = self.lam(0, minor_dom, b0);
        let rhs2 = self.lam(0, mot_dom, rhs3);
        let rhs1 = self.lam(0, b0, rhs2);
        let rhs = self.lam(0, sort_u, rhs1);

        self.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_eq},"levelParams":[{n_u}],"type":{eq_ty},"numParams":2,"numIndices":1,"all":[{n_eq}],"ctors":[{n_refl}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":true,"hasProjections":false,"hasEta":false,"hasLargeElim":true}}],"ctors":[{{"name":{n_refl},"levelParams":[{n_u}],"type":{refl_ty},"induct":{n_eq},"cidx":0,"numParams":2,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u1},{n_u}],"type":{rec_ty},"all":[{n_eq}],"numParams":2,"numIndices":1,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_refl},"nfields":0,"rhs":{rhs}}}],"k":true,"isUnsafe":false}}]}}}}"#
        ));
        (n_eq, n_refl, n_rec)
    }

    fn add_true(&self) -> (u32, u32, u32) {
        let n_u = self.name(0, "u");
        let n_true = self.name(0, "True");
        let n_intro = self.name(n_true, "intro");
        let n_rec = self.name(n_true, "rec");
        let lu = self.param(n_u);
        let prop = self.sort(0);
        let sort_u = self.sort(lu);
        let b0 = self.bvar(0);
        let true_c = self.cnst(n_true, &[]);
        let intro_c = self.cnst(n_intro, &[]);

        // motive : True → Sort u
        let mot_dom = self.pi(0, true_c, sort_u);
        // minor : m True.intro
        let minor_dom = self.app(b0, intro_c);
        // result : (t : True) → m t  (under motive:b2, minor:b1, t:b0)
        let b2 = self.bvar(2);
        let m_t = self.app(b2, b0);
        let res = self.pi(0, true_c, m_t);
        let rec_ty = self.pi(0, mot_dom, self.pi(0, minor_dom, res));
        let rhs = self.lam(0, mot_dom, self.lam(0, minor_dom, b0));

        self.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_true},"levelParams":[],"type":{prop},"numParams":0,"numIndices":0,"all":[{n_true}],"ctors":[{n_intro}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_intro},"levelParams":[],"type":{true_c},"induct":{n_true},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_true}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_intro},"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        (n_true, n_intro, n_rec)
    }

    fn add_bool(&self) -> (u32, u32, u32) {
        let n_u = self.name(0, "u");
        let n_bool = self.name(0, "Bool");
        let n_false = self.name(n_bool, "false");
        let n_true = self.name(n_bool, "true");
        let n_rec = self.name(n_bool, "rec");
        let l1 = self.succ(0);
        let lu = self.param(n_u);
        let type0 = self.sort(l1);
        let sort_u = self.sort(lu);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b3 = self.bvar(3);
        let bool_c = self.cnst(n_bool, &[]);
        let false_c = self.cnst(n_false, &[]);
        let true_c = self.cnst(n_true, &[]);

        let mot_dom = self.pi(0, bool_c, sort_u);
        let m_false = self.app(b0, false_c);
        let m_true = self.app(b1, true_c);
        let m_t = self.app(b3, b0);
        let res = self.pi(0, bool_c, m_t);
        let rec_ty = self.pi(0, mot_dom, self.pi(0, m_false, self.pi(0, m_true, res)));
        let rhs_f = self.lam(0, mot_dom, self.lam(0, m_false, self.lam(0, m_true, b1)));
        let rhs_t = self.lam(0, mot_dom, self.lam(0, m_false, self.lam(0, m_true, b0)));

        self.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_bool},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_bool}],"ctors":[{n_false},{n_true}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true}}],"ctors":[{{"name":{n_false},"levelParams":[],"type":{bool_c},"induct":{n_bool},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}},{{"name":{n_true},"levelParams":[],"type":{bool_c},"induct":{n_bool},"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_bool}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"rules":[{{"ctor":{n_false},"nfields":0,"rhs":{rhs_f}}},{{"ctor":{n_true},"nfields":0,"rhs":{rhs_t}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        (n_bool, n_false, n_true)
    }

    fn add_unit(&self, name: &str, has_eta: bool) -> (u32, u32, u32) {
        let n_u = self.name(0, "u");
        let n_ty = self.name(0, name);
        let n_mk = self.name(n_ty, "mk");
        let n_rec = self.name(n_ty, "rec");
        let l1 = self.succ(0);
        let lu = self.param(n_u);
        let type0 = self.sort(l1);
        let sort_u = self.sort(lu);
        let b0 = self.bvar(0);
        let b2 = self.bvar(2);
        let ty_c = self.cnst(n_ty, &[]);
        let mk_c = self.cnst(n_mk, &[]);

        let mot_dom = self.pi(0, ty_c, sort_u);
        let minor_dom = self.app(b0, mk_c);
        let m_t = self.app(b2, b0);
        let res = self.pi(0, ty_c, m_t);
        let rec_ty = self.pi(0, mot_dom, self.pi(0, minor_dom, res));
        let rhs = self.lam(0, mot_dom, self.lam(0, minor_dom, b0));

        self.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ty},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_ty}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":{has_eta},"hasLargeElim":true}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{ty_c},"induct":{n_ty},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_ty}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        (n_ty, n_mk, n_rec)
    }

    fn finish(self) -> String {
        self.st.into_inner().lines.join("\n") + "\n"
    }
}

#[test]
fn flags_impredicative_and_large_elim_rules() {
    // 1. SBool without large elim: Prop motive and empty rules [] -> ACCEPT
    {
        let b = ExportBuilder::new("3.2.0");
        let n_sb = b.name(0, "SBool");
        let n_t = b.name(n_sb, "t");
        let n_f = b.name(n_sb, "f");
        let n_rec = b.name(n_sb, "rec");
        let l1 = b.succ(0);
        let prop = b.sort(0);
        let type0 = b.sort(l1);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b3 = b.bvar(3);
        let sb_c = b.cnst(n_sb, &[]);
        let t_c = b.cnst(n_t, &[]);
        let f_c = b.cnst(n_f, &[]);
        let mot_dom = b.pi(0, sb_c, prop);
        let m_t = b.app(b0, t_c);
        let m_f = b.app(b1, f_c);
        let res = b.pi(0, sb_c, b.app(b3, b0));
        let rec_ty = b.pi(0, mot_dom, b.pi(0, m_t, b.pi(0, m_f, res)));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_sb},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_sb}],"ctors":[{n_t},{n_f}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":false}}],"ctors":[{{"name":{n_t},"levelParams":[],"type":{sb_c},"induct":{n_sb},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}},{{"name":{n_f},"levelParams":[],"type":{sb_c},"induct":{n_sb},"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[],"type":{rec_ty},"all":[{n_sb}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"rules":[],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        assert_accept("SBool without large elim and empty rules", &b.finish());
    }

    // 2. SBool without large elim but with non-empty rules -> REJECT
    {
        let b = ExportBuilder::new("3.2.0");
        let n_sb = b.name(0, "SBool");
        let n_t = b.name(n_sb, "t");
        let n_rec = b.name(n_sb, "rec");
        let l1 = b.succ(0);
        let prop = b.sort(0);
        let type0 = b.sort(l1);
        let b0 = b.bvar(0);
        let b2 = b.bvar(2);
        let sb_c = b.cnst(n_sb, &[]);
        let t_c = b.cnst(n_t, &[]);
        let mot_dom = b.pi(0, sb_c, prop);
        let m_t = b.app(b0, t_c);
        let res = b.pi(0, sb_c, b.app(b2, b0));
        let rec_ty = b.pi(0, mot_dom, b.pi(0, m_t, res));
        let rhs = b.lam(0, mot_dom, b.lam(0, m_t, b0));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_sb},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_sb}],"ctors":[{n_t}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":false}}],"ctors":[{{"name":{n_t},"levelParams":[],"type":{sb_c},"induct":{n_sb},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[],"type":{rec_ty},"all":[{n_sb}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_t},"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        assert_reject("SBool without large elim with non-empty rules", &b.finish());
    }

    // 3. PredExists: Prop with Type field but isImpredicative=false -> REJECT
    //    ImpExists: same with isImpredicative=true -> ACCEPT
    for (imp, expect_ok) in [(true, true), (false, false)] {
        let b = ExportBuilder::new("3.2.0");
        let n_ex = b.name(0, "MyEx");
        let n_intro = b.name(n_ex, "intro");
        let n_rec = b.name(n_ex, "rec");
        let l1 = b.succ(0);
        let prop = b.sort(0);
        let type0 = b.sort(l1);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let ex_c = b.cnst(n_ex, &[]);
        let intro_c = b.cnst(n_intro, &[]);
        // intro : Type -> MyEx
        let intro_ty = b.pi(0, type0, ex_c);
        let mot_dom = b.pi(0, ex_c, prop);
        let minor_dom = b.pi(0, type0, b.app(b1, b.app(intro_c, b0)));
        let res = b.pi(0, ex_c, b.app(b2, b0));
        let rec_ty = b.pi(0, mot_dom, b.pi(0, minor_dom, res));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ex},"levelParams":[],"type":{prop},"numParams":0,"numIndices":0,"all":[{n_ex}],"ctors":[{n_intro}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":{imp},"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":false}}],"ctors":[{{"name":{n_intro},"levelParams":[],"type":{intro_ty},"induct":{n_ex},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[],"type":{rec_ty},"all":[{n_ex}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        if expect_ok {
            assert_accept("ImpExists with isImpredicative=true", &b.finish());
        } else {
            assert_reject("PredExists with isImpredicative=false", &b.finish());
        }
    }

    // 4. hasEta without hasProjections -> REJECT
    {
        let b = ExportBuilder::new("3.2.0");
        let n_u = b.name(0, "u");
        let n_t = b.name(0, "ENoProj");
        let n_mk = b.name(n_t, "mk");
        let n_rec = b.name(n_t, "rec");
        let l1 = b.succ(0);
        let lu = b.param(n_u);
        let type0 = b.sort(l1);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b2 = b.bvar(2);
        let tc = b.cnst(n_t, &[]);
        let mkc = b.cnst(n_mk, &[]);
        let mot_dom = b.pi(0, tc, sort_u);
        let minor_dom = b.app(b0, mkc);
        let rec_ty = b.pi(0, mot_dom, b.pi(0, minor_dom, b.pi(0, tc, b.app(b2, b0))));
        let rhs = b.lam(0, mot_dom, b.lam(0, minor_dom, b0));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_t},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_t}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{tc},"induct":{n_t},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_t}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        assert_reject("hasEta without hasProjections", &b.finish());
    }
}

#[test]
fn projections_respect_has_projections_flag() {
    for (has_proj, expect_ok) in [(true, true), (false, false)] {
        let b = ExportBuilder::new("3.2.0");
        let (n_bool, _, _) = b.add_bool();
        let n_u = b.name(0, "u");
        let n_box = b.name(0, "BoxB");
        let n_mk = b.name(n_box, "mk");
        let n_rec = b.name(n_box, "rec");
        let n_get = b.name(0, "getB");
        let l1 = b.succ(0);
        let lu = b.param(n_u);
        let type0 = b.sort(l1);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let bool_c = b.cnst(n_bool, &[]);
        let box_c = b.cnst(n_box, &[]);
        let mk_c = b.cnst(n_mk, &[]);
        let mk_ty = b.pi(0, bool_c, box_c);
        let mot_dom = b.pi(0, box_c, sort_u);
        let minor_dom = b.pi(0, bool_c, b.app(b1, b.app(mk_c, b0)));
        let rec_ty = b.pi(
            0,
            mot_dom,
            b.pi(0, minor_dom, b.pi(0, box_c, b.app(b2, b0))),
        );
        let rhs = b.lam(
            0,
            mot_dom,
            b.lam(0, minor_dom, b.lam(0, bool_c, b.app(b1, b0))),
        );
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_box},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_box}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":{has_proj},"hasEta":false,"hasLargeElim":true}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_box},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_box}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":1,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        let get_ty = b.pi(0, box_c, bool_c);
        let p0 = b.proj(n_box, 0, b0);
        let get_val = b.lam(0, box_c, p0);
        b.raw_line(format!(
            r#"{{"def":{{"name":{n_get},"levelParams":[],"type":{get_ty},"value":{get_val},"hints":"opaque","safety":"safe","all":[{n_get}]}}}}"#
        ));
        if expect_ok {
            assert_accept("projection with hasProjections=true", &b.finish());
        } else {
            assert_reject("projection with hasProjections=false", &b.finish());
        }
    }
}

#[test]
fn extended_unit_like_eta_and_s22_memoization() {
    // 1. Unit-like Pi `forall (p q : Bool -> EUnit), Eq p q` -> ACCEPT when hasEta=true, REJECT when hasEta=false
    for (has_eta, expect_ok) in [(true, true), (false, false)] {
        let b = ExportBuilder::new("3.2.0");
        let (n_eq, n_refl, _) = b.add_eq();
        let (n_bool, _, _) = b.add_bool();
        let (n_unit, _, _) = b.add_unit("EUnit", has_eta);
        let n_thm = b.name(0, "unitLikePi");
        let l1 = b.succ(0);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let bool_c = b.cnst(n_bool, &[]);
        let unit_c = b.cnst(n_unit, &[]);
        let fn_ty = b.pi(0, bool_c, unit_c);
        let eq_c = b.cnst(n_eq, &[l1]);
        let refl_c = b.cnst(n_refl, &[l1]);
        let eq_pq = b.app(b.app(b.app(eq_c, fn_ty), b1), b0);
        let thm_ty = b.pi(0, fn_ty, b.pi(0, fn_ty, eq_pq));
        let refl_q = b.app(b.app(refl_c, fn_ty), b0);
        let thm_val = b.lam(0, fn_ty, b.lam(0, fn_ty, refl_q));
        b.raw_line(format!(
            r#"{{"thm":{{"name":{n_thm},"levelParams":[],"type":{thm_ty},"value":{thm_val},"all":[{n_thm}]}}}}"#
        ));
        if expect_ok {
            assert_accept("unitLikePi with hasEta=true", &b.finish());
        } else {
            assert_reject("unitLikePi with hasEta=false", &b.finish());
        }
    }

    // 2. Exponential binary tree S0 -> S1 -> ... -> S22 (2^22 leaf paths): must finish instantly via unit_like_cache!
    {
        let b = ExportBuilder::new("3.2.0");
        let (n_eq, n_refl, _) = b.add_eq();
        let (n_s0, _, _) = b.add_unit("S0", true);
        let l1 = b.succ(0);
        let type0 = b.sort(l1);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let mut prev_c = b.cnst(n_s0, &[]);
        for depth in 1..=22u32 {
            let n_u = b.name(0, &format!("u{depth}"));
            let n_s = b.name(0, &format!("S{depth}"));
            let n_mk = b.name(n_s, "mk");
            let n_rec = b.name(n_s, "rec");
            let lu = b.param(n_u);
            let sort_u = b.sort(lu);
            let sc = b.cnst(n_s, &[]);
            let mkc = b.cnst(n_mk, &[]);
            let mk_ty = b.pi(0, prev_c, b.pi(0, prev_c, sc));
            let mot_dom = b.pi(0, sc, sort_u);
            let minor_dom = b.pi(
                0,
                prev_c,
                b.pi(0, prev_c, b.app(b2, b.app(b.app(mkc, b1), b0))),
            );
            let rec_ty = b.pi(0, mot_dom, b.pi(0, minor_dom, b.pi(0, sc, b.app(b2, b0))));
            let rhs = b.lam(
                0,
                mot_dom,
                b.lam(
                    0,
                    minor_dom,
                    b.lam(0, prev_c, b.lam(0, prev_c, b.app(b.app(b2, b1), b0))),
                ),
            );
            b.raw_line(format!(
                r#"{{"inductive":{{"types":[{{"name":{n_s},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_s}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_s},"cidx":0,"numParams":0,"numFields":2,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_s}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":2,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
            ));
            prev_c = sc;
        }
        let n_thm = b.name(0, "s22UnitLike");
        let eq_c = b.cnst(n_eq, &[l1]);
        let refl_c = b.cnst(n_refl, &[l1]);
        let eq_xy = b.app(b.app(b.app(eq_c, prev_c), b1), b0);
        let thm_ty = b.pi(0, prev_c, b.pi(0, prev_c, eq_xy));
        let thm_val = b.lam(
            0,
            prev_c,
            b.lam(0, prev_c, b.app(b.app(refl_c, prev_c), b0)),
        );
        b.raw_line(format!(
            r#"{{"thm":{{"name":{n_thm},"levelParams":[],"type":{thm_ty},"value":{thm_val},"all":[{n_thm}]}}}}"#
        ));
        assert_accept("S22 memoized nested unit-like eta", &b.finish());
    }
}

#[test]
fn partial_ctor_and_recursor_eta() {
    // 1. Partial ctor eta: `CtorEtaT.mk (x True.intro).0 = x` for `x : True -> CtorEtaT`
    for (has_eta, expect_ok) in [(true, true), (false, false)] {
        let b = ExportBuilder::new("3.2.0");
        let (n_eq, n_refl, _) = b.add_eq();
        let (n_true, n_intro, _) = b.add_true();
        let (n_bool, _, _) = b.add_bool();
        let n_u = b.name(0, "u");
        let n_ct = b.name(0, "CtorEtaT");
        let n_mk = b.name(n_ct, "mk");
        let n_rec = b.name(n_ct, "rec");
        let l1 = b.succ(0);
        let lu = b.param(n_u);
        let type0 = b.sort(l1);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let bool_c = b.cnst(n_bool, &[]);
        let true_c = b.cnst(n_true, &[]);
        let intro_c = b.cnst(n_intro, &[]);
        let ct_c = b.cnst(n_ct, &[]);
        let mk_c = b.cnst(n_mk, &[]);
        let mk_ty = b.pi(0, bool_c, b.pi(0, true_c, ct_c));
        let mot_dom = b.pi(0, ct_c, sort_u);
        let minor_dom = b.pi(
            0,
            bool_c,
            b.pi(0, true_c, b.app(b2, b.app(b.app(mk_c, b1), b0))),
        );
        let rec_ty = b.pi(0, mot_dom, b.pi(0, minor_dom, b.pi(0, ct_c, b.app(b2, b0))));
        let rhs = b.lam(
            0,
            mot_dom,
            b.lam(
                0,
                minor_dom,
                b.lam(0, bool_c, b.lam(0, true_c, b.app(b.app(b2, b1), b0))),
            ),
        );
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ct},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_ct}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":{has_eta},"hasLargeElim":true}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_ct},"cidx":0,"numParams":0,"numFields":2,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_ct}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":2,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));

        // etaCtor: forall (x : True -> CtorEtaT), Eq (CtorEtaT.mk (proj CtorEtaT 0 (x True.intro))) x
        let n_thm = b.name(0, "etaCtor");
        let fn_ty = b.pi(0, true_c, ct_c);
        let x_intro = b.app(b0, intro_c);
        let x_val = b.proj(n_ct, 0, x_intro);
        let partial_mk = b.app(mk_c, x_val);
        let eq_c = b.cnst(n_eq, &[l1]);
        let refl_c = b.cnst(n_refl, &[l1]);
        let eq_expr = b.app(b.app(b.app(eq_c, fn_ty), partial_mk), b0);
        let thm_ty = b.pi(0, fn_ty, eq_expr);
        let thm_val = b.lam(0, fn_ty, b.app(b.app(refl_c, fn_ty), b0));
        b.raw_line(format!(
            r#"{{"thm":{{"name":{n_thm},"levelParams":[],"type":{thm_ty},"value":{thm_val},"all":[{n_thm}]}}}}"#
        ));
        if expect_ok {
            assert_accept("etaCtor with hasEta=true", &b.finish());
        } else {
            assert_reject("etaCtor with hasEta=false", &b.finish());
        }
    }

    // 2. Partial recursor eta (structure & rule K):
    //    `forall (f : CtorEtaT -> Bool), CtorEtaT.rec (fun _ => Bool) (fun a b => f (CtorEtaT.mk a b)) = f`
    for (has_eta, expect_ok) in [(true, true), (false, false)] {
        let b = ExportBuilder::new("3.2.0");
        let (n_eq, n_refl, _) = b.add_eq();
        let (n_bool, _, _) = b.add_bool();
        let n_u = b.name(0, "u");
        let n_pair = b.name(0, "BPair");
        let n_mk = b.name(n_pair, "mk");
        let n_rec = b.name(n_pair, "rec");
        let l1 = b.succ(0);
        let lu = b.param(n_u);
        let type0 = b.sort(l1);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let bool_c = b.cnst(n_bool, &[]);
        let pair_c = b.cnst(n_pair, &[]);
        let mk_c = b.cnst(n_mk, &[]);
        let mk_ty = b.pi(0, bool_c, b.pi(0, bool_c, pair_c));
        let mot_dom = b.pi(0, pair_c, sort_u);
        let minor_dom = b.pi(
            0,
            bool_c,
            b.pi(0, bool_c, b.app(b2, b.app(b.app(mk_c, b1), b0))),
        );
        let rec_ty = b.pi(
            0,
            mot_dom,
            b.pi(0, minor_dom, b.pi(0, pair_c, b.app(b2, b0))),
        );
        let rhs = b.lam(
            0,
            mot_dom,
            b.lam(
                0,
                minor_dom,
                b.lam(0, bool_c, b.lam(0, bool_c, b.app(b.app(b2, b1), b0))),
            ),
        );
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_pair},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_pair}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":{has_eta},"hasLargeElim":true}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_pair},"cidx":0,"numParams":0,"numFields":2,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_pair}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":2,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));

        let n_thm = b.name(0, "etaRecStruct");
        let fn_ty = b.pi(0, pair_c, bool_c);
        let rec_c = b.cnst(n_rec, &[l1]);
        let mot = b.lam(0, pair_c, bool_c);
        // fun (a b : Bool) => f (BPair.mk a b)  (f is b2)
        let minor = b.lam(
            0,
            bool_c,
            b.lam(0, bool_c, b.app(b2, b.app(b.app(mk_c, b1), b0))),
        );
        let partial_rec = b.app(b.app(rec_c, mot), minor);
        let eq_c = b.cnst(n_eq, &[l1]);
        let refl_c = b.cnst(n_refl, &[l1]);
        let eq_expr = b.app(b.app(b.app(eq_c, fn_ty), partial_rec), b0);
        let thm_ty = b.pi(0, fn_ty, eq_expr);
        let thm_val = b.lam(0, fn_ty, b.app(b.app(refl_c, fn_ty), b0));
        b.raw_line(format!(
            r#"{{"thm":{{"name":{n_thm},"levelParams":[],"type":{thm_ty},"value":{thm_val},"all":[{n_thm}]}}}}"#
        ));
        if expect_ok {
            assert_accept("etaRecStruct with hasEta=true", &b.finish());
        } else {
            assert_reject("etaRecStruct with hasEta=false", &b.finish());
        }
    }
}

#[test]
fn quot_sort_max_1_u_in_320_vs_310() {
    // 3.2.0: Quot : Sort u -> REJECT; Quot : Sort (max 1 u) -> ACCEPT
    for (ver, use_max_1, expect_ok) in [
        ("3.2.0", false, false),
        ("3.2.0", true, true),
        ("3.1.0", false, true),
        ("3.1.0", true, true),
    ] {
        let b = ExportBuilder::new(ver);
        let (n_eq, n_refl, n_rec) = if ver == "3.2.0" {
            b.add_eq()
        } else {
            // 3.1.0 Eq with isReflexive:false
            let n_u = b.name(0, "u");
            let n_u1 = b.name(0, "u_1");
            let n_eq = b.name(0, "Eq");
            let n_refl = b.name(n_eq, "refl");
            let n_rec = b.name(n_eq, "rec");
            let lu = b.param(n_u);
            let lu1 = b.param(n_u1);
            let prop = b.sort(0);
            let sort_u = b.sort(lu);
            let sort_u1 = b.sort(lu1);
            let b0 = b.bvar(0);
            let b1 = b.bvar(1);
            let b2 = b.bvar(2);
            let b3 = b.bvar(3);
            let b4 = b.bvar(4);
            let eq_ty = b.pi(0, sort_u, b.pi(0, b0, b.pi(0, b1, prop)));
            let eq_c = b.cnst(n_eq, &[lu]);
            let refl_c = b.cnst(n_refl, &[lu]);
            let refl_ty = b.pi(
                0,
                sort_u,
                b.pi(0, b0, b.app(b.app(b.app(eq_c, b1), b0), b0)),
            );
            let mot_dom = b.pi(
                0,
                b1,
                b.pi(0, b.app(b.app(b.app(eq_c, b2), b1), b0), sort_u1),
            );
            let minor_dom = b.app(b.app(b0, b1), b.app(b.app(refl_c, b2), b1));
            let rec_ty = b.pi(
                0,
                sort_u,
                b.pi(
                    0,
                    b0,
                    b.pi(
                        0,
                        mot_dom,
                        b.pi(
                            0,
                            minor_dom,
                            b.pi(
                                0,
                                b3,
                                b.pi(
                                    0,
                                    b.app(b.app(b.app(eq_c, b4), b3), b0),
                                    b.app(b.app(b3, b1), b0),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            let rhs = b.lam(
                0,
                sort_u,
                b.lam(0, b0, b.lam(0, mot_dom, b.lam(0, minor_dom, b0))),
            );
            b.raw_line(format!(
                r#"{{"inductive":{{"types":[{{"name":{n_eq},"levelParams":[{n_u}],"type":{eq_ty},"numParams":2,"numIndices":1,"all":[{n_eq}],"ctors":[{n_refl}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_refl},"levelParams":[{n_u}],"type":{refl_ty},"induct":{n_eq},"cidx":0,"numParams":2,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u1},{n_u}],"type":{rec_ty},"all":[{n_eq}],"numParams":2,"numIndices":1,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_refl},"nfields":0,"rhs":{rhs}}}],"k":true,"isUnsafe":false}}]}}}}"#
            ));
            (n_eq, n_refl, n_rec)
        };
        let _ = (n_eq, n_refl, n_rec);
        let n_u = b.name(0, "u");
        let n_quot = b.name(0, "Quot");
        let lu = b.param(n_u);
        let l1 = b.succ(0);
        let lmax = b.max(l1, lu);
        let prop = b.sort(0);
        let sort_u = b.sort(lu);
        let ret_sort = if use_max_1 { b.sort(lmax) } else { sort_u };
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        // Quot.{u} : (α : Sort u) → (α → α → Prop) → ret_sort
        let rel_ty = b.pi(0, b0, b.pi(0, b1, prop));
        let quot_ty = b.pi(0, sort_u, b.pi(0, rel_ty, ret_sort));
        b.raw_line(format!(
            r#"{{"quot":{{"kind":"type","name":{n_quot},"levelParams":[{n_u}],"type":{quot_ty}}}}}"#
        ));
        if expect_ok {
            assert_accept(&format!("Quot {ver} max_1={use_max_1}"), &b.finish());
        } else {
            assert_reject(&format!("Quot {ver} max_1={use_max_1}"), &b.finish());
        }
    }
}

#[test]
fn byte_array_literals_string_proj_and_strict_validation() {
    // 1. Valid byteArrayVal (incl. JSON \u0061b escape), String.toByteArray UTF-8 projection,
    //    and strict hex rejections (uppercase, odd, non-hex, 0x prefix, non-string).
    type BaExprFn = dyn Fn(&ExportBuilder, u32, u32, u32, u32) -> (u32, u32);
    let make_ba_env = |expr_fn: &BaExprFn| {
        let b = ExportBuilder::new("3.2.0");
        let (n_eq, n_refl, _) = b.add_eq();
        let l1 = b.succ(0);
        let prop = b.sort(0);
        let type0 = b.sort(l1);
        let n_u = b.name(0, "u");
        let n_u1 = b.name(0, "u_1");
        let lu = b.param(n_u);
        let lu1 = b.param(n_u1);
        let sort_u = b.sort(lu);
        let sort_u1 = b.sort(lu1);
        let type_u = b.sort(b.succ(lu));
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let b3 = b.bvar(3);

        // Array.{u} (α : Type u) : Type u | mk (x : α) : Array α
        let n_arr = b.name(0, "Array");
        let n_arr_mk = b.name(n_arr, "mk");
        let n_arr_rec = b.name(n_arr, "rec");
        let arr_u = b.cnst(n_arr, &[lu]);
        let arr_mk_u = b.cnst(n_arr_mk, &[lu]);
        let arr_ty = b.pi(0, type_u, type_u);
        let arr_mk_ty = b.pi(0, type_u, b.pi(0, b0, b.app(arr_u, b1)));
        let arr_mot = b.pi(0, b.app(arr_u, b0), sort_u1);
        let arr_minor = b.pi(0, b1, b.app(b1, b.app(b.app(arr_mk_u, b2), b0)));
        let arr_rec_ty = b.pi(
            0,
            type_u,
            b.pi(
                0,
                arr_mot,
                b.pi(0, arr_minor, b.pi(0, b.app(arr_u, b2), b.app(b2, b0))),
            ),
        );
        let arr_rhs = b.lam(
            0,
            type_u,
            b.lam(0, arr_mot, b.lam(0, arr_minor, b.lam(0, b2, b.app(b1, b0)))),
        );
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_arr},"levelParams":[{n_u}],"type":{arr_ty},"numParams":1,"numIndices":0,"all":[{n_arr}],"ctors":[{n_arr_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_arr_mk},"levelParams":[{n_u}],"type":{arr_mk_ty},"induct":{n_arr},"cidx":0,"numParams":1,"numFields":1,"isUnsafe":false}}],"recs":[{{"name":{n_arr_rec},"levelParams":[{n_u1},{n_u}],"type":{arr_rec_ty},"all":[{n_arr}],"numParams":1,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_arr_mk},"nfields":1,"rhs":{arr_rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));

        // UInt8 : Type 0 | mk : UInt8
        let n_u8 = b.name(0, "UInt8");
        let n_u8_mk = b.name(n_u8, "mk");
        let n_u8_rec = b.name(n_u8, "rec");
        let u8_c = b.cnst(n_u8, &[]);
        let u8_mk_c = b.cnst(n_u8_mk, &[]);
        let u8_mot = b.pi(0, u8_c, sort_u);
        let u8_minor = b.app(b0, u8_mk_c);
        let u8_rec_ty = b.pi(0, u8_mot, b.pi(0, u8_minor, b.pi(0, u8_c, b.app(b2, b0))));
        let u8_rhs = b.lam(0, u8_mot, b.lam(0, u8_minor, b0));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_u8},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_u8}],"ctors":[{n_u8_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_u8_mk},"levelParams":[],"type":{u8_c},"induct":{n_u8},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_u8_rec},"levelParams":[{n_u}],"type":{u8_rec_ty},"all":[{n_u8}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_u8_mk},"nfields":0,"rhs":{u8_rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));

        // ByteArray : Type 0 | mk (data : Array.{0} UInt8) : ByteArray
        let n_ba = b.name(0, "ByteArray");
        let n_ba_mk = b.name(n_ba, "mk");
        let n_ba_rec = b.name(n_ba, "rec");
        let arr_u8 = b.app(b.cnst(n_arr, &[0]), u8_c);
        let ba_c = b.cnst(n_ba, &[]);
        let ba_mk_c = b.cnst(n_ba_mk, &[]);
        let ba_mk_ty = b.pi(0, arr_u8, ba_c);
        let ba_mot = b.pi(0, ba_c, sort_u);
        let ba_minor = b.pi(0, arr_u8, b.app(b1, b.app(ba_mk_c, b0)));
        let ba_rec_ty = b.pi(0, ba_mot, b.pi(0, ba_minor, b.pi(0, ba_c, b.app(b2, b0))));
        let ba_rhs = b.lam(
            0,
            ba_mot,
            b.lam(0, ba_minor, b.lam(0, arr_u8, b.app(b1, b0))),
        );
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ba},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_ba}],"ctors":[{n_ba_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_ba_mk},"levelParams":[],"type":{ba_mk_ty},"induct":{n_ba},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[{{"name":{n_ba_rec},"levelParams":[{n_u}],"type":{ba_rec_ty},"all":[{n_ba}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_ba_mk},"nfields":1,"rhs":{ba_rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));

        // True : Prop | intro : True
        let n_true = b.name(0, "True");
        let n_intro = b.name(n_true, "intro");
        let n_true_rec = b.name(n_true, "rec");
        let true_c = b.cnst(n_true, &[]);
        let intro_c = b.cnst(n_intro, &[]);
        let true_mot = b.pi(0, true_c, sort_u);
        let true_minor = b.app(b0, intro_c);
        let true_rec_ty = b.pi(
            0,
            true_mot,
            b.pi(0, true_minor, b.pi(0, true_c, b.app(b2, b0))),
        );
        let true_rhs = b.lam(0, true_mot, b.lam(0, true_minor, b0));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_true},"levelParams":[],"type":{prop},"numParams":0,"numIndices":0,"all":[{n_true}],"ctors":[{n_intro}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":true,"hasProjections":true,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_intro},"levelParams":[],"type":{true_c},"induct":{n_true},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_true_rec},"levelParams":[{n_u}],"type":{true_rec_ty},"all":[{n_true}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_intro},"nfields":0,"rhs":{true_rhs}}}],"k":true,"isUnsafe":false}}]}}}}"#
        ));

        // String : Type 0 | ofByteArray (toByteArray : ByteArray) (isValidUTF8 : True) : String
        let n_str = b.name(0, "String");
        let n_str_mk = b.name(n_str, "ofByteArray");
        let n_str_rec = b.name(n_str, "rec");
        let str_c = b.cnst(n_str, &[]);
        let str_mk_c = b.cnst(n_str_mk, &[]);
        let str_mk_ty = b.pi(0, ba_c, b.pi(0, true_c, str_c));
        let mot_dom = b.pi(0, str_c, sort_u);
        let minor_dom = b.pi(
            0,
            ba_c,
            b.pi(0, true_c, b.app(b2, b.app(b.app(str_mk_c, b1), b0))),
        );
        let rec_ty = b.pi(
            0,
            mot_dom,
            b.pi(0, minor_dom, b.pi(0, str_c, b.app(b2, b0))),
        );
        let rhs = b.lam(
            0,
            mot_dom,
            b.lam(
                0,
                minor_dom,
                b.lam(0, ba_c, b.lam(0, true_c, b.app(b.app(b2, b1), b0))),
            ),
        );
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_str},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_str}],"ctors":[{n_str_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true}}],"ctors":[{{"name":{n_str_mk},"levelParams":[],"type":{str_mk_ty},"induct":{n_str},"cidx":0,"numParams":0,"numFields":2,"isUnsafe":false}}],"recs":[{{"name":{n_str_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_str}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_str_mk},"nfields":2,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        let _ = b3;
        let eq_c = b.cnst(n_eq, &[l1]);
        let refl_c = b.cnst(n_refl, &[l1]);
        let (lhs, rhs_v) = expr_fn(&b, n_str, ba_c, eq_c, refl_c);
        let n_thm = b.name(0, "check");
        let thm_ty = b.app(b.app(b.app(eq_c, ba_c), lhs), rhs_v);
        let thm_val = b.app(b.app(refl_c, ba_c), lhs);
        b.raw_line(format!(
            r#"{{"thm":{{"name":{n_thm},"levelParams":[],"type":{thm_ty},"value":{thm_val},"all":[{n_thm}]}}}}"#
        ));
        b.finish()
    };

    // "aé".toByteArray = b"a\xc3\xa9" ("61c3a9")
    assert_accept(
        "String.toByteArray UTF-8 projection",
        &make_ba_env(&|b, n_str, _, _, _| {
            let s = b.str_lit("aé");
            let p = b.proj(n_str, 0, s);
            let ba = b.byte_array_lit("61c3a9");
            (p, ba)
        }),
    );

    // JSON unicode-escaped hex "\u0061b" == "ab"
    assert_accept(
        "byteArrayVal with JSON escape \\u0061b",
        &make_ba_env(&|b, _, _, _, _| {
            let ba1 = b.byte_array_lit(r"\u0061b");
            let ba2 = b.byte_array_lit("ab");
            (ba1, ba2)
        }),
    );

    // Mismatched UTF-8 vs Latin-1: "aé".toByteArray != b"a\xe9"
    assert_reject(
        "String.toByteArray Latin-1 mismatch",
        &make_ba_env(&|b, n_str, _, _, _| {
            let s = b.str_lit("aé");
            let p = b.proj(n_str, 0, s);
            let ba = b.byte_array_lit("61e9");
            (p, ba)
        }),
    );

    // Strict hex validation rejections
    for (label, bad_hex) in [
        ("uppercase hex", "AB"),
        ("odd length hex", "abc"),
        ("non-hex chars", "zz"),
        ("0x prefix", "0xab"),
    ] {
        assert_reject(
            label,
            &make_ba_env(&|b, _, _, _, _| {
                let ba = b.byte_array_lit(bad_hex);
                (ba, ba)
            }),
        );
    }

    // Strict natVal validation: "00" and "01" must be rejected
    for bad_nat in ["00", "01", "", "-1"] {
        let b = ExportBuilder::new("3.2.0");
        let _ = b.nat_lit(bad_nat);
        assert_reject(&format!("invalid natVal '{bad_nat}'"), &b.finish());
    }

    // Complete level comparison in 3.2.0: basU = max (imax (u + 1) u) 1 == succ u
    {
        let b = ExportBuilder::new("3.2.0");
        let n_u = b.name(0, "u");
        let n_d = b.name(0, "levelBas");
        let lu = b.param(n_u);
        let l1 = b.succ(0);
        let lsu = b.succ(lu);
        let lim = b.imax(lsu, lu);
        let bas_u = b.max(lim, l1);
        let ty = b.sort(b.succ(bas_u));
        let val = b.sort(lsu);
        b.raw_line(format!(
            r#"{{"def":{{"name":{n_d},"levelParams":[{n_u}],"type":{ty},"value":{val},"hints":"opaque","safety":"safe","all":[{n_d}]}}}}"#
        ));
        assert_accept("complete level comparison basU == succ u", &b.finish());
    }
}

#[test]
fn nested_inductive_index_type_param_rejected() {
    // Container `Fam (A : Type) : A -> Type | mk (a : A) : Fam A a`
    // Nested `T : Type | leaf : T | node (t : T) (f : Fam T t) : T`
    // Must be REJECTED because the auxiliary type `Fam T : T -> Type` has an index whose type mentions `T`.
    let b = ExportBuilder::new("3.2.0");
    let l1 = b.succ(0);
    let n_u = b.name(0, "u");
    let lu = b.param(n_u);
    let type0 = b.sort(l1);
    let sort_u = b.sort(lu);
    let b0 = b.bvar(0);
    let b1 = b.bvar(1);
    let b2 = b.bvar(2);
    let b3 = b.bvar(3);

    let n_fam = b.name(0, "Fam");
    let n_mk = b.name(n_fam, "mk");
    let n_frec = b.name(n_fam, "rec");
    let fam_c = b.cnst(n_fam, &[]);
    let mk_c = b.cnst(n_mk, &[]);

    // Fam : (A : Type) -> A -> Type
    let fam_ty = b.pi(0, type0, b.pi(0, b0, type0));
    // Fam.mk : (A : Type) -> (a : A) -> Fam A a
    let mk_ty = b.pi(0, type0, b.pi(0, b0, b.app(b.app(fam_c, b1), b0)));
    // Fam.rec.{u} : (A : Type) -> (motive : (a : A) -> Fam A a -> Sort u) ->
    //               ((a : A) -> motive a (Fam.mk A a)) -> (a : A) -> (t : Fam A a) -> motive a t
    let fam_b1_b0 = b.app(b.app(fam_c, b1), b0);
    let mot_dom = b.pi(0, b0, b.pi(0, fam_b1_b0, sort_u));
    let minor_dom = b.pi(0, b1, b.app(b.app(b1, b0), b.app(b.app(mk_c, b2), b0)));
    let fam_b3_b0 = b.app(b.app(fam_c, b3), b0);
    let rec_ty = b.pi(
        0,
        type0,
        b.pi(
            0,
            mot_dom,
            b.pi(
                0,
                minor_dom,
                b.pi(0, b2, b.pi(0, fam_b3_b0, b.app(b.app(b3, b1), b0))),
            ),
        ),
    );
    let rhs = b.lam(
        0,
        type0,
        b.lam(0, mot_dom, b.lam(0, minor_dom, b.lam(0, b2, b.app(b1, b0)))),
    );
    b.raw_line(format!(
        r#"{{"inductive":{{"types":[{{"name":{n_fam},"levelParams":[],"type":{fam_ty},"numParams":1,"numIndices":1,"all":[{n_fam}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_fam},"cidx":0,"numParams":1,"numFields":1,"isUnsafe":false}}],"recs":[{{"name":{n_frec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_fam}],"numParams":1,"numIndices":1,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":1,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
    ));

    let n_t = b.name(0, "T");
    let n_leaf = b.name(n_t, "leaf");
    let n_node = b.name(n_t, "node");
    let n_trec = b.name(n_t, "rec");
    let n_trec1 = b.name(n_t, "rec_1");
    let t_c = b.cnst(n_t, &[]);
    // node : (t : T) -> Fam T t -> T
    let node_ty = b.pi(0, t_c, b.pi(0, b.app(b.app(fam_c, t_c), b0), t_c));
    // Rejection happens during nested_target before recursor bodies are even reached.
    b.raw_line(format!(
        r#"{{"inductive":{{"types":[{{"name":{n_t},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_t}],"ctors":[{n_leaf},{n_node}],"numNested":1,"isRec":true,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true}}],"ctors":[{{"name":{n_leaf},"levelParams":[],"type":{t_c},"induct":{n_t},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}},{{"name":{n_node},"levelParams":[],"type":{node_ty},"induct":{n_t},"cidx":1,"numParams":0,"numFields":2,"isUnsafe":false}}],"recs":[{{"name":{n_trec},"levelParams":[{n_u}],"type":{type0},"all":[{n_t}],"numParams":0,"numIndices":0,"numMotives":2,"numMinors":3,"rules":[],"k":false,"isUnsafe":false}},{{"name":{n_trec1},"levelParams":[{n_u}],"type":{type0},"all":[{n_t}],"numParams":0,"numIndices":1,"numMotives":2,"numMinors":3,"rules":[],"k":false,"isUnsafe":false}}]}}}}"#
    ));
    assert_reject("nested-index-type-param", &b.finish());
}

#[test]
fn bad_prelude_forged_string_and_bytearray_rejected() {
    // 1. 0-constructor `inductive String : Type` inhabited by "" (str-empty-type-lit)
    {
        let b = ExportBuilder::new("3.2.0");
        let l1 = b.succ(0);
        let type0 = b.sort(l1);
        let n_u = b.name(0, "u");
        let lu = b.param(n_u);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let n_str = b.name(0, "String");
        let n_rec = b.name(n_str, "rec");
        let str_c = b.cnst(n_str, &[]);
        let mot_dom = b.pi(0, str_c, sort_u);
        let rec_ty = b.pi(0, mot_dom, b.pi(0, str_c, b.app(b1, b0)));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_str},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_str}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true}}],"ctors":[],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_str}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        let s = b.str_lit("");
        let n_d = b.name(0, "s");
        b.raw_line(format!(
            r#"{{"def":{{"name":{n_d},"levelParams":[],"type":{str_c},"value":{s},"hints":{{"regular":1}},"safety":"safe","all":[{n_d}]}}}}"#
        ));
        assert_reject("0-ctor inductive String with strVal", &b.finish());
    }

    // 2. 1-nullary-ctor `inductive String : Type | empty : String` with "abc" (str-wrong-ctor-lit)
    {
        let b = ExportBuilder::new("3.2.0");
        let l1 = b.succ(0);
        let type0 = b.sort(l1);
        let n_u = b.name(0, "u");
        let lu = b.param(n_u);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b2 = b.bvar(2);
        let n_str = b.name(0, "String");
        let n_emp = b.name(n_str, "empty");
        let n_rec = b.name(n_str, "rec");
        let str_c = b.cnst(n_str, &[]);
        let emp_c = b.cnst(n_emp, &[]);
        let mot_dom = b.pi(0, str_c, sort_u);
        let minor_dom = b.app(b0, emp_c);
        let rec_ty = b.pi(
            0,
            mot_dom,
            b.pi(0, minor_dom, b.pi(0, str_c, b.app(b2, b0))),
        );
        let rhs = b.lam(0, mot_dom, b.lam(0, minor_dom, b0));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_str},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_str}],"ctors":[{n_emp}],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true}}],"ctors":[{{"name":{n_emp},"levelParams":[],"type":{str_c},"induct":{n_str},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_str}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_emp},"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        let s = b.str_lit("abc");
        let n_d = b.name(0, "s");
        b.raw_line(format!(
            r#"{{"def":{{"name":{n_d},"levelParams":[],"type":{str_c},"value":{s},"hints":{{"regular":1}},"safety":"safe","all":[{n_d}]}}}}"#
        ));
        assert_reject("1-nullary-ctor String with strVal", &b.finish());
    }

    // 3. `axiom String : Type` with "abc"
    {
        let b = ExportBuilder::new("3.2.0");
        let l1 = b.succ(0);
        let type0 = b.sort(l1);
        let n_str = b.name(0, "String");
        let str_c = b.cnst(n_str, &[]);
        b.raw_line(format!(
            r#"{{"axiom":{{"name":{n_str},"levelParams":[],"type":{type0},"isUnsafe":false}}}}"#
        ));
        let s = b.str_lit("abc");
        let n_d = b.name(0, "s");
        b.raw_line(format!(
            r#"{{"def":{{"name":{n_d},"levelParams":[],"type":{str_c},"value":{s},"hints":{{"regular":1}},"safety":"safe","all":[{n_d}]}}}}"#
        ));
        assert_reject("axiom String with strVal", &b.finish());
    }

    // 4. 0-constructor `inductive ByteArray : Type` with byteArrayVal "00"
    {
        let b = ExportBuilder::new("3.2.0");
        let l1 = b.succ(0);
        let type0 = b.sort(l1);
        let n_u = b.name(0, "u");
        let lu = b.param(n_u);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let n_ba = b.name(0, "ByteArray");
        let n_rec = b.name(n_ba, "rec");
        let ba_c = b.cnst(n_ba, &[]);
        let mot_dom = b.pi(0, ba_c, sort_u);
        let rec_ty = b.pi(0, mot_dom, b.pi(0, ba_c, b.app(b1, b0)));
        b.raw_line(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ba},"levelParams":[],"type":{type0},"numParams":0,"numIndices":0,"all":[{n_ba}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isImpredicative":false,"isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true}}],"ctors":[],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{rec_ty},"all":[{n_ba}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}}]}}}}"#
        ));
        let ba = b.byte_array_lit("00");
        let n_d = b.name(0, "x");
        b.raw_line(format!(
            r#"{{"def":{{"name":{n_d},"levelParams":[],"type":{ba_c},"value":{ba},"hints":{{"regular":1}},"safety":"safe","all":[{n_d}]}}}}"#
        ));
        assert_reject("0-ctor ByteArray with byteArrayVal", &b.finish());
    }

    // 5. `axiom ByteArray : Type` with byteArrayVal "00"
    {
        let b = ExportBuilder::new("3.2.0");
        let l1 = b.succ(0);
        let type0 = b.sort(l1);
        let n_ba = b.name(0, "ByteArray");
        let ba_c = b.cnst(n_ba, &[]);
        b.raw_line(format!(
            r#"{{"axiom":{{"name":{n_ba},"levelParams":[],"type":{type0},"isUnsafe":false}}}}"#
        ));
        let ba = b.byte_array_lit("00");
        let n_d = b.name(0, "x");
        b.raw_line(format!(
            r#"{{"def":{{"name":{n_d},"levelParams":[],"type":{ba_c},"value":{ba},"hints":{{"regular":1}},"safety":"safe","all":[{n_d}]}}}}"#
        ));
        assert_reject("axiom ByteArray with byteArrayVal", &b.finish());
    }
}
