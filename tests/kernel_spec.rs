//! Spec-by-spec Lean 4 kernel correctness tests covering both Phase-1 (`with_scratch`
//! inductive/quotient validation) and Phase-2 (`-j 1`, `-j 2`, and incremental `ReloadDiff`).
//!
//! Each test targets an individual kernel rule or optimization boundary so regressions
//! cannot hide behind aggregate corpus coverage:
//! 1. Open-term structure eta inside `check_inductive` (`with_scratch`)
//! 2. Open-term K-recursor reduction (`Eq.rec`) inside `check_inductive`
//! 3. Open-term recursor-major structure eta (`Box.rec ... x`) inside `check_inductive`
//! 4. Open-term `Nat` binary-op unfolding (`Nat.add x 0`) inside `check_inductive`
//! 5. Disjoint `fresh_var` vs. canonical `enter_binder_local` namespace (soundness & completeness)
//! 6. Universe-polymorphic `Prop` vs. `Type` constructor proof irrelevance (`PUnit.{0}` vs `Bool`)
//! 7. Walk-first `unfold_plain` (`Bound`, closed, trimmed `fact_mask`, partial/over-applied) & `mk_app1`/`mk_app2`

//! 8. Quotient `Quot.lift` open-term reduction inside `check_inductive` (`with_scratch`) and Phase 2
//! 9. Dependent `letE` zeta reduction inside `check_inductive` + ill-typed `letE` rejection
//! 10. Function eta & `infer_spine` `Bound(0)` / `Bound(k)` Pi-body bypass (accept + reject)
//! 11. Unit-like 0-field structure eta inside `check_inductive` vs. indexed 0-field inductive (no eta!)
//! 12. Projection from `Prop` structures (`Prop` field allowed vs. data field forbidden)
//! 13. Mutual inductive (`Even`/`Odd`) validation, iota reduction, and corrupted recursor rejection
//! 14. Reader dense `fast_app_run` vs. sparse `fast_app_run_fallback` + `mdata` equivalence
//! 15. Universe level `imax`/`max`/`succ` normalization + undeclared universe param rejection

use hyperlean::inc::{check_cold, IncrementalSession};
use std::fmt::Write as _;

struct SpecBuilder {
    buf: String,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
    expr_stride: u32,
}

#[derive(Clone, Copy)]
struct BasePrelude {
    l1: u32,
    prop: u32,
    type0: u32,
    nat_n: u32,
    nat_c: u32,
    nat_zero_c: u32,
    nat_succ_c: u32,
    nat_rec_n: u32,
    eq_n: u32,
    eq_refl_n: u32,
    eq_rec_n: u32,
}

impl SpecBuilder {
    fn new() -> Self {
        Self::with_expr_stride(1)
    }

    fn with_expr_stride(expr_stride: u32) -> Self {
        Self {
            buf: String::from("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"),
            next_name: 1,
            next_level: 1,
            next_expr: 0,
            expr_stride,
        }
    }

    fn name_str(&mut self, pre: u32, s: &str) -> u32 {
        let id = self.next_name;
        self.next_name += 1;
        writeln!(
            self.buf,
            "{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":\"{s}\"}}}}"
        )
        .unwrap();
        id
    }

    fn level_succ(&mut self, inner: u32) -> u32 {
        let id = self.next_level;
        self.next_level += 1;
        writeln!(self.buf, "{{\"il\":{id},\"succ\":{inner}}}").unwrap();
        id
    }

    fn level_max(&mut self, a: u32, b: u32) -> u32 {
        let id = self.next_level;
        self.next_level += 1;
        writeln!(self.buf, "{{\"il\":{id},\"max\":[{a},{b}]}}").unwrap();
        id
    }

    fn level_imax(&mut self, a: u32, b: u32) -> u32 {
        let id = self.next_level;
        self.next_level += 1;
        writeln!(self.buf, "{{\"il\":{id},\"imax\":[{a},{b}]}}").unwrap();
        id
    }

    fn level_param(&mut self, name_id: u32) -> u32 {
        let id = self.next_level;
        self.next_level += 1;
        writeln!(self.buf, "{{\"il\":{id},\"param\":{name_id}}}").unwrap();
        id
    }

    fn sort(&mut self, level_id: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(self.buf, "{{\"ie\":{id},\"sort\":{level_id}}}").unwrap();
        id
    }

    fn bvar(&mut self, idx: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(self.buf, "{{\"bvar\":{idx},\"ie\":{id}}}").unwrap();
        id
    }

    fn cnst(&mut self, name_id: u32, us: &[u32]) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        let us_s: Vec<String> = us.iter().map(|u| u.to_string()).collect();
        writeln!(
            self.buf,
            "{{\"const\":{{\"name\":{name_id},\"us\":[{}]}},\"ie\":{id}}}",
            us_s.join(",")
        )
        .unwrap();
        id
    }

    fn app(&mut self, f: u32, a: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(
            self.buf,
            "{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{id}}}"
        )
        .unwrap();
        id
    }

    fn apps(&mut self, mut f: u32, args: &[u32]) -> u32 {
        for &a in args {
            f = self.app(f, a);
        }
        f
    }

    fn forall_e(&mut self, binder_name: u32, ty: u32, body: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(
            self.buf,
            "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":{binder_name},\"type\":{ty}}},\"ie\":{id}}}"
        )
        .unwrap();
        id
    }

    fn lam(&mut self, binder_name: u32, ty: u32, body: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(
            self.buf,
            "{{\"ie\":{id},\"lam\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":{binder_name},\"type\":{ty}}}}}"
        )
        .unwrap();
        id
    }

    fn let_e(&mut self, binder_name: u32, ty: u32, val: u32, body: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(
            self.buf,
            "{{\"ie\":{id},\"letE\":{{\"body\":{body},\"name\":{binder_name},\"nondep\":false,\"type\":{ty},\"value\":{val}}}}}"
        )
        .unwrap();
        id
    }

    fn mdata(&mut self, inner: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(
            self.buf,
            "{{\"ie\":{id},\"mdata\":{{\"data\":[],\"expr\":{inner}}}}}"
        )
        .unwrap();
        id
    }

    fn proj(&mut self, type_name: u32, idx: u32, struct_expr: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(
            self.buf,
            "{{\"ie\":{id},\"proj\":{{\"idx\":{idx},\"struct\":{struct_expr},\"typeName\":{type_name}}}}}"
        )
        .unwrap();
        id
    }

    fn add_axiom(&mut self, name: u32, lps: &[u32], ty: u32) {
        let lps_s: Vec<String> = lps.iter().map(|u| u.to_string()).collect();
        writeln!(
            self.buf,
            "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[{}],\"name\":{name},\"type\":{ty}}}}}",
            lps_s.join(",")
        )
        .unwrap();
    }

    fn add_def(&mut self, name: u32, lps: &[u32], ty: u32, val: u32, hints_json: &str) {
        let lps_s: Vec<String> = lps.iter().map(|u| u.to_string()).collect();
        writeln!(
            self.buf,
            "{{\"def\":{{\"all\":[{name}],\"hints\":{hints_json},\"levelParams\":[{}],\"name\":{name},\"safety\":\"safe\",\"type\":{ty},\"value\":{val}}}}}",
            lps_s.join(",")
        )
        .unwrap();
    }

    fn nat_lit(&mut self, decimal: &str) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.expr_stride;
        writeln!(self.buf, "{{\"ie\":{id},\"natVal\":\"{decimal}\"}}").unwrap();
        id
    }

    fn add_thm(&mut self, name: u32, lps: &[u32], ty: u32, val: u32) {
        let lps_s: Vec<String> = lps.iter().map(|u| u.to_string()).collect();
        writeln!(
            self.buf,
            "{{\"thm\":{{\"all\":[{name}],\"levelParams\":[{}],\"name\":{name},\"type\":{ty},\"value\":{val}}}}}",
            lps_s.join(",")
        )
        .unwrap();
    }

    fn add_opaque(&mut self, name: u32, lps: &[u32], ty: u32, val: u32) {
        let lps_s: Vec<String> = lps.iter().map(|u| u.to_string()).collect();
        writeln!(
            self.buf,
            "{{\"opaque\":{{\"all\":[{name}],\"isUnsafe\":false,\"levelParams\":[{}],\"name\":{name},\"type\":{ty},\"value\":{val}}}}}",
            lps_s.join(",")
        )
        .unwrap();
    }

    fn emit_eq_and_nat(&mut self) -> BasePrelude {
        let l1 = self.level_succ(0);
        let prop = self.sort(0);
        let type0 = self.sort(l1);

        let u_name = self.name_str(0, "u");
        let u1_name = self.name_str(0, "u_1");
        let u = self.level_param(u_name);
        let u1 = self.level_param(u1_name);
        let sort_u = self.sort(u);
        let sort_u1 = self.sort(u1);

        let a_n = self.name_str(0, "a");
        let x_n = self.name_str(0, "x");
        let m_n = self.name_str(0, "motive");
        let h_n = self.name_str(0, "h");

        let bv0 = self.bvar(0);
        let bv1 = self.bvar(1);
        let bv2 = self.bvar(2);
        let bv3 = self.bvar(3);
        let bv4 = self.bvar(4);

        // Eq.{u}
        let eq_n = self.name_str(0, "Eq");
        let eq_refl_n = self.name_str(eq_n, "refl");
        let eq_rec_n = self.name_str(eq_n, "rec");
        let eq_c = self.cnst(eq_n, &[u]);
        let eq_refl_c = self.cnst(eq_refl_n, &[u]);

        let eq_ty = {
            let p2 = self.forall_e(x_n, bv1, prop);
            let p1 = self.forall_e(a_n, bv0, p2);
            self.forall_e(a_n, sort_u, p1)
        };
        let eq_refl_ty = {
            let r = self.apps(eq_c, &[bv1, bv0, bv0]);
            let p1 = self.forall_e(a_n, bv0, r);
            self.forall_e(a_n, sort_u, p1)
        };
        let eq_motive_ty = {
            let eq_ax = self.apps(eq_c, &[bv2, bv1, bv0]);
            let p2 = self.forall_e(h_n, eq_ax, sort_u1);
            self.forall_e(x_n, bv1, p2)
        };
        let eq_minor_ty = {
            let refl_a = self.apps(eq_refl_c, &[bv2, bv1]);
            self.apps(bv0, &[bv1, refl_a])
        };
        let eq_rec_ty = {
            let eq_ax_4 = self.apps(eq_c, &[bv4, bv3, bv0]);
            let ret = self.apps(bv3, &[bv1, bv0]);
            let p5 = self.forall_e(h_n, eq_ax_4, ret);
            let p4 = self.forall_e(x_n, bv3, p5);
            let p3 = self.forall_e(h_n, eq_minor_ty, p4);
            let p2 = self.forall_e(m_n, eq_motive_ty, p3);
            let p1 = self.forall_e(a_n, bv0, p2);
            self.forall_e(a_n, sort_u, p1)
        };
        let eq_rule_rhs = {
            let l3 = self.lam(h_n, eq_minor_ty, bv0);
            let l2 = self.lam(m_n, eq_motive_ty, l3);
            let l1_ = self.lam(a_n, bv0, l2);
            self.lam(a_n, sort_u, l1_)
        };
        writeln!(
            self.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{eq_n},\"levelParams\":[{u_name}],\"name\":{eq_refl_n},\"numFields\":0,\"numParams\":2,\"type\":{eq_refl_ty}}}],\"recs\":[{{\"all\":[{eq_n}],\"k\":true,\"levelParams\":[{u1_name},{u_name}],\"name\":{eq_rec_n},\"numIndices\":1,\"numMinors\":1,\"numMotives\":1,\"numParams\":2,\"rules\":[{{\"ctor\":{eq_refl_n},\"nfields\":0,\"rhs\":{eq_rule_rhs}}}],\"type\":{eq_rec_ty}}}],\"types\":[{{\"all\":[{eq_n}],\"ctors\":[{eq_refl_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[{u_name}],\"name\":{eq_n},\"numIndices\":1,\"numNested\":0,\"numParams\":2,\"type\":{eq_ty}}}]}}}}"
        )
        .unwrap();

        // Nat
        let nat_n = self.name_str(0, "Nat");
        let nat_zero_n = self.name_str(nat_n, "zero");
        let nat_succ_n = self.name_str(nat_n, "succ");
        let nat_rec_n = self.name_str(nat_n, "rec");
        let nat_c = self.cnst(nat_n, &[]);
        let nat_zero_c = self.cnst(nat_zero_n, &[]);
        let nat_succ_c = self.cnst(nat_succ_n, &[]);
        let nat_succ_ty = self.forall_e(x_n, nat_c, nat_c);
        let nat_motive_ty = self.forall_e(x_n, nat_c, sort_u);
        let nat_minor_zero = self.app(bv0, nat_zero_c);
        let nat_minor_succ = {
            let mn = self.app(bv2, bv0);
            let sn = self.app(nat_succ_c, bv1);
            let msn = self.app(bv3, sn);
            let inner = self.forall_e(h_n, mn, msn);
            self.forall_e(x_n, nat_c, inner)
        };
        let nat_rec_ty = {
            let ret = self.app(bv3, bv0);
            let nr3 = self.forall_e(x_n, nat_c, ret);
            let nr2 = self.forall_e(h_n, nat_minor_succ, nr3);
            let nr1 = self.forall_e(h_n, nat_minor_zero, nr2);
            self.forall_e(m_n, nat_motive_ty, nr1)
        };
        let nat_rule_zero = {
            let rz2 = self.lam(h_n, nat_minor_succ, bv1);
            let rz1 = self.lam(h_n, nat_minor_zero, rz2);
            self.lam(m_n, nat_motive_ty, rz1)
        };
        let nat_rec_u = self.cnst(nat_rec_n, &[u]);
        let nat_rule_succ = {
            let ih = self.apps(nat_rec_u, &[bv3, bv2, bv1, bv0]);
            let body = self.apps(bv1, &[bv0, ih]);
            let rs3 = self.lam(x_n, nat_c, body);
            let rs2 = self.lam(h_n, nat_minor_succ, rs3);
            let rs1 = self.lam(h_n, nat_minor_zero, rs2);
            self.lam(m_n, nat_motive_ty, rs1)
        };
        writeln!(
            self.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{nat_n},\"levelParams\":[],\"name\":{nat_zero_n},\"numFields\":0,\"numParams\":0,\"type\":{nat_c}}},{{\"cidx\":1,\"induct\":{nat_n},\"levelParams\":[],\"name\":{nat_succ_n},\"numFields\":1,\"numParams\":0,\"type\":{nat_succ_ty}}}],\"recs\":[{{\"all\":[{nat_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{nat_rec_n},\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{nat_zero_n},\"nfields\":0,\"rhs\":{nat_rule_zero}}},{{\"ctor\":{nat_succ_n},\"nfields\":1,\"rhs\":{nat_rule_succ}}}],\"type\":{nat_rec_ty}}}],\"types\":[{{\"all\":[{nat_n}],\"ctors\":[{nat_zero_n},{nat_succ_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{nat_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}"
        )
        .unwrap();

        BasePrelude {
            l1,
            prop,
            type0,
            nat_n,
            nat_c,
            nat_zero_c,
            nat_succ_c,
            nat_rec_n,
            eq_n,
            eq_refl_n,
            eq_rec_n,
        }
    }

    /// Emit `structure BoxNat : Type 0 where mk :: (val : Nat)` and return `(box_n, box_c, box_mk_c, box_rec_n)`.
    fn emit_box_nat(&mut self, p: &BasePrelude) -> (u32, u32, u32, u32) {
        let u_name = self.name_str(0, "u_box");
        let u = self.level_param(u_name);
        let sort_u = self.sort(u);
        let x_n = self.name_str(0, "x");
        let m_n = self.name_str(0, "motive");
        let f_n = self.name_str(0, "f");
        let bv0 = self.bvar(0);
        let bv1 = self.bvar(1);
        let bv2 = self.bvar(2);

        let box_n = self.name_str(0, "BoxNat");
        let box_mk_n = self.name_str(box_n, "mk");
        let box_rec_n = self.name_str(box_n, "rec");
        let box_c = self.cnst(box_n, &[]);
        let box_mk_c = self.cnst(box_mk_n, &[]);
        let box_mk_ty = self.forall_e(x_n, p.nat_c, box_c);
        let box_motive_ty = self.forall_e(x_n, box_c, sort_u);
        let box_minor_ty = {
            let mk_x = self.app(box_mk_c, bv0);
            let ret = self.app(bv1, mk_x);
            self.forall_e(x_n, p.nat_c, ret)
        };
        let box_rec_ty = {
            let ret = self.app(bv2, bv0);
            let r2 = self.forall_e(x_n, box_c, ret);
            let r1 = self.forall_e(f_n, box_minor_ty, r2);
            self.forall_e(m_n, box_motive_ty, r1)
        };
        let box_rule_rhs = {
            let body = self.app(bv1, bv0);
            let l3 = self.lam(x_n, p.nat_c, body);
            let l2 = self.lam(f_n, box_minor_ty, l3);
            self.lam(m_n, box_motive_ty, l2)
        };
        writeln!(
            self.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{box_n},\"levelParams\":[],\"name\":{box_mk_n},\"numFields\":1,\"numParams\":0,\"type\":{box_mk_ty}}}],\"recs\":[{{\"all\":[{box_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{box_rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{box_mk_n},\"nfields\":1,\"rhs\":{box_rule_rhs}}}],\"type\":{box_rec_ty}}}],\"types\":[{{\"all\":[{box_n}],\"ctors\":[{box_mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{box_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();
        (box_n, box_c, box_mk_c, box_rec_n)
    }

    /// Emit a 2-param, 1-field inductive `Ind (a : A) (h : Fam a) : Type 0 | mk (t : Field a h) : Ind a h`
    /// where `Fam : A -> Type 0` and `Field : ∀ (a : A), Fam' a -> Type 0` (requiring `Fam a =?= Fam' a`
    /// inside Phase-1 `check_inductive`!).
    fn emit_ind_requiring_param_conv(
        &mut self,
        p: &BasePrelude,
        ind_name: &str,
        a_ty: u32,
        fam_c: u32,
        field_c: u32,
    ) {
        let u_name = self.name_str(0, "u_ind");
        let u = self.level_param(u_name);
        let sort_u = self.sort(u);
        let x_n = self.name_str(0, "x");
        let m_n = self.name_str(0, "motive");
        let f_n = self.name_str(0, "f");
        let bv0 = self.bvar(0);
        let bv1 = self.bvar(1);
        let bv2 = self.bvar(2);
        let bv3 = self.bvar(3);

        let ind_n = self.name_str(0, ind_name);
        let mk_n = self.name_str(ind_n, "mk");
        let rec_n = self.name_str(ind_n, "rec");
        let ind_c = self.cnst(ind_n, &[]);
        let mk_c = self.cnst(mk_n, &[]);

        let ind_ty = {
            let fam_a = self.app(fam_c, bv0);
            let inner = self.forall_e(x_n, fam_a, p.type0);
            self.forall_e(x_n, a_ty, inner)
        };
        let mk_ty = {
            let fam_a = self.app(fam_c, bv0);
            let fld = self.apps(field_c, &[bv1, bv0]);
            let ret = self.apps(ind_c, &[bv2, bv1]);
            let t_pi = self.forall_e(x_n, fld, ret);
            let h_pi = self.forall_e(x_n, fam_a, t_pi);
            self.forall_e(x_n, a_ty, h_pi)
        };
        let rec_ty = {
            let fam_a = self.app(fam_c, bv0);
            let ind_ah_2 = self.apps(ind_c, &[bv1, bv0]);
            let mot_ty = self.forall_e(x_n, ind_ah_2, sort_u);
            let minor_ty = {
                let fld = self.apps(field_c, &[bv2, bv1]);
                let mk_app = self.apps(mk_c, &[bv3, bv2, bv0]);
                let ret = self.app(bv1, mk_app);
                self.forall_e(x_n, fld, ret)
            };
            let ind_ah_4 = self.apps(ind_c, &[bv3, bv2]);
            let ret = self.app(bv2, bv0);
            let maj_pi = self.forall_e(x_n, ind_ah_4, ret);
            let min_pi = self.forall_e(f_n, minor_ty, maj_pi);
            let mot_pi = self.forall_e(m_n, mot_ty, min_pi);
            let h_pi = self.forall_e(x_n, fam_a, mot_pi);
            self.forall_e(x_n, a_ty, h_pi)
        };
        let rule_rhs = {
            let fam_a = self.app(fam_c, bv0);
            let ind_ah_2 = self.apps(ind_c, &[bv1, bv0]);
            let mot_ty = self.forall_e(x_n, ind_ah_2, sort_u);
            let minor_ty = {
                let fld = self.apps(field_c, &[bv2, bv1]);
                let mk_app = self.apps(mk_c, &[bv3, bv2, bv0]);
                let ret = self.app(bv1, mk_app);
                self.forall_e(x_n, fld, ret)
            };
            let fld_4 = self.apps(field_c, &[bv3, bv2]);
            let body = self.app(bv1, bv0);
            let l5 = self.lam(x_n, fld_4, body);
            let l4 = self.lam(f_n, minor_ty, l5);
            let l3 = self.lam(m_n, mot_ty, l4);
            let l2 = self.lam(x_n, fam_a, l3);
            self.lam(x_n, a_ty, l2)
        };
        writeln!(
            self.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":1,\"numParams\":2,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":2,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":2,\"type\":{ind_ty}}}]}}}}"
        )
        .unwrap();
    }

    fn finish(self) -> Vec<u8> {
        self.buf.into_bytes()
    }
}

fn assert_all_modes_exit(label: &str, bytes: &[u8], expected_rc: i32) {
    // Optional reuse hook: `HYPERLEAN_DUMP_SPEC_DIR=/tmp/spec cargo test --test kernel_spec`
    // writes Arena-layout `good/<label>.ndjson` and `bad/<label>.ndjson` for any external checker.
    if let Ok(dir) = std::env::var("HYPERLEAN_DUMP_SPEC_DIR") {
        let sub = if expected_rc == 0 { "good" } else { "bad" };
        let out_dir = std::path::Path::new(&dir).join(sub);
        std::fs::create_dir_all(&out_dir).unwrap();
        std::fs::write(out_dir.join(format!("{label}.ndjson")), bytes).unwrap();
    }
    for threads in [1usize, 2] {
        let cold = check_cold(bytes, threads);
        assert_eq!(
            cold.exit_code(),
            expected_rc,
            "{label}: cold -j {threads} expected rc={expected_rc}, got {:?}",
            cold.verdict
        );
    }
    let mut session = IncrementalSession::new(2);
    let inc = session.reload_diff(bytes);
    assert_eq!(
        inc.exit_code(),
        expected_rc,
        "{label}: incremental ReloadDiff expected rc={expected_rc}, got {:?}",
        inc.verdict
    );
}

#[test]
fn spec_inductive_open_struct_eta() {
    // Spec: structure eta (`BoxNat.mk (BoxNat.0 b) == b`) must work on open terms inside
    // Phase-1 `check_inductive` (catches `with_scratch` mistakenly setting `deriving = true`).
    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let (box_n, box_c, box_mk_c, _) = b.emit_box_nat(&p);
    let x_n = b.name_str(0, "x");
    let bv0 = b.bvar(0);

    let fam_n = b.name_str(0, "FamBox");
    let fam_ty = b.forall_e(x_n, box_c, p.type0);
    b.add_axiom(fam_n, &[], fam_ty);
    let fam_c = b.cnst(fam_n, &[]);

    let rebox_n = b.name_str(0, "rebox");
    let rebox_ty = b.forall_e(x_n, box_c, box_c);
    let proj0 = b.proj(box_n, 0, bv0);
    let rebox_body = b.app(box_mk_c, proj0);
    let rebox_val = b.lam(x_n, box_c, rebox_body);
    b.add_def(rebox_n, &[], rebox_ty, rebox_val, "{\"regular\":1}");
    let rebox_c = b.cnst(rebox_n, &[]);

    let field_n = b.name_str(0, "FieldEta");
    let field_ty = {
        let rb = b.app(rebox_c, bv0);
        let fam_rb = b.app(fam_c, rb);
        let inner = b.forall_e(x_n, fam_rb, p.type0);
        b.forall_e(x_n, box_c, inner)
    };
    b.add_axiom(field_n, &[], field_ty);
    let field_c = b.cnst(field_n, &[]);

    b.emit_ind_requiring_param_conv(&p, "UsesStructEta", box_c, fam_c, field_c);
    assert_all_modes_exit("spec_inductive_open_struct_eta", &b.finish(), 0);
}

#[test]
fn spec_inductive_open_recursor_major_struct_eta() {
    // Spec: single-constructor structure eta on a recursor major premise
    // (`BoxNat.rec (fun _ => BoxNat) BoxNat.mk b == BoxNat.mk (BoxNat.0 b) == b`)
    // must reduce on open terms inside Phase-1 `check_inductive`.
    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let (_box_n, box_c, box_mk_c, box_rec_n) = b.emit_box_nat(&p);
    let x_n = b.name_str(0, "x");
    let bv0 = b.bvar(0);

    let fam_n = b.name_str(0, "FamBoxRec");
    let fam_ty = b.forall_e(x_n, box_c, p.type0);
    b.add_axiom(fam_n, &[], fam_ty);
    let fam_c = b.cnst(fam_n, &[]);

    // def recId (b : BoxNat) : BoxNat := BoxNat.rec.{1} (fun _ => BoxNat) BoxNat.mk b
    let recid_n = b.name_str(0, "recId");
    let recid_ty = b.forall_e(x_n, box_c, box_c);
    let box_rec_1 = b.cnst(box_rec_n, &[p.l1]);
    let mot = b.lam(x_n, box_c, box_c);
    let recid_body = b.apps(box_rec_1, &[mot, box_mk_c, bv0]);
    let recid_val = b.lam(x_n, box_c, recid_body);
    b.add_def(recid_n, &[], recid_ty, recid_val, "{\"regular\":1}");
    let recid_c = b.cnst(recid_n, &[]);

    let field_n = b.name_str(0, "FieldRecEta");
    let field_ty = {
        let rb = b.app(recid_c, bv0);
        let fam_rb = b.app(fam_c, rb);
        let inner = b.forall_e(x_n, fam_rb, p.type0);
        b.forall_e(x_n, box_c, inner)
    };
    b.add_axiom(field_n, &[], field_ty);
    let field_c = b.cnst(field_n, &[]);

    b.emit_ind_requiring_param_conv(&p, "UsesRecMajorEta", box_c, fam_c, field_c);
    assert_all_modes_exit(
        "spec_inductive_open_recursor_major_struct_eta",
        &b.finish(),
        0,
    );
}

#[test]
fn spec_inductive_open_k_reduction() {
    // Spec: K-recursor reduction (`Eq.rec (fun _ _ => Nat) x h == x` for any proof `h : Eq Nat x x`)
    // must reduce on open terms inside Phase-1 `check_inductive`.
    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let x_n = b.name_str(0, "x");
    let h_n = b.name_str(0, "h");
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);

    // axiom reflProof (n : Nat) : Eq.{1} Nat n n
    let eq_1 = b.cnst(p.eq_n, &[p.l1]);
    let eq_rec_1_1 = b.cnst(p.eq_rec_n, &[p.l1, p.l1]);
    let rp_n = b.name_str(0, "reflProof");
    let rp_ty = {
        let eq_nn = b.apps(eq_1, &[p.nat_c, bv0, bv0]);
        b.forall_e(x_n, p.nat_c, eq_nn)
    };
    b.add_axiom(rp_n, &[], rp_ty);
    let rp_c = b.cnst(rp_n, &[]);

    // def kCast (n : Nat) : Nat := Eq.rec.{1,1} Nat n (fun y _ => Nat) n n (reflProof n)
    let kcast_n = b.name_str(0, "kCast");
    let kcast_ty = b.forall_e(x_n, p.nat_c, p.nat_c);
    let kcast_val = {
        let eq_ny = b.apps(eq_1, &[p.nat_c, bv1, bv0]);
        let mot_inner = b.lam(h_n, eq_ny, p.nat_c);
        let mot = b.lam(x_n, p.nat_c, mot_inner);
        let proof_n = b.app(rp_c, bv0);
        let body = b.apps(eq_rec_1_1, &[p.nat_c, bv0, mot, bv0, bv0, proof_n]);
        b.lam(x_n, p.nat_c, body)
    };
    b.add_def(kcast_n, &[], kcast_ty, kcast_val, "{\"regular\":1}");
    let kcast_c = b.cnst(kcast_n, &[]);

    let fam_n = b.name_str(0, "FamNatK");
    let fam_ty = b.forall_e(x_n, p.nat_c, p.type0);
    b.add_axiom(fam_n, &[], fam_ty);
    let fam_c = b.cnst(fam_n, &[]);

    let field_n = b.name_str(0, "FieldK");
    let field_ty = {
        let kn = b.app(kcast_c, bv0);
        let fam_kn = b.app(fam_c, kn);
        let inner = b.forall_e(x_n, fam_kn, p.type0);
        b.forall_e(x_n, p.nat_c, inner)
    };
    b.add_axiom(field_n, &[], field_ty);
    let field_c = b.cnst(field_n, &[]);

    b.emit_ind_requiring_param_conv(&p, "UsesKRed", p.nat_c, fam_c, field_c);
    assert_all_modes_exit("spec_inductive_open_k_reduction", &b.finish(), 0);
}

#[test]
fn spec_inductive_open_certified_nat_add_unfolding() {
    // Spec: a certified `Nat.add` definition must still unfold symbolically on open terms
    // (`Nat.add n 0 == n`) inside Phase-1 `check_inductive` (catches `deriving = true`
    // suppressing open `HC_NAT_OP` unfolding in `whnf_core`).
    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let x_n = b.name_str(0, "x");
    let y_n = b.name_str(0, "y");
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);

    // def Nat.add (a b : Nat) : Nat := Nat.rec.{1} (fun _ => Nat) a (fun _ ih => Nat.succ ih) b
    let nat_add_n = b.name_str(p.nat_n, "add");
    let nat_add_ty = {
        let inner = b.forall_e(y_n, p.nat_c, p.nat_c);
        b.forall_e(x_n, p.nat_c, inner)
    };
    let nat_rec_1 = b.cnst(p.nat_rec_n, &[p.l1]);
    let nat_add_val = {
        let mot = b.lam(x_n, p.nat_c, p.nat_c);
        let step_body = b.app(p.nat_succ_c, bv0);
        let step1 = b.lam(y_n, p.nat_c, step_body);
        let step = b.lam(x_n, p.nat_c, step1);
        let body = b.apps(nat_rec_1, &[mot, bv1, step, bv0]);
        let l2 = b.lam(y_n, p.nat_c, body);
        b.lam(x_n, p.nat_c, l2)
    };
    b.add_def(nat_add_n, &[], nat_add_ty, nat_add_val, "{\"regular\":1}");
    let nat_add_c = b.cnst(nat_add_n, &[]);

    let fam_n = b.name_str(0, "FamNatAdd");
    let fam_ty = b.forall_e(x_n, p.nat_c, p.type0);
    b.add_axiom(fam_n, &[], fam_ty);
    let fam_c = b.cnst(fam_n, &[]);

    // Field expects `FamNatAdd (Nat.add n 0)` while inductive param has `FamNatAdd n`.
    let field_n = b.name_str(0, "FieldAddZero");
    let field_ty = {
        let n_plus_0 = b.apps(nat_add_c, &[bv0, p.nat_zero_c]);
        let fam_n0 = b.app(fam_c, n_plus_0);
        let inner = b.forall_e(x_n, fam_n0, p.type0);
        b.forall_e(x_n, p.nat_c, inner)
    };
    b.add_axiom(field_n, &[], field_ty);
    let field_c = b.cnst(field_n, &[]);

    b.emit_ind_requiring_param_conv(&p, "UsesNatAddZero", p.nat_c, fam_c, field_c);
    assert_all_modes_exit(
        "spec_inductive_open_certified_nat_add_unfolding",
        &b.finish(),
        0,
    );
}

#[test]
fn spec_fresh_var_does_not_collide_with_canonical_binder_local() {
    // Spec: inductive `fresh_var` parameters (free variables during `check_inductive`) must use
    // a disjoint namespace from canonical `enter_binder_local` indices (`0, 1, 2, ...`).
    // Here an inductive `BadEq (a : Nat)` tries to forge `Eq Nat a b` for an inner bound `(b : Nat)`
    // in its constructor type via `Eq.refl Nat a` — MUST be REJECTED (exit 1)!
    // Before fixing `fresh_var` (`0x8000_0000 | d`), both `a` and `b` could receive `Var(0, Nat)`!
    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let x_n = b.name_str(0, "x");
    let m_n = b.name_str(0, "motive");
    let f_n = b.name_str(0, "f");
    let u_name = b.name_str(0, "u_col");
    let u = b.level_param(u_name);
    let sort_u = b.sort(u);
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let bv2 = b.bvar(2);
    let eq_1 = b.cnst(p.eq_n, &[p.l1]);
    let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);

    // axiom P : ∀ (a : Nat), (∀ (b : Nat), Eq Nat a b -> Type 0) -> Type 0
    // inductive BadInd (a : Nat) : Type 0
    //   | mk (h : (fun (b : Nat) => (Eq.refl Nat a : Eq Nat a b)) a) -- forged!
    // Simpler direct test in recursor type:
    // Define a valid inductive `GoodBind (a : Nat) : Type 0 | mk (f : ∀ (b : Nat), Eq Nat a b -> Nat) : GoodBind a`
    // and check BOTH:
    // (a) valid theorem `∀ (a : Nat), (fun (b : Nat) => Eq.refl Nat b) : ∀ (b : Nat), Eq Nat b b` ACCEPTED,
    // (b) invalid theorem `∀ (a : Nat), (fun (b : Nat) => Eq.refl Nat a) : ∀ (b : Nat), Eq Nat a b` REJECTED!
    // Plus inside `check_inductive`: constructor type with forged `(fun (b : Nat) => Eq.refl Nat a)` applied where `Eq Nat a b` expected!
    let need_n = b.name_str(0, "NeedEq");
    let need_ty = {
        // ∀ (a : Nat) (b : Nat), Eq Nat a b -> Type 0
        let eq_ab = b.apps(eq_1, &[p.nat_c, bv1, bv0]);
        let p3 = b.forall_e(x_n, eq_ab, p.type0);
        let p2 = b.forall_e(x_n, p.nat_c, p3);
        b.forall_e(x_n, p.nat_c, p2)
    };
    b.add_axiom(need_n, &[], need_ty);
    let need_c = b.cnst(need_n, &[]);

    let bad_n = b.name_str(0, "BadCollision");
    let bad_mk_n = b.name_str(bad_n, "mk");
    let bad_rec_n = b.name_str(bad_n, "rec");
    let bad_c = b.cnst(bad_n, &[]);
    let bad_ty = b.forall_e(x_n, p.nat_c, p.type0);
    // Constructor type: ∀ (a : Nat) (b : Nat), NeedEq a b (Eq.refl Nat a) -> BadCollision a
    // Ill-typed because `Eq.refl Nat a : Eq Nat a a`, NOT `Eq Nat a b`!
    let bad_mk_ty = {
        let refl_a = b.apps(eq_refl_1, &[p.nat_c, bv1]);
        let need_ab = b.apps(need_c, &[bv1, bv0, refl_a]);
        let ret = b.app(bad_c, bv2);
        let p3 = b.forall_e(x_n, need_ab, ret);
        let p2 = b.forall_e(x_n, p.nat_c, p3);
        b.forall_e(x_n, p.nat_c, p2)
    };
    let bad_rec_ty = {
        let bad_a = b.app(bad_c, bv0);
        let mot_ty = b.forall_e(x_n, bad_a, sort_u);
        let ret = b.app(bv1, bv0);
        let r2 = b.forall_e(x_n, bad_a, ret);
        let r1 = b.forall_e(m_n, mot_ty, r2);
        b.forall_e(x_n, p.nat_c, r1)
    };
    let dummy_rhs = b.lam(f_n, p.nat_c, bv0);
    writeln!(
        b.buf,
        "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{bad_n},\"levelParams\":[],\"name\":{bad_mk_n},\"numFields\":2,\"numParams\":1,\"type\":{bad_mk_ty}}}],\"recs\":[{{\"all\":[{bad_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{bad_rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":1,\"rules\":[{{\"ctor\":{bad_mk_n},\"nfields\":2,\"rhs\":{dummy_rhs}}}],\"type\":{bad_rec_ty}}}],\"types\":[{{\"all\":[{bad_n}],\"ctors\":[{bad_mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{bad_n},\"numIndices\":0,\"numNested\":0,\"numParams\":1,\"type\":{bad_ty}}}]}}}}"
    )
    .unwrap();
    assert_all_modes_exit("spec_fresh_var_collision_must_reject", &b.finish(), 1);
}

#[test]
fn spec_unfold_plain_bound_closed_trimmed_and_arity() {
    // Spec: walk-first `unfold_plain` + `mk_app1`/`mk_app2` must handle:
    // - `Bound` body (direct arg projection: `fst`, `snd`)
    // - Closed body (`constZero`)
    // - Trimmed `fact_mask` body skipping unused intermediate params (`skipMid`)
    // - Over-applied higher-order def (`applyTwice`)
    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let x_n = b.name_str(0, "x");
    let y_n = b.name_str(0, "y");
    let z_n = b.name_str(0, "z");
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let bv2 = b.bvar(2);
    let eq_1 = b.cnst(p.eq_n, &[p.l1]);
    let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);

    // def sndNat (x y : Nat) : Nat := y  (Bound(0))
    let snd_n = b.name_str(0, "sndNat");
    let bin_ty = {
        let t1 = b.forall_e(y_n, p.nat_c, p.nat_c);
        b.forall_e(x_n, p.nat_c, t1)
    };
    let snd_val = {
        let l1 = b.lam(y_n, p.nat_c, bv0);
        b.lam(x_n, p.nat_c, l1)
    };
    b.add_def(snd_n, &[], bin_ty, snd_val, "{\"regular\":1}");
    let snd_c = b.cnst(snd_n, &[]);

    // def constZero (x y : Nat) : Nat := Nat.zero  (closed body)
    let cz_n = b.name_str(0, "constZero");
    let cz_val = {
        let l1 = b.lam(y_n, p.nat_c, p.nat_zero_c);
        b.lam(x_n, p.nat_c, l1)
    };
    b.add_def(cz_n, &[], bin_ty, cz_val, "{\"regular\":1}");
    let cz_c = b.cnst(cz_n, &[]);

    // def skipMid (x _y z : Nat) : Nat := sndNat x (Nat.succ z)  (trimmed fact_mask: drops _y)
    let sm_n = b.name_str(0, "skipMid");
    let tri_ty = {
        let t2 = b.forall_e(z_n, p.nat_c, p.nat_c);
        let t1 = b.forall_e(y_n, p.nat_c, t2);
        b.forall_e(x_n, p.nat_c, t1)
    };
    let sm_val = {
        let sz = b.app(p.nat_succ_c, bv0);
        let body = b.apps(snd_c, &[bv2, sz]);
        let l3 = b.lam(z_n, p.nat_c, body);
        let l2 = b.lam(y_n, p.nat_c, l3);
        b.lam(x_n, p.nat_c, l2)
    };
    b.add_def(sm_n, &[], tri_ty, sm_val, "{\"regular\":1}");
    let sm_c = b.cnst(sm_n, &[]);

    // def mkSuccFn (_x : Nat) : Nat -> Nat := fun z => Nat.succ z  (over-applied when given 2 args!)
    let msf_n = b.name_str(0, "mkSuccFn");
    let msf_ty = bin_ty;
    let msf_val = {
        let body = b.app(p.nat_succ_c, bv0);
        let inner = b.lam(z_n, p.nat_c, body);
        b.lam(x_n, p.nat_c, inner)
    };
    b.add_def(msf_n, &[], msf_ty, msf_val, "{\"regular\":1}");
    let msf_c = b.cnst(msf_n, &[]);

    // thm ok : ∀ (a b c : Nat), Eq Nat (skipMid a b (constZero a c)) (mkSuccFn b Nat.zero)
    // LHS = sndNat a (Nat.succ (constZero a c)) = Nat.succ Nat.zero
    // RHS = Nat.succ Nat.zero
    let ok_n = b.name_str(0, "ok_unfold_plain");
    let one = b.app(p.nat_succ_c, p.nat_zero_c);
    let ok_ty = {
        let cz_ac = b.apps(cz_c, &[bv2, bv0]);
        let lhs = b.apps(sm_c, &[bv2, bv1, cz_ac]);
        let rhs = b.apps(msf_c, &[bv1, p.nat_zero_c]);
        let eq = b.apps(eq_1, &[p.nat_c, lhs, rhs]);
        let t3 = b.forall_e(z_n, p.nat_c, eq);
        let t2 = b.forall_e(y_n, p.nat_c, t3);
        b.forall_e(x_n, p.nat_c, t2)
    };
    let ok_val = {
        let pf = b.apps(eq_refl_1, &[p.nat_c, one]);
        let l3 = b.lam(z_n, p.nat_c, pf);
        let l2 = b.lam(y_n, p.nat_c, l3);
        b.lam(x_n, p.nat_c, l2)
    };
    b.add_thm(ok_n, &[], ok_ty, ok_val);
    assert_all_modes_exit(
        "spec_unfold_plain_bound_closed_trimmed_and_arity",
        &b.finish(),
        0,
    );
}

#[test]
fn spec_universe_poly_prop_vs_type_proof_irrelevance() {
    // Spec: a universe-polymorphic 2-constructor inductive `Two.{u} : Sort u` MUST satisfy
    // proof irrelevance when instantiated at `u = 0` (`Two.{0} : Prop`, so `a == b`),
    // while its `Type 0` instantiation (`Two.{1} : Type 0`) MUST REJECT `a == b`.
    // Guards `CtorMeta::non_prop` against misclassifying universe-polymorphic `Sort u` as non-Prop!
    let make_case = |at_prop: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u_two");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let f_n = b.name_str(0, "f");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv3 = b.bvar(3);

        // inductive Two.{u} : Sort u | a | b
        let two_n = b.name_str(0, "Two");
        let two_a_n = b.name_str(two_n, "a");
        let two_b_n = b.name_str(two_n, "b");
        let two_rec_n = b.name_str(two_n, "rec");
        let two_u = b.cnst(two_n, &[u]);
        let two_a_u = b.cnst(two_a_n, &[u]);
        let two_b_u = b.cnst(two_b_n, &[u]);
        // Non-Prop-only recursor into Prop (`Sort 0`, since `Two.{u}` can be in `Prop` with 2 ctors)
        let mot_ty = b.forall_e(x_n, two_u, p.prop);
        let min_a = b.app(bv0, two_a_u);
        let min_b = b.app(bv1, two_b_u);
        let rec_ty = {
            let ret = b.app(bv3, bv0);
            let r3 = b.forall_e(x_n, two_u, ret);
            let r2 = b.forall_e(f_n, min_b, r3);
            let r1 = b.forall_e(f_n, min_a, r2);
            b.forall_e(m_n, mot_ty, r1)
        };
        let rule_a = {
            let l2 = b.lam(f_n, min_b, bv1);
            let l1 = b.lam(f_n, min_a, l2);
            b.lam(m_n, mot_ty, l1)
        };
        let rule_b = {
            let l2 = b.lam(f_n, min_b, bv0);
            let l1 = b.lam(f_n, min_a, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{two_n},\"levelParams\":[{u_name}],\"name\":{two_a_n},\"numFields\":0,\"numParams\":0,\"type\":{two_u}}},{{\"cidx\":1,\"induct\":{two_n},\"levelParams\":[{u_name}],\"name\":{two_b_n},\"numFields\":0,\"numParams\":0,\"type\":{two_u}}}],\"recs\":[{{\"all\":[{two_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{two_rec_n},\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{two_a_n},\"nfields\":0,\"rhs\":{rule_a}}},{{\"ctor\":{two_b_n},\"nfields\":0,\"rhs\":{rule_b}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{two_n}],\"ctors\":[{two_a_n},{two_b_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[{u_name}],\"name\":{two_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{sort_u}}}]}}}}"
        )
        .unwrap();

        let lvl = if at_prop { 0 } else { p.l1 };
        let eq_c = b.cnst(p.eq_n, &[lvl]);
        let eq_refl_c = b.cnst(p.eq_refl_n, &[lvl]);
        let two_t = b.cnst(two_n, &[lvl]);
        let ta = b.cnst(two_a_n, &[lvl]);
        let tb = b.cnst(two_b_n, &[lvl]);

        // thm check_irrel : Eq.{lvl} Two.{lvl} Two.a.{lvl} Two.b.{lvl} := Eq.refl Two.a
        let thm_n = b.name_str(0, "check_two_irrel");
        let thm_ty = b.apps(eq_c, &[two_t, ta, tb]);
        let thm_val = b.apps(eq_refl_c, &[two_t, ta]);
        b.add_thm(thm_n, &[], thm_ty, thm_val);
        b.finish()
    };

    // At Prop (u = 0): MUST ACCEPT (proof irrelevance)
    assert_all_modes_exit("spec_poly_two_at_prop_accept", &make_case(true), 0);
    // At Type 0 (u = 1): MUST REJECT (distinct data constructors)
    assert_all_modes_exit("spec_poly_two_at_type_reject", &make_case(false), 1);
}

#[test]
fn spec_quotient_lift_reduction_and_inside_inductive() {
    // Spec: `Quot.lift f h (Quot.mk r a) == f a` must reduce on open terms both in Phase 2
    // AND inside Phase-1 `check_inductive` (`with_scratch`).
    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let u_name = b.name_str(0, "u_q");
    let v_name = b.name_str(0, "v_q");
    let u = b.level_param(u_name);
    let v = b.level_param(v_name);
    let sort_u = b.sort(u);
    let sort_v = b.sort(v);
    let x_n = b.name_str(0, "x");
    let a_n = b.name_str(0, "a");
    let b_n = b.name_str(0, "b");
    let r_n = b.name_str(0, "r");
    let f_n = b.name_str(0, "f");
    let h_n = b.name_str(0, "h");
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let bv2 = b.bvar(2);
    let bv3 = b.bvar(3);
    let bv4 = b.bvar(4);

    let quot_n = b.name_str(0, "Quot");
    let quot_mk_n = b.name_str(quot_n, "mk");
    let quot_lift_n = b.name_str(quot_n, "lift");

    // Quot : ∀ {α : Sort u}, (α -> α -> Prop) -> Sort u
    let quot_ty = {
        let rel_ty = {
            let p2 = b.forall_e(b_n, bv1, p.prop);
            b.forall_e(a_n, bv0, p2)
        };
        let p2 = b.forall_e(r_n, rel_ty, sort_u);
        b.forall_e(a_n, sort_u, p2)
    };
    writeln!(
        b.buf,
        "{{\"quot\":{{\"kind\":\"type\",\"levelParams\":[{u_name}],\"name\":{quot_n},\"type\":{quot_ty}}}}}"
    )
    .unwrap();
    let quot_u = b.cnst(quot_n, &[u]);

    // Quot.mk : ∀ {α : Sort u} (r : α -> α -> Prop), α -> Quot r
    let quot_mk_ty = {
        let rel_ty = {
            let p2 = b.forall_e(b_n, bv1, p.prop);
            b.forall_e(a_n, bv0, p2)
        };
        let q_ar = b.apps(quot_u, &[bv2, bv1]);
        let p3 = b.forall_e(a_n, bv1, q_ar);
        let p2 = b.forall_e(r_n, rel_ty, p3);
        b.forall_e(a_n, sort_u, p2)
    };
    writeln!(
        b.buf,
        "{{\"quot\":{{\"kind\":\"ctor\",\"levelParams\":[{u_name}],\"name\":{quot_mk_n},\"type\":{quot_mk_ty}}}}}"
    )
    .unwrap();

    // Quot.lift : ∀ {α : Sort u} {r : α -> α -> Prop} {β : Sort v} (f : α -> β),
    //   (∀ a b, r a b -> Eq β (f a) (f b)) -> Quot r -> β
    let eq_v = b.cnst(p.eq_n, &[v]);
    let quot_lift_ty = {
        let rel_ty = {
            let p2 = b.forall_e(b_n, bv1, p.prop);
            b.forall_e(a_n, bv0, p2)
        };
        // depth: α=2, r=1, β=0
        let f_ty = b.forall_e(a_n, bv2, bv1);
        // depth: α=3, r=2, β=1, f=0
        let h_ty = {
            // depth at a: α=3; at b: α=4; at rab: α=5, r=4, β=3, f=2, a=1, b=0;
            // inside h: α=6, r=5, β=4, f=3, a=2, b=1, h=0
            let rab = b.apps(bv4, &[bv1, bv0]);
            let fa = b.app(bv3, bv2);
            let fb = b.app(bv3, bv1);
            let eq_fafb = b.apps(eq_v, &[bv4, fa, fb]);
            let p3 = b.forall_e(h_n, rab, eq_fafb);
            let p2 = b.forall_e(b_n, bv4, p3);
            b.forall_e(a_n, bv3, p2)
        };
        // depth: α=4, r=3, β=2, f=1, h=0
        let q_ar = b.apps(quot_u, &[bv4, bv3]);
        // inside q: β=3
        let p6 = b.forall_e(x_n, q_ar, bv3);
        let p5 = b.forall_e(h_n, h_ty, p6);
        let p4 = b.forall_e(f_n, f_ty, p5);
        let p3 = b.forall_e(b_n, sort_v, p4);
        let p2 = b.forall_e(r_n, rel_ty, p3);
        b.forall_e(a_n, sort_u, p2)
    };
    writeln!(
        b.buf,
        "{{\"quot\":{{\"kind\":\"lift\",\"levelParams\":[{u_name},{v_name}],\"name\":{quot_lift_n},\"type\":{quot_lift_ty}}}}}"
    )
    .unwrap();

    // def qliftId (n : Nat) : Nat := Quot.lift.{1,1} Nat (Eq.{1} Nat) Nat (fun x => x) (fun _ _ h => h) (Quot.mk.{1} Nat (Eq.{1} Nat) n)
    let eq_1 = b.cnst(p.eq_n, &[p.l1]);
    let eq_nat = b.app(eq_1, p.nat_c);
    let qmk_1 = b.cnst(quot_mk_n, &[p.l1]);
    let qlift_11 = b.cnst(quot_lift_n, &[p.l1, p.l1]);
    let qid_n = b.name_str(0, "qliftId");
    let qid_ty = b.forall_e(x_n, p.nat_c, p.nat_c);
    let qid_val = {
        let id_fn = b.lam(x_n, p.nat_c, bv0);
        let eq_ab = b.apps(eq_1, &[p.nat_c, bv1, bv0]);
        let h_pf = {
            let l3 = b.lam(h_n, eq_ab, bv0);
            let l2 = b.lam(b_n, p.nat_c, l3);
            b.lam(a_n, p.nat_c, l2)
        };
        let mk_n = b.apps(qmk_1, &[p.nat_c, eq_nat, bv0]);
        let body = b.apps(qlift_11, &[p.nat_c, eq_nat, p.nat_c, id_fn, h_pf, mk_n]);
        b.lam(x_n, p.nat_c, body)
    };
    b.add_def(qid_n, &[], qid_ty, qid_val, "{\"regular\":1}");
    let qid_c = b.cnst(qid_n, &[]);

    let fam_n = b.name_str(0, "FamQuot");
    let fam_ty = b.forall_e(x_n, p.nat_c, p.type0);
    b.add_axiom(fam_n, &[], fam_ty);
    let fam_c = b.cnst(fam_n, &[]);

    let field_n = b.name_str(0, "FieldQuot");
    let field_ty = {
        let qn = b.app(qid_c, bv0);
        let fq = b.app(fam_c, qn);
        let inner = b.forall_e(x_n, fq, p.type0);
        b.forall_e(x_n, p.nat_c, inner)
    };
    b.add_axiom(field_n, &[], field_ty);
    let field_c = b.cnst(field_n, &[]);

    b.emit_ind_requiring_param_conv(&p, "UsesQuotLift", p.nat_c, fam_c, field_c);
    assert_all_modes_exit(
        "spec_quotient_lift_reduction_and_inside_inductive",
        &b.finish(),
        0,
    );
}

#[test]
fn spec_let_zeta_inside_inductive_and_ill_typed_let_reject() {
    // Spec: (1) dependent `let x : Nat := n in Fam x` reduces via zeta inside `check_inductive`;
    //       (2) an ill-typed `let x : Nat := Type 0 in Nat.zero` MUST be REJECTED!
    let make_good = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let bv0 = b.bvar(0);

        let fam_n = b.name_str(0, "FamLet");
        let fam_ty = b.forall_e(x_n, p.nat_c, p.type0);
        b.add_axiom(fam_n, &[], fam_ty);
        let fam_c = b.cnst(fam_n, &[]);

        // Field expects `let y : Nat := n in FamLet y` while inductive param has `FamLet n`.
        let field_n = b.name_str(0, "FieldLet");
        let field_ty = {
            let fam_y = b.app(fam_c, bv0);
            let let_fam = b.let_e(x_n, p.nat_c, bv0, fam_y);
            let inner = b.forall_e(x_n, let_fam, p.type0);
            b.forall_e(x_n, p.nat_c, inner)
        };
        b.add_axiom(field_n, &[], field_ty);
        let field_c = b.cnst(field_n, &[]);

        b.emit_ind_requiring_param_conv(&p, "UsesLetZeta", p.nat_c, fam_c, field_c);
        b.finish()
    };
    assert_all_modes_exit("spec_let_zeta_inside_inductive", &make_good(), 0);

    let make_bad = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let bad_n = b.name_str(0, "bad_let");
        // let x : Nat := Type 0 in Nat.zero  (value Type 0 does not have type Nat!)
        let bad_val = b.let_e(x_n, p.nat_c, p.type0, p.nat_zero_c);
        b.add_def(bad_n, &[], p.nat_c, bad_val, "{\"regular\":1}");
        b.finish()
    };
    assert_all_modes_exit("spec_ill_typed_let_reject", &make_bad(), 1);
}

#[test]
fn spec_fun_eta_and_infer_spine_bound_codomain_bypass() {
    // Spec:
    // (1) Function eta (`fun x => f x == f`) works inside `check_inductive` and Phase 2.
    // (2) `infer_spine` `Bound` Pi-body bypass (`!r.is_typed() && body.tag == TermTag::Bound`)
    //     handles both `body.a == 0` (`∀ α, α`) and `body.a > 0` (`∀ α β, α -> β -> α`),
    //     and rejects mismatched argument types.
    let make_case = |corrupt_arg: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let y_n = b.name_str(0, "y");
        let a_n = b.name_str(0, "a");
        let b_n = b.name_str(0, "b");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv3 = b.bvar(3);
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);

        let fn_ty = b.forall_e(x_n, p.nat_c, p.nat_c);
        // def etaWrap (f : Nat -> Nat) : Nat -> Nat := fun x => f x
        let ew_n = b.name_str(0, "etaWrap");
        let ew_ty = b.forall_e(x_n, fn_ty, fn_ty);
        let ew_val = {
            let fx = b.app(bv1, bv0);
            let inner = b.lam(x_n, p.nat_c, fx);
            b.lam(x_n, fn_ty, inner)
        };
        b.add_def(ew_n, &[], ew_ty, ew_val, "{\"regular\":1}");
        let ew_c = b.cnst(ew_n, &[]);

        let fam_n = b.name_str(0, "FamFn");
        let fam_ty = b.forall_e(x_n, fn_ty, p.type0);
        b.add_axiom(fam_n, &[], fam_ty);
        let fam_c = b.cnst(fam_n, &[]);

        let field_n = b.name_str(0, "FieldFunEta");
        let field_ty = {
            let ef = b.app(ew_c, bv0);
            let fam_ef = b.app(fam_c, ef);
            let inner = b.forall_e(x_n, fam_ef, p.type0);
            b.forall_e(x_n, fn_ty, inner)
        };
        b.add_axiom(field_n, &[], field_ty);
        let field_c = b.cnst(field_n, &[]);
        b.emit_ind_requiring_param_conv(&p, "UsesFunEta", fn_ty, fam_c, field_c);

        // axiom pick1 : ∀ (α : Type 0) (β : Type 0), α -> β -> α  (codomain is Bound(3)!)
        let pick1_n = b.name_str(0, "pick1");
        let pick1_ty = {
            let p4 = b.forall_e(y_n, bv1, bv3);
            let p3 = b.forall_e(x_n, bv1, p4);
            let p2 = b.forall_e(b_n, p.type0, p3);
            b.forall_e(a_n, p.type0, p2)
        };
        b.add_axiom(pick1_n, &[], pick1_ty);
        let pick1_c = b.cnst(pick1_n, &[]);

        // axiom anyVal : ∀ (α : Type 0), α  (codomain is Bound(0)!)
        let any_n = b.name_str(0, "anyVal");
        let any_ty = b.forall_e(a_n, p.type0, bv0);
        b.add_axiom(any_n, &[], any_ty);
        let any_c = b.cnst(any_n, &[]);

        let chk_n = b.name_str(0, "check_bound_codomain");
        let any_nat = b.app(any_c, p.nat_c);
        // β = Prop : Type 0; valid value of Prop is `Eq Nat 0 0`? Simpler: β = Nat : Type 0, valid val = Nat.zero, bad val = Prop!
        let second_arg = if corrupt_arg { p.prop } else { p.nat_zero_c };
        let picked = b.apps(pick1_c, &[p.nat_c, p.nat_c, any_nat, second_arg]);
        let eq_ty = b.apps(eq_1, &[p.nat_c, picked, picked]);
        let eq_pf = b.apps(eq_refl_1, &[p.nat_c, picked]);
        b.add_thm(chk_n, &[], eq_ty, eq_pf);
        b.finish()
    };

    assert_all_modes_exit("spec_fun_eta_and_bound_codomain_ok", &make_case(false), 0);
    assert_all_modes_exit("spec_bound_codomain_bad_arg_reject", &make_case(true), 1);
}

#[test]
fn spec_unit_like_struct_eta_vs_indexed_no_eta() {
    // Spec:
    // (1) Unindexed 0-field structure `MyUnit : Type 0 | mk : MyUnit`: any `x y : MyUnit` are def-eq
    //     (tested inside BOTH `check_inductive` and Phase 2).
    // (2) Indexed 0-field inductive `IdxUnit : Nat -> Type 0 | mk : IdxUnit 0`: `x y : IdxUnit 0`
    //     MUST NOT be treated as def-eq by unit-like eta!
    let make_unit_ok = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u_unit");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let f_n = b.name_str(0, "f");
        let bv0 = b.bvar(0);
        let bv2 = b.bvar(2);

        let unit_n = b.name_str(0, "MyUnit");
        let unit_mk_n = b.name_str(unit_n, "mk");
        let unit_rec_n = b.name_str(unit_n, "rec");
        let unit_c = b.cnst(unit_n, &[]);
        let unit_mk_c = b.cnst(unit_mk_n, &[]);
        let mot_ty = b.forall_e(x_n, unit_c, sort_u);
        let min_ty = b.app(bv0, unit_mk_c);
        let rec_ty = {
            let ret = b.app(bv2, bv0);
            let r2 = b.forall_e(x_n, unit_c, ret);
            let r1 = b.forall_e(f_n, min_ty, r2);
            b.forall_e(m_n, mot_ty, r1)
        };
        let rhs = {
            let l2 = b.lam(f_n, min_ty, bv0);
            b.lam(m_n, mot_ty, l2)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{unit_n},\"levelParams\":[],\"name\":{unit_mk_n},\"numFields\":0,\"numParams\":0,\"type\":{unit_c}}}],\"recs\":[{{\"all\":[{unit_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{unit_rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{unit_mk_n},\"nfields\":0,\"rhs\":{rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{unit_n}],\"ctors\":[{unit_mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{unit_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();

        let fam_n = b.name_str(0, "FamUnit");
        let fam_ty = b.forall_e(x_n, unit_c, p.type0);
        b.add_axiom(fam_n, &[], fam_ty);
        let fam_c = b.cnst(fam_n, &[]);

        // Field expects `FamUnit MyUnit.mk` while param has `FamUnit x` (requires unit-like eta!).
        let field_n = b.name_str(0, "FieldUnitEta");
        let field_ty = {
            let fam_mk = b.app(fam_c, unit_mk_c);
            let inner = b.forall_e(x_n, fam_mk, p.type0);
            b.forall_e(x_n, unit_c, inner)
        };
        b.add_axiom(field_n, &[], field_ty);
        let field_c = b.cnst(field_n, &[]);

        b.emit_ind_requiring_param_conv(&p, "UsesUnitEta", unit_c, fam_c, field_c);
        b.finish()
    };
    assert_all_modes_exit("spec_unit_like_struct_eta_accept", &make_unit_ok(), 0);

    let make_indexed_reject = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u_idx");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let f_n = b.name_str(0, "f");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv3 = b.bvar(3);
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);

        let idx_n = b.name_str(0, "IdxUnit");
        let idx_mk_n = b.name_str(idx_n, "mk");
        let idx_rec_n = b.name_str(idx_n, "rec");
        let idx_c = b.cnst(idx_n, &[]);
        let idx_mk_c = b.cnst(idx_mk_n, &[]);
        let idx_ty = b.forall_e(x_n, p.nat_c, p.type0);
        let idx_0 = b.app(idx_c, p.nat_zero_c);
        let mot_ty = {
            let ix = b.app(idx_c, bv0);
            let inner = b.forall_e(x_n, ix, sort_u);
            b.forall_e(x_n, p.nat_c, inner)
        };
        let min_ty = b.apps(bv0, &[p.nat_zero_c, idx_mk_c]);
        let rec_ty = {
            let ix = b.app(idx_c, bv0);
            let ret = b.apps(bv3, &[bv1, bv0]);
            let r3 = b.forall_e(x_n, ix, ret);
            let r2 = b.forall_e(x_n, p.nat_c, r3);
            let r1 = b.forall_e(f_n, min_ty, r2);
            b.forall_e(m_n, mot_ty, r1)
        };
        let rhs = {
            let l2 = b.lam(f_n, min_ty, bv0);
            b.lam(m_n, mot_ty, l2)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{idx_n},\"levelParams\":[],\"name\":{idx_mk_n},\"numFields\":0,\"numParams\":0,\"type\":{idx_0}}}],\"recs\":[{{\"all\":[{idx_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{idx_rec_n},\"numIndices\":1,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{idx_mk_n},\"nfields\":0,\"rhs\":{rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{idx_n}],\"ctors\":[{idx_mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{idx_n},\"numIndices\":1,\"numNested\":0,\"numParams\":0,\"type\":{idx_ty}}}]}}}}"
        )
        .unwrap();

        // Trying to prove `∀ (x : IdxUnit 0), Eq (IdxUnit 0) x IdxUnit.mk` by refl MUST REJECT!
        let bad_n = b.name_str(0, "bad_indexed_eta");
        let bad_ty = {
            let eq = b.apps(eq_1, &[idx_0, bv0, idx_mk_c]);
            b.forall_e(x_n, idx_0, eq)
        };
        let bad_val = {
            let pf = b.apps(eq_refl_1, &[idx_0, bv0]);
            b.lam(x_n, idx_0, pf)
        };
        b.add_thm(bad_n, &[], bad_ty, bad_val);
        b.finish()
    };
    assert_all_modes_exit("spec_indexed_unit_must_not_eta", &make_indexed_reject(), 1);
}

#[test]
fn spec_prop_struct_proj_allowed_vs_nonprop_forbidden() {
    // Spec: projecting a `Prop` field from a `Prop` structure (`MyAnd.0`) MUST ACCEPT;
    // projecting a non-`Prop` (`Nat`) field from a `Prop` structure (`NonemptyNat.0`) MUST REJECT!
    let make_prop_ok = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let a_n = b.name_str(0, "a");
        let b_n = b.name_str(0, "b");
        let h_n = b.name_str(0, "h");
        let m_n = b.name_str(0, "motive");
        let f_n = b.name_str(0, "f");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let bv4 = b.bvar(4);

        // structure MyAnd (a b : Prop) : Prop where intro :: (left : a) (right : b)
        // Note: all fields live in Prop, so Lean grants large elimination (`MyAnd.rec.{u}`).
        let u_name = b.name_str(0, "u_and");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let and_n = b.name_str(0, "MyAnd");
        let and_mk_n = b.name_str(and_n, "intro");
        let and_rec_n = b.name_str(and_n, "rec");
        let and_c = b.cnst(and_n, &[]);
        let and_mk_c = b.cnst(and_mk_n, &[]);
        let and_ty = {
            let p2 = b.forall_e(b_n, p.prop, p.prop);
            b.forall_e(a_n, p.prop, p2)
        };
        let and_mk_ty = {
            // a=3, b=2, l=1, r=0
            let ret = b.apps(and_c, &[bv3, bv2]);
            let p4 = b.forall_e(h_n, bv1, ret);
            let p3 = b.forall_e(h_n, bv1, p4);
            let p2 = b.forall_e(b_n, p.prop, p3);
            b.forall_e(a_n, p.prop, p2)
        };
        let and_rec_ty = {
            let and_ab = b.apps(and_c, &[bv1, bv0]);
            let mot_ty = b.forall_e(h_n, and_ab, sort_u);
            let min_ty = {
                // a=4, b=3, m=2, l=1, r=0
                let mk = b.apps(and_mk_c, &[bv4, bv3, bv1, bv0]);
                let ret = b.app(bv2, mk);
                let p2 = b.forall_e(h_n, bv2, ret);
                b.forall_e(h_n, bv2, p2)
            };
            let and_ab_4 = b.apps(and_c, &[bv3, bv2]);
            let ret = b.app(bv2, bv0);
            let r5 = b.forall_e(h_n, and_ab_4, ret);
            let r4 = b.forall_e(f_n, min_ty, r5);
            let r3 = b.forall_e(m_n, mot_ty, r4);
            let r2 = b.forall_e(b_n, p.prop, r3);
            b.forall_e(a_n, p.prop, r2)
        };
        let and_rhs = {
            let and_ab = b.apps(and_c, &[bv1, bv0]);
            let mot_ty = b.forall_e(h_n, and_ab, sort_u);
            let min_ty = {
                let mk = b.apps(and_mk_c, &[bv4, bv3, bv1, bv0]);
                let ret = b.app(bv2, mk);
                let p2 = b.forall_e(h_n, bv2, ret);
                b.forall_e(h_n, bv2, p2)
            };
            // depth: a=5, b=4, m=3, f=2, l=1, r=0
            let body = b.apps(bv2, &[bv1, bv0]);
            let l6 = b.lam(h_n, bv3, body);
            let l5 = b.lam(h_n, bv3, l6);
            let l4 = b.lam(f_n, min_ty, l5);
            let l3 = b.lam(m_n, mot_ty, l4);
            let l2 = b.lam(b_n, p.prop, l3);
            b.lam(a_n, p.prop, l2)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{and_n},\"levelParams\":[],\"name\":{and_mk_n},\"numFields\":2,\"numParams\":2,\"type\":{and_mk_ty}}}],\"recs\":[{{\"all\":[{and_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{and_rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":2,\"rules\":[{{\"ctor\":{and_mk_n},\"nfields\":2,\"rhs\":{and_rhs}}}],\"type\":{and_rec_ty}}}],\"types\":[{{\"all\":[{and_n}],\"ctors\":[{and_mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{and_n},\"numIndices\":0,\"numNested\":0,\"numParams\":2,\"type\":{and_ty}}}]}}}}"
        )
        .unwrap();

        // thm getLeft (a b : Prop) (h : MyAnd a b) : a := MyAnd.0 h
        let gl_n = b.name_str(0, "getLeft");
        let gl_ty = {
            let and_ab = b.apps(and_c, &[bv1, bv0]);
            let p3 = b.forall_e(h_n, and_ab, bv2);
            let p2 = b.forall_e(b_n, p.prop, p3);
            b.forall_e(a_n, p.prop, p2)
        };
        let gl_val = {
            let and_ab = b.apps(and_c, &[bv1, bv0]);
            let p0 = b.proj(and_n, 0, bv0);
            let l3 = b.lam(h_n, and_ab, p0);
            let l2 = b.lam(b_n, p.prop, l3);
            b.lam(a_n, p.prop, l2)
        };
        b.add_thm(gl_n, &[], gl_ty, gl_val);
        b.finish()
    };
    assert_all_modes_exit("spec_prop_struct_proj_prop_field_ok", &make_prop_ok(), 0);

    let make_data_reject = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let h_n = b.name_str(0, "h");
        let m_n = b.name_str(0, "motive");
        let f_n = b.name_str(0, "f");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);

        // inductive HasNat : Prop | intro (n : Nat) : HasNat
        let hn_n = b.name_str(0, "HasNat");
        let hn_mk_n = b.name_str(hn_n, "intro");
        let hn_rec_n = b.name_str(hn_n, "rec");
        let hn_c = b.cnst(hn_n, &[]);
        let hn_mk_c = b.cnst(hn_mk_n, &[]);
        let hn_mk_ty = b.forall_e(x_n, p.nat_c, hn_c);
        let mot_ty = b.forall_e(h_n, hn_c, p.prop);
        let min_ty = {
            let mk = b.app(hn_mk_c, bv0);
            let ret = b.app(bv1, mk);
            b.forall_e(x_n, p.nat_c, ret)
        };
        let rec_ty = {
            let ret = b.app(bv2, bv0);
            let r3 = b.forall_e(h_n, hn_c, ret);
            let r2 = b.forall_e(f_n, min_ty, r3);
            b.forall_e(m_n, mot_ty, r2)
        };
        let rhs = {
            let body = b.app(bv1, bv0);
            let l3 = b.lam(x_n, p.nat_c, body);
            let l2 = b.lam(f_n, min_ty, l3);
            b.lam(m_n, mot_ty, l2)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{hn_n},\"levelParams\":[],\"name\":{hn_mk_n},\"numFields\":1,\"numParams\":0,\"type\":{hn_mk_ty}}}],\"recs\":[{{\"all\":[{hn_n}],\"k\":false,\"levelParams\":[],\"name\":{hn_rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{hn_mk_n},\"nfields\":1,\"rhs\":{rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{hn_n}],\"ctors\":[{hn_mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{hn_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{prop}}}]}}}}",
            prop = p.prop
        )
        .unwrap();

        // def leakNat (h : HasNat) : Nat := HasNat.0 h  (MUST REJECT: projecting Nat out of Prop!)
        let leak_n = b.name_str(0, "leakNat");
        let leak_ty = b.forall_e(h_n, hn_c, p.nat_c);
        let proj_h = b.proj(hn_n, 0, bv0);
        let leak_val = b.lam(h_n, hn_c, proj_h);
        b.add_def(leak_n, &[], leak_ty, leak_val, "{\"regular\":1}");
        b.finish()
    };
    assert_all_modes_exit(
        "spec_prop_struct_proj_data_field_reject",
        &make_data_reject(),
        1,
    );
}

#[test]
fn spec_mutual_inductive_even_odd_iota_and_corrupted_rec() {
    // Spec: mutual inductive block (`Even` / `Odd`) must validate both recursors, reduce
    // mutual iota rules (`Even.rec ... (Even.succ (Odd.succ Even.zero))`), and REJECT a corrupted rule.
    let make_mutual = |corrupt_rule: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u_mut");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m1_n = b.name_str(0, "m1");
        let m2_n = b.name_str(0, "m2");
        let f_n = b.name_str(0, "f");
        let ih_n = b.name_str(0, "ih");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let bv4 = b.bvar(4);
        let bv5 = b.bvar(5);
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);

        let even_n = b.name_str(0, "Even");
        let ez_n = b.name_str(even_n, "zero");
        let es_n = b.name_str(even_n, "succ");
        let erec_n = b.name_str(even_n, "rec");
        let odd_n = b.name_str(0, "Odd");
        let os_n = b.name_str(odd_n, "succ");
        let orec_n = b.name_str(odd_n, "rec");

        let even_c = b.cnst(even_n, &[]);
        let ez_c = b.cnst(ez_n, &[]);
        let es_c = b.cnst(es_n, &[]);
        let odd_c = b.cnst(odd_n, &[]);
        let os_c = b.cnst(os_n, &[]);
        let erec_u = b.cnst(erec_n, &[u]);
        let orec_u = b.cnst(orec_n, &[u]);

        let es_ty = b.forall_e(x_n, odd_c, even_c);
        let os_ty = b.forall_e(x_n, even_c, odd_c);

        // Motives: m1 : Even -> Sort u, m2 : Odd -> Sort u
        let m1_ty = b.forall_e(x_n, even_c, sort_u);
        let m2_ty = b.forall_e(x_n, odd_c, sort_u);
        // Minors (under m1, m2):
        // min_ez : m1 Even.zero   (depth: m1=1, m2=0)
        let min_ez = b.app(bv1, ez_c);
        // min_es : (o : Odd) -> m2 o -> m1 (Even.succ o)  (depth: m1=2, m2=1, min_ez=0)
        let min_es = {
            let m2o = b.app(bv2, bv0);
            let eso = b.app(es_c, bv1);
            let ret = b.app(bv4, eso);
            let p2 = b.forall_e(ih_n, m2o, ret);
            b.forall_e(x_n, odd_c, p2)
        };
        // min_os : (e : Even) -> m1 e -> m2 (Odd.succ e)  (depth: m1=3, m2=2, min_ez=1, min_es=0)
        let min_os = {
            let m1e = b.app(bv4, bv0);
            let ose = b.app(os_c, bv1);
            let ret = b.app(bv4, ose);
            let p2 = b.forall_e(ih_n, m1e, ret);
            b.forall_e(x_n, even_c, p2)
        };

        let wrap_rec_ty = |b: &mut SpecBuilder, major_ty: u32, mot_bv: u32| -> u32 {
            // under m1=5, m2=4, min_ez=3, min_es=2, min_os=1, major=0
            let ret = b.app(mot_bv, bv0);
            let r5 = b.forall_e(x_n, major_ty, ret);
            let r4 = b.forall_e(f_n, min_os, r5);
            let r3 = b.forall_e(f_n, min_es, r4);
            let r2 = b.forall_e(f_n, min_ez, r3);
            let r1 = b.forall_e(m2_n, m2_ty, r2);
            b.forall_e(m1_n, m1_ty, r1)
        };
        let erec_ty = wrap_rec_ty(&mut b, even_c, bv5);
        let orec_ty = wrap_rec_ty(&mut b, odd_c, bv4);

        let wrap_rule_0 = |b: &mut SpecBuilder, body: u32| -> u32 {
            let l5 = b.lam(f_n, min_os, body);
            let l4 = b.lam(f_n, min_es, l5);
            let l3 = b.lam(f_n, min_ez, l4);
            let l2 = b.lam(m2_n, m2_ty, l3);
            b.lam(m1_n, m1_ty, l2)
        };
        let wrap_rule_1 = |b: &mut SpecBuilder, field_ty: u32, body: u32| -> u32 {
            let l6 = b.lam(x_n, field_ty, body);
            wrap_rule_0(b, l6)
        };
        // rule_ez: min_ez (bv2 under m1=4, m2=3, min_ez=2, min_es=1, min_os=0)
        let rule_ez = wrap_rule_0(&mut b, bv2);
        // rule_es: fun m1 m2 f_ez f_es f_os o => f_es o (Odd.rec m1 m2 f_ez f_es f_os o)
        // depth: m1=5, m2=4, f_ez=3, f_es=2, f_os=1, o=0
        let rule_es = {
            let rec_call = if corrupt_rule {
                // Corrupt: apply `Even.rec` instead of `Odd.rec`!
                b.apps(erec_u, &[bv5, bv4, bv3, bv2, bv1, bv0])
            } else {
                b.apps(orec_u, &[bv5, bv4, bv3, bv2, bv1, bv0])
            };
            let body = b.apps(bv2, &[bv0, rec_call]);
            wrap_rule_1(&mut b, odd_c, body)
        };
        // rule_os: fun m1 m2 f_ez f_es f_os e => f_os e (Even.rec m1 m2 f_ez f_es f_os e)
        let rule_os = {
            let rec_call = b.apps(erec_u, &[bv5, bv4, bv3, bv2, bv1, bv0]);
            let body = b.apps(bv1, &[bv0, rec_call]);
            wrap_rule_1(&mut b, even_c, body)
        };

        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{even_n},\"levelParams\":[],\"name\":{ez_n},\"numFields\":0,\"numParams\":0,\"type\":{even_c}}},{{\"cidx\":1,\"induct\":{even_n},\"levelParams\":[],\"name\":{es_n},\"numFields\":1,\"numParams\":0,\"type\":{es_ty}}},{{\"cidx\":0,\"induct\":{odd_n},\"levelParams\":[],\"name\":{os_n},\"numFields\":1,\"numParams\":0,\"type\":{os_ty}}}],\"recs\":[{{\"all\":[{even_n},{odd_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{erec_n},\"numIndices\":0,\"numMinors\":3,\"numMotives\":2,\"numParams\":0,\"rules\":[{{\"ctor\":{ez_n},\"nfields\":0,\"rhs\":{rule_ez}}},{{\"ctor\":{es_n},\"nfields\":1,\"rhs\":{rule_es}}}],\"type\":{erec_ty}}},{{\"all\":[{even_n},{odd_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{orec_n},\"numIndices\":0,\"numMinors\":3,\"numMotives\":2,\"numParams\":0,\"rules\":[{{\"ctor\":{os_n},\"nfields\":1,\"rhs\":{rule_os}}}],\"type\":{orec_ty}}}],\"types\":[{{\"all\":[{even_n},{odd_n}],\"ctors\":[{ez_n},{es_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{even_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}},{{\"all\":[{even_n},{odd_n}],\"ctors\":[{os_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{odd_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();

        // Check mutual iota reduction:
        // Even.rec.{1} (fun _ => Nat) (fun _ => Nat) 0 (fun _ ih => Nat.succ ih) (fun _ ih => Nat.succ ih) (Even.succ (Odd.succ Even.zero)) == 2
        let erec_1 = b.cnst(erec_n, &[p.l1]);
        let mot_e = b.lam(x_n, even_c, p.nat_c);
        let mot_o = b.lam(x_n, odd_c, p.nat_c);
        let step_e = {
            let s = b.app(p.nat_succ_c, bv0);
            let l2 = b.lam(ih_n, p.nat_c, s);
            b.lam(x_n, odd_c, l2)
        };
        let step_o = {
            let s = b.app(p.nat_succ_c, bv0);
            let l2 = b.lam(ih_n, p.nat_c, s);
            b.lam(x_n, even_c, l2)
        };
        let one_odd = b.app(os_c, ez_c);
        let two_even = b.app(es_c, one_odd);
        let lhs = b.apps(
            erec_1,
            &[mot_e, mot_o, p.nat_zero_c, step_e, step_o, two_even],
        );
        let nat1 = b.app(p.nat_succ_c, p.nat_zero_c);
        let nat2 = b.app(p.nat_succ_c, nat1);
        let thm_n = b.name_str(0, "mutual_iota_two");
        let thm_ty = b.apps(eq_1, &[p.nat_c, lhs, nat2]);
        let thm_val = b.apps(eq_refl_1, &[p.nat_c, nat2]);
        b.add_thm(thm_n, &[], thm_ty, thm_val);
        b.finish()
    };

    assert_all_modes_exit("spec_mutual_even_odd_ok", &make_mutual(false), 0);
    assert_all_modes_exit("spec_mutual_even_odd_corrupt_reject", &make_mutual(true), 1);
}

#[test]
fn spec_reader_fast_app_run_dense_vs_sparse_and_mdata_equivalence() {
    // Spec: register-hoisted dense sequential `fast_app_run` (stride=1) and sparse fallback
    // `fast_app_run_fallback` (stride=7) + `mdata` annotations must produce identical verdicts
    // across a long run of consecutive `{"app":...}` records.
    let make_long_apps = |stride: u32, with_mdata: bool| -> Vec<u8> {
        let mut b = SpecBuilder::with_expr_stride(stride);
        let p = b.emit_eq_and_nat();
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        // Build a 64-deep `Nat.succ` chain (64 consecutive `{"app":...}` lines triggering `fast_app_run`)
        let mut cur = p.nat_zero_c;
        for _ in 0..64 {
            cur = b.app(p.nat_succ_c, cur);
        }
        let rhs = if with_mdata { b.mdata(cur) } else { cur };
        let thm_n = b.name_str(0, "long_app_run");
        let thm_ty = b.apps(eq_1, &[p.nat_c, cur, rhs]);
        let thm_val = b.apps(eq_refl_1, &[p.nat_c, cur]);
        b.add_thm(thm_n, &[], thm_ty, thm_val);
        b.finish()
    };

    assert_all_modes_exit("spec_fast_app_run_dense", &make_long_apps(1, false), 0);
    assert_all_modes_exit("spec_fast_app_run_dense_mdata", &make_long_apps(1, true), 0);
    assert_all_modes_exit("spec_fast_app_run_sparse", &make_long_apps(7, false), 0);
    assert_all_modes_exit(
        "spec_fast_app_run_sparse_mdata",
        &make_long_apps(7, true),
        0,
    );
}

#[test]
fn spec_universe_imax_max_normalization_and_undeclared_param_reject() {
    // Spec:
    // (1) `imax u 0 == 0`, `imax 0 u == u`, `max u (succ u) == succ u` must normalize equivalently.
    // (2) Referencing an undeclared universe param in a Sort MUST REJECT!
    let make_norm_ok = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u_lvl");
        let u = b.level_param(u_name);
        let su = b.level_succ(u);
        let imax_u_0 = b.level_imax(u, 0);
        let imax_0_u = b.level_imax(0, u);
        let max_u_su = b.level_max(u, su);

        let l2 = b.level_succ(p.l1);
        let sort_imax_u_0 = b.sort(imax_u_0); // == Prop (Sort 0) : Sort 1 : Sort 2
        let sort_imax_0_u = b.sort(imax_0_u); // == Sort u : Sort (succ u) : Sort (succ (succ u))
        let sort_u = b.sort(u);
        let sort_max = b.sort(max_u_su); // == Sort (succ u) : Sort (succ (succ u)) : Sort (succ (succ (succ u)))
        let sort_su = b.sort(su);
        let ssu = b.level_succ(su);
        let sssu = b.level_succ(ssu);
        let eq_2 = b.cnst(p.eq_n, &[l2]);
        let eq_refl_2 = b.cnst(p.eq_refl_n, &[l2]);
        let eq_ssu = b.cnst(p.eq_n, &[ssu]);
        let eq_refl_ssu = b.cnst(p.eq_refl_n, &[ssu]);
        let eq_sssu = b.cnst(p.eq_n, &[sssu]);
        let eq_refl_sssu = b.cnst(p.eq_refl_n, &[sssu]);

        // Eq.{2} Type0 (Sort (imax u 0)) Prop
        let t1 = b.name_str(0, "norm_imax_u_0");
        let ty1 = b.apps(eq_2, &[p.type0, sort_imax_u_0, p.prop]);
        let pf1 = b.apps(eq_refl_2, &[p.type0, p.prop]);
        b.add_thm(t1, &[u_name], ty1, pf1);

        // Eq.{succ (succ u)} (Sort (succ u)) (Sort (imax 0 u)) (Sort u)
        let t2 = b.name_str(0, "norm_imax_0_u");
        let ty2 = b.apps(eq_ssu, &[sort_su, sort_imax_0_u, sort_u]);
        let pf2 = b.apps(eq_refl_ssu, &[sort_su, sort_u]);
        b.add_thm(t2, &[u_name], ty2, pf2);

        // Eq.{succ (succ (succ u))} (Sort (succ (succ u))) (Sort (max u (succ u))) (Sort (succ u))
        let sort_ssu = b.sort(ssu);
        let t3 = b.name_str(0, "norm_max_u_su");
        let ty3 = b.apps(eq_sssu, &[sort_ssu, sort_max, sort_su]);
        let pf3 = b.apps(eq_refl_sssu, &[sort_ssu, sort_su]);
        b.add_thm(t3, &[u_name], ty3, pf3);
        b.finish()
    };
    assert_all_modes_exit("spec_universe_imax_max_norm_ok", &make_norm_ok(), 0);

    let make_undeclared_reject = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let _p = b.emit_eq_and_nat();
        let u_ghost = b.name_str(0, "u_undeclared");
        let u = b.level_param(u_ghost);
        let sort_u = b.sort(u);
        let bad_n = b.name_str(0, "bad_undeclared_level");
        b.add_axiom(bad_n, &[], sort_u);
        b.finish()
    };
    assert_all_modes_exit(
        "spec_undeclared_universe_param_reject",
        &make_undeclared_reject(),
        1,
    );
}

#[test]
fn spec_inductive_positivity_negative_and_non_strict_reject() {
    // Spec: inductive constructor fields must be strictly positive in the inductive being defined.
    //   - Negative occurrence `(BadNeg -> Nat) -> BadNeg` MUST reject (1).
    //   - Non-strictly-positive `((BadNS -> Nat) -> Nat) -> BadNS` MUST reject (1).
    //   - Strictly positive higher-order `(Nat -> PosTree) -> PosTree` MUST accept (0).
    let make_bad_positivity = |double_neg: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);

        let ind_n = b.name_str(0, if double_neg { "BadNonStrict" } else { "BadNeg" });
        let mk_n = b.name_str(ind_n, "mk");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let mk_c = b.cnst(mk_n, &[]);

        let ind_to_nat = b.forall_e(x_n, ind_c, p.nat_c);
        let field_ty = if double_neg {
            b.forall_e(x_n, ind_to_nat, p.nat_c)
        } else {
            ind_to_nat
        };
        let mk_ty = b.forall_e(x_n, field_ty, ind_c);
        let mot_ty = b.forall_e(x_n, ind_c, sort_u);
        let minor_ty = {
            let mk_x = b.app(mk_c, bv0);
            let ret = b.app(bv1, mk_x);
            b.forall_e(x_n, field_ty, ret)
        };
        let rec_ty = {
            let ret = b.app(bv2, bv0);
            let p2 = b.forall_e(x_n, ind_c, ret);
            let p1 = b.forall_e(h_n, minor_ty, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_rhs = {
            let body = b.app(bv1, bv0);
            let l2 = b.lam(x_n, field_ty, body);
            let l1 = b.lam(h_n, minor_ty, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":1,\"numParams\":0,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{mk_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit(
        "spec_inductive_negative_occurrence_reject",
        &make_bad_positivity(false),
        1,
    );
    assert_all_modes_exit(
        "spec_inductive_non_strict_positivity_reject",
        &make_bad_positivity(true),
        1,
    );

    // Strictly positive higher-order recursive inductive: `PosTree.leaf : PosTree`,
    // `PosTree.node : (Nat -> PosTree) -> PosTree` (reflexive / infinitely branching).
    let make_pos_tree = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let f_n = b.name_str(0, "f");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let bv4 = b.bvar(4);

        let ind_n = b.name_str(0, "PosTree");
        let leaf_n = b.name_str(ind_n, "leaf");
        let node_n = b.name_str(ind_n, "node");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let leaf_c = b.cnst(leaf_n, &[]);
        let node_c = b.cnst(node_n, &[]);
        let rec_u = b.cnst(rec_n, &[u]);

        let nat_to_tree = b.forall_e(x_n, p.nat_c, ind_c);
        let node_ty = b.forall_e(f_n, nat_to_tree, ind_c);
        let mot_ty = b.forall_e(x_n, ind_c, sort_u);
        let minor_leaf = b.app(bv0, leaf_c);
        let minor_node = {
            // (f : Nat -> PosTree) -> ((n : Nat) -> motive (f n)) -> motive (node f)
            let f_n_app = b.app(bv1, bv0);
            let m_fn = b.app(bv3, f_n_app);
            let ih_ty = b.forall_e(x_n, p.nat_c, m_fn);
            let node_f = b.app(node_c, bv1);
            let ret = b.app(bv3, node_f);
            let inner = b.forall_e(h_n, ih_ty, ret);
            b.forall_e(f_n, nat_to_tree, inner)
        };
        let rec_ty = {
            let ret = b.app(bv3, bv0);
            let p3 = b.forall_e(x_n, ind_c, ret);
            let p2 = b.forall_e(h_n, minor_node, p3);
            let p1 = b.forall_e(h_n, minor_leaf, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_leaf = {
            let l2 = b.lam(h_n, minor_node, bv1);
            let l1 = b.lam(h_n, minor_leaf, l2);
            b.lam(m_n, mot_ty, l1)
        };
        let rule_node = {
            // fun motive h_leaf h_node f => h_node f (fun n => PosTree.rec motive h_leaf h_node (f n))
            let f_n_app = b.app(bv1, bv0);
            let rec_fn = b.apps(rec_u, &[bv4, bv3, bv2, f_n_app]);
            let ih_lam = b.lam(x_n, p.nat_c, rec_fn);
            let body = b.apps(bv1, &[bv0, ih_lam]);
            let l3 = b.lam(f_n, nat_to_tree, body);
            let l2 = b.lam(h_n, minor_node, l3);
            let l1 = b.lam(h_n, minor_leaf, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{leaf_n},\"numFields\":0,\"numParams\":0,\"type\":{ind_c}}},{{\"cidx\":1,\"induct\":{ind_n},\"levelParams\":[],\"name\":{node_n},\"numFields\":1,\"numParams\":0,\"type\":{node_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{leaf_n},\"nfields\":0,\"rhs\":{rule_leaf}}},{{\"ctor\":{node_n},\"nfields\":1,\"rhs\":{rule_node}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{leaf_n},{node_n}],\"isRec\":true,\"isReflexive\":true,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit(
        "spec_inductive_strictly_positive_reflexive_ok",
        &make_pos_tree(),
        0,
    );
}

#[test]
fn spec_inductive_large_elim_allowed_vs_or_exists_rejected() {
    // Spec:
    //   - 0-ctor Prop inductive (`MyFalse : Prop`) allows large elimination into `Sort u` (accept 0).
    //   - 2-ctor Prop inductive (`MyOr : Prop -> Prop -> Prop`) MUST reject large elim into `Sort u` (reject 1).
    //   - 1-ctor Prop inductive with non-Prop field not appearing in indices (`MyExists`) MUST reject large elim (reject 1).
    let make_my_false = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);

        let ind_n = b.name_str(0, "MyFalse");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let mot_ty = b.forall_e(x_n, ind_c, sort_u);
        let rec_ty = {
            let ret = b.app(bv1, bv0);
            let p1 = b.forall_e(x_n, ind_c, ret);
            b.forall_e(m_n, mot_ty, p1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":0,\"numMotives\":1,\"numParams\":0,\"rules\":[],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{prop}}}]}}}}",
            prop = p.prop
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit("spec_prop_empty_large_elim_ok", &make_my_false(), 0);

    let make_bad_or_large_elim = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let a_n = b.name_str(0, "a");
        let b_n = b.name_str(0, "b");
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let bv4 = b.bvar(4);

        let ind_n = b.name_str(0, "MyOr");
        let inl_n = b.name_str(ind_n, "inl");
        let inr_n = b.name_str(ind_n, "inr");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let inl_c = b.cnst(inl_n, &[]);
        let inr_c = b.cnst(inr_n, &[]);

        let ind_ty = {
            let p1 = b.forall_e(b_n, p.prop, p.prop);
            b.forall_e(a_n, p.prop, p1)
        };
        let inl_ty = {
            let ret = b.apps(ind_c, &[bv2, bv1]);
            let p2 = b.forall_e(h_n, bv1, ret);
            let p1 = b.forall_e(b_n, p.prop, p2);
            b.forall_e(a_n, p.prop, p1)
        };
        let inr_ty = {
            let ret = b.apps(ind_c, &[bv2, bv1]);
            let p2 = b.forall_e(h_n, bv0, ret);
            let p1 = b.forall_e(b_n, p.prop, p2);
            b.forall_e(a_n, p.prop, p1)
        };
        let mot_ty = {
            let or_ab = b.apps(ind_c, &[bv1, bv0]);
            b.forall_e(x_n, or_ab, sort_u)
        };
        let min_l = {
            let app_l = b.apps(inl_c, &[bv3, bv2, bv0]);
            let ret = b.app(bv1, app_l);
            b.forall_e(h_n, bv2, ret)
        };
        let min_r = {
            let app_r = b.apps(inr_c, &[bv4, bv3, bv0]);
            let ret = b.app(bv2, app_r);
            b.forall_e(h_n, bv2, ret)
        };
        let rec_ty = {
            let or_ab = b.apps(ind_c, &[bv4, bv3]);
            let ret = b.app(bv3, bv0);
            let p5 = b.forall_e(x_n, or_ab, ret);
            let p4 = b.forall_e(h_n, min_r, p5);
            let p3 = b.forall_e(h_n, min_l, p4);
            let p2 = b.forall_e(m_n, mot_ty, p3);
            let p1 = b.forall_e(b_n, p.prop, p2);
            b.forall_e(a_n, p.prop, p1)
        };
        let rule_l = {
            let body = b.app(bv2, bv0);
            let l5 = b.lam(h_n, bv4, body);
            let l4 = b.lam(h_n, min_r, l5);
            let l3 = b.lam(h_n, min_l, l4);
            let l2 = b.lam(m_n, mot_ty, l3);
            let l1 = b.lam(b_n, p.prop, l2);
            b.lam(a_n, p.prop, l1)
        };
        let rule_r = {
            let body = b.app(bv1, bv0);
            let l5 = b.lam(h_n, bv3, body);
            let l4 = b.lam(h_n, min_r, l5);
            let l3 = b.lam(h_n, min_l, l4);
            let l2 = b.lam(m_n, mot_ty, l3);
            let l1 = b.lam(b_n, p.prop, l2);
            b.lam(a_n, p.prop, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{inl_n},\"numFields\":1,\"numParams\":2,\"type\":{inl_ty}}},{{\"cidx\":1,\"induct\":{ind_n},\"levelParams\":[],\"name\":{inr_n},\"numFields\":1,\"numParams\":2,\"type\":{inr_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":2,\"rules\":[{{\"ctor\":{inl_n},\"nfields\":1,\"rhs\":{rule_l}}},{{\"ctor\":{inr_n},\"nfields\":1,\"rhs\":{rule_r}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{inl_n},{inr_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":2,\"type\":{ind_ty}}}]}}}}"
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit(
        "spec_prop_or_large_elim_reject",
        &make_bad_or_large_elim(),
        1,
    );

    let make_bad_exists_large_elim = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);

        // `BadEx : Prop` with `mk : Nat -> BadEx` (non-Prop field not in indices -> MUST NOT allow large elim!).
        let ind_n = b.name_str(0, "BadEx");
        let mk_n = b.name_str(ind_n, "mk");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let mk_c = b.cnst(mk_n, &[]);
        let mk_ty = b.forall_e(x_n, p.nat_c, ind_c);
        let mot_ty = b.forall_e(x_n, ind_c, sort_u);
        let minor_ty = {
            let mk_x = b.app(mk_c, bv0);
            let ret = b.app(bv1, mk_x);
            b.forall_e(x_n, p.nat_c, ret)
        };
        let rec_ty = {
            let ret = b.app(bv2, bv0);
            let p2 = b.forall_e(x_n, ind_c, ret);
            let p1 = b.forall_e(h_n, minor_ty, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_rhs = {
            let body = b.app(bv1, bv0);
            let l2 = b.lam(x_n, p.nat_c, body);
            let l1 = b.lam(h_n, minor_ty, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":1,\"numParams\":0,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{prop}}}]}}}}",
            prop = p.prop
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit(
        "spec_prop_exists_large_elim_reject",
        &make_bad_exists_large_elim(),
        1,
    );
}

#[test]
fn spec_theorem_must_be_prop_and_no_unfold_for_thm_or_opaque() {
    // 1. Non-Prop Theorem MUST reject (1).
    let make_non_prop_thm = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let bad_n = b.name_str(0, "not_a_prop_thm");
        b.add_thm(bad_n, &[], p.nat_c, p.nat_zero_c);
        b.finish()
    };
    assert_all_modes_exit("spec_non_prop_theorem_reject", &make_non_prop_thm(), 1);

    // 2. Opaque body MUST NOT unfold in defeq (reject 1), whereas `@[irreducible]` (`hints: "opaque"`)
    //    `Def` MUST still unfold in the kernel (accept 0).
    let make_opacity_case = |use_opaque_decl: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let c_n = b.name_str(0, "c_val");
        if use_opaque_decl {
            b.add_opaque(c_n, &[], p.nat_c, p.nat_zero_c);
        } else {
            b.add_def(c_n, &[], p.nat_c, p.nat_zero_c, "\"opaque\"");
        }
        let c_c = b.cnst(c_n, &[]);
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let check_n = b.name_str(0, "check_unfold");
        let check_ty = b.apps(eq_1, &[p.nat_c, c_c, p.nat_zero_c]);
        let check_pf = b.apps(eq_refl_1, &[p.nat_c, p.nat_zero_c]);
        b.add_thm(check_n, &[], check_ty, check_pf);
        b.finish()
    };
    assert_all_modes_exit("spec_opaque_no_unfold_reject", &make_opacity_case(true), 1);
    assert_all_modes_exit(
        "spec_irreducible_def_unfolds_ok",
        &make_opacity_case(false),
        0,
    );
}

#[test]
fn spec_decl_integrity_duplicate_loose_bvar_and_forward_ref_reject() {
    // 1. Duplicate declaration name MUST reject (1).
    let make_dup = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let d_n = b.name_str(0, "dup_ax");
        b.add_axiom(d_n, &[], p.nat_c);
        b.add_axiom(d_n, &[], p.nat_c);
        b.finish()
    };
    assert_all_modes_exit("spec_duplicate_decl_name_reject", &make_dup(), 1);

    // 2. Loose BVar(0) in top-level declaration MUST reject (1).
    let make_loose_bvar = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let bv0 = b.bvar(0);
        let d_n = b.name_str(0, "loose_bvar_def");
        b.add_def(d_n, &[], p.nat_c, bv0, "\"abbrev\"");
        b.finish()
    };
    assert_all_modes_exit("spec_loose_bvar_reject", &make_loose_bvar(), 1);

    // 3. Forward reference to a not-yet-declared constant MUST reject (1).
    let make_fwd_ref = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let later_n = b.name_str(0, "declared_later");
        let later_c = b.cnst(later_n, &[]);
        let early_n = b.name_str(0, "uses_later");
        b.add_def(early_n, &[], p.nat_c, later_c, "\"abbrev\"");
        b.add_axiom(later_n, &[], p.nat_c);
        b.finish()
    };
    assert_all_modes_exit("spec_forward_ref_reject", &make_fwd_ref(), 1);
}

#[test]
fn spec_quotient_without_eq_reject() {
    // Spec: `Quot` requires `Eq` to already be declared in the environment with its exact signature.
    let make_quot_no_eq = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let prop = b.sort(0);
        let a_n = b.name_str(0, "a");
        let r_n = b.name_str(0, "r");
        let x_n = b.name_str(0, "x");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let quot_n = b.name_str(0, "Quot");
        let quot_ty = {
            let rel_ty = {
                let p1 = b.forall_e(x_n, bv1, prop);
                b.forall_e(x_n, bv0, p1)
            };
            let p1 = b.forall_e(r_n, rel_ty, sort_u);
            b.forall_e(a_n, sort_u, p1)
        };
        writeln!(
            b.buf,
            "{{\"quot\":{{\"kind\":\"type\",\"levelParams\":[{u_name}],\"name\":{quot_n},\"type\":{quot_ty}}}}}"
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit("spec_quot_without_eq_reject", &make_quot_no_eq(), 1);
}

#[test]
fn spec_struct_eta_rejected_on_recursive_and_multi_ctor() {
    // 1. Recursive single-ctor inductive (`RecBox.mk : RecBox -> RecBox`) MUST NOT allow structure eta
    //    or projection (reject 1).
    let make_rec_box_proj_reject = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);

        let ind_n = b.name_str(0, "RecBox");
        let mk_n = b.name_str(ind_n, "mk");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let mk_c = b.cnst(mk_n, &[]);
        let rec_u = b.cnst(rec_n, &[u]);

        let mk_ty = b.forall_e(x_n, ind_c, ind_c);
        let mot_ty = b.forall_e(x_n, ind_c, sort_u);
        let minor_ty = {
            let mx = b.app(bv1, bv0);
            let mk_x = b.app(mk_c, bv1);
            let m_mk = b.app(bv2, mk_x);
            let inner = b.forall_e(h_n, mx, m_mk);
            b.forall_e(x_n, ind_c, inner)
        };
        let rec_ty = {
            let ret = b.app(bv2, bv0);
            let p2 = b.forall_e(x_n, ind_c, ret);
            let p1 = b.forall_e(h_n, minor_ty, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_rhs = {
            let ih = b.apps(rec_u, &[bv2, bv1, bv0]);
            let body = b.apps(bv1, &[bv0, ih]);
            let l2 = b.lam(x_n, ind_c, body);
            let l1 = b.lam(h_n, minor_ty, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":1,\"numParams\":0,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{mk_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();

        let rb_ax = b.name_str(0, "rb");
        b.add_axiom(rb_ax, &[], ind_c);
        let rb_c = b.cnst(rb_ax, &[]);
        // Projection `RecBox.0 rb` is allowed on a 1-ctor inductive in Lean 4,
        // but structure ETA (`RecBox.mk (RecBox.0 rb) == rb`) is FORBIDDEN because `RecBox` is recursive!
        let proj_rb = b.proj(ind_n, 0, rb_c);
        let mk_proj = b.app(mk_c, proj_rb);
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let bad_ty = b.apps(eq_1, &[ind_c, mk_proj, rb_c]);
        let bad_pf = b.apps(eq_refl_1, &[ind_c, rb_c]);
        let bad_n = b.name_str(0, "bad_rec_struct_eta");
        b.add_thm(bad_n, &[], bad_ty, bad_pf);
        let _ = bv3;
        b.finish()
    };
    assert_all_modes_exit(
        "spec_recursive_inductive_struct_eta_reject",
        &make_rec_box_proj_reject(),
        1,
    );

    // 2. Multi-constructor inductive (`Nat`) MUST reject `Proj(Nat, 0, n)` (reject 1).
    let make_multi_ctor_proj_reject = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let bad_proj = b.proj(p.nat_n, 0, p.nat_zero_c);
        let bad_n = b.name_str(0, "bad_nat_proj");
        b.add_def(bad_n, &[], p.nat_c, bad_proj, "\"abbrev\"");
        b.finish()
    };
    assert_all_modes_exit(
        "spec_multi_ctor_proj_reject",
        &make_multi_ctor_proj_reject(),
        1,
    );
}

#[test]
fn spec_bignat_large_arith_sub_sat_and_mismatch_reject() {
    // Spec: > u64::MAX Nat arithmetic (`2^70 + 2^70 == 2^71`, `2^70 * 3 == 3*2^70`,
    //       `3 - 10 == 0` saturation) must work over certified `Init.Prelude` Nat ops,
    //       and `2^70 + 1 == 2^70` MUST reject (1).
    let make_bignat = |wrong_eq: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let y_n = b.name_str(0, "y");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);

        let nat_rec_1 = b.cnst(p.nat_rec_n, &[p.l1]);
        let nat_motive = b.lam(x_n, p.nat_c, p.nat_c);
        let nat2_ty = {
            let p1 = b.forall_e(y_n, p.nat_c, p.nat_c);
            b.forall_e(x_n, p.nat_c, p1)
        };

        // Certified `Nat.add`
        let add_n = b.name_str(p.nat_n, "add");
        let add_val = {
            let step = {
                let s = b.app(p.nat_succ_c, bv0);
                let l2 = b.lam(h_n, p.nat_c, s);
                b.lam(y_n, p.nat_c, l2)
            };
            let body = b.apps(nat_rec_1, &[nat_motive, bv1, step, bv0]);
            let l2 = b.lam(y_n, p.nat_c, body);
            b.lam(x_n, p.nat_c, l2)
        };
        b.add_def(add_n, &[], nat2_ty, add_val, "\"abbrev\"");
        let add_c = b.cnst(add_n, &[]);

        // Certified `Nat.pred` & `Nat.sub`
        let pred_n = b.name_str(p.nat_n, "pred");
        let pred_ty = b.forall_e(x_n, p.nat_c, p.nat_c);
        let pred_val = {
            let step = {
                let l2 = b.lam(h_n, p.nat_c, bv1);
                b.lam(y_n, p.nat_c, l2)
            };
            let body = b.apps(nat_rec_1, &[nat_motive, p.nat_zero_c, step, bv0]);
            b.lam(x_n, p.nat_c, body)
        };
        b.add_def(pred_n, &[], pred_ty, pred_val, "\"abbrev\"");
        let pred_c = b.cnst(pred_n, &[]);

        let sub_n = b.name_str(p.nat_n, "sub");
        let sub_val = {
            let step = {
                let pr = b.app(pred_c, bv0);
                let l2 = b.lam(h_n, p.nat_c, pr);
                b.lam(y_n, p.nat_c, l2)
            };
            let body = b.apps(nat_rec_1, &[nat_motive, bv1, step, bv0]);
            let l2 = b.lam(y_n, p.nat_c, body);
            b.lam(x_n, p.nat_c, l2)
        };
        b.add_def(sub_n, &[], nat2_ty, sub_val, "\"abbrev\"");
        let sub_c = b.cnst(sub_n, &[]);

        // Certified `Nat.mul`
        let mul_n = b.name_str(p.nat_n, "mul");
        let mul_val = {
            // mul a 0 = 0; mul a (succ b) = add (mul a b) a
            let step = {
                // under `a` (bv3), `b` (bv1), `ih` (bv0)
                let sum = b.apps(add_c, &[bv0, bv3]);
                let l2 = b.lam(h_n, p.nat_c, sum);
                b.lam(y_n, p.nat_c, l2)
            };
            let body = b.apps(nat_rec_1, &[nat_motive, p.nat_zero_c, step, bv0]);
            let l2 = b.lam(y_n, p.nat_c, body);
            b.lam(x_n, p.nat_c, l2)
        };
        b.add_def(mul_n, &[], nat2_ty, mul_val, "\"abbrev\"");
        let mul_c = b.cnst(mul_n, &[]);

        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);

        let n_2_70 = b.nat_lit("1180591620717411303424");
        let n_2_71 = b.nat_lit("2361183241434822606848");
        let n_3_2_70 = b.nat_lit("3541774862152233910272");
        let n_1 = b.nat_lit("1");
        let n_3 = b.nat_lit("3");
        let n_10 = b.nat_lit("10");
        let n_0 = b.nat_lit("0");

        if !wrong_eq {
            // 2^70 + 2^70 == 2^71
            let t1 = b.name_str(0, "bignat_add_ok");
            let lhs1 = b.apps(add_c, &[n_2_70, n_2_70]);
            let ty1 = b.apps(eq_1, &[p.nat_c, lhs1, n_2_71]);
            let pf1 = b.apps(eq_refl_1, &[p.nat_c, n_2_71]);
            b.add_thm(t1, &[], ty1, pf1);

            // 2^70 * 3 == 3 * 2^70
            let t2 = b.name_str(0, "bignat_mul_ok");
            let lhs2 = b.apps(mul_c, &[n_2_70, n_3]);
            let ty2 = b.apps(eq_1, &[p.nat_c, lhs2, n_3_2_70]);
            let pf2 = b.apps(eq_refl_1, &[p.nat_c, n_3_2_70]);
            b.add_thm(t2, &[], ty2, pf2);

            // 3 - 10 == 0 (saturating subtraction)
            let t3 = b.name_str(0, "bignat_sub_sat_ok");
            let lhs3 = b.apps(sub_c, &[n_3, n_10]);
            let ty3 = b.apps(eq_1, &[p.nat_c, lhs3, n_0]);
            let pf3 = b.apps(eq_refl_1, &[p.nat_c, n_0]);
            b.add_thm(t3, &[], ty3, pf3);

            // 2^71 - 2^70 == 2^70
            let t4 = b.name_str(0, "bignat_sub_large_ok");
            let lhs4 = b.apps(sub_c, &[n_2_71, n_2_70]);
            let ty4 = b.apps(eq_1, &[p.nat_c, lhs4, n_2_70]);
            let pf4 = b.apps(eq_refl_1, &[p.nat_c, n_2_70]);
            b.add_thm(t4, &[], ty4, pf4);
        } else {
            // 2^70 + 1 == 2^70 MUST reject!
            let tbad = b.name_str(0, "bignat_add_bad");
            let lhs = b.apps(add_c, &[n_2_70, n_1]);
            let ty = b.apps(eq_1, &[p.nat_c, lhs, n_2_70]);
            let pf = b.apps(eq_refl_1, &[p.nat_c, n_2_70]);
            b.add_thm(tbad, &[], ty, pf);
        }
        let _ = bv2;
        b.finish()
    };
    assert_all_modes_exit("spec_bignat_large_arith_ok", &make_bignat(false), 0);
    assert_all_modes_exit("spec_bignat_large_arith_bad_reject", &make_bignat(true), 1);
}

#[test]
fn spec_inductive_non_k_prop_with_field_forbids_k_flag() {
    // Spec: A 1-ctor `Prop` inductive with `numFields > 0` (`WrapProp.mk : Nat -> WrapProp`)
    // MUST NOT have `k = true` on its recursor (reject 1 when `k = true`, accept 0 when `k = false`).
    let make_wrap_prop = |claim_k: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);

        let ind_n = b.name_str(0, "WrapProp");
        let mk_n = b.name_str(ind_n, "mk");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let mk_c = b.cnst(mk_n, &[]);

        let mk_ty = b.forall_e(x_n, p.nat_c, ind_c);
        let mot_ty = b.forall_e(x_n, ind_c, p.prop);
        let minor_ty = {
            let mk_x = b.app(mk_c, bv0);
            let ret = b.app(bv1, mk_x);
            b.forall_e(x_n, p.nat_c, ret)
        };
        let rec_ty = {
            let ret = b.app(bv2, bv0);
            let p2 = b.forall_e(x_n, ind_c, ret);
            let p1 = b.forall_e(h_n, minor_ty, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_rhs = {
            let body = b.app(bv1, bv0);
            let l2 = b.lam(x_n, p.nat_c, body);
            let l1 = b.lam(h_n, minor_ty, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":1,\"numParams\":0,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":{claim_k},\"levelParams\":[],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{prop}}}]}}}}",
            prop = p.prop
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit("spec_non_k_prop_with_field_ok", &make_wrap_prop(false), 0);
    assert_all_modes_exit("spec_non_k_prop_forged_k_reject", &make_wrap_prop(true), 1);
}

#[test]
fn spec_tight_retention_eviction_equivalence() {
    // Spec: Value-store cache eviction (tiny `retention_limit`) MUST NEVER alter verdicts.
    use hyperlean::core::Kernel;

    let mut b = SpecBuilder::new();
    let p = b.emit_eq_and_nat();
    let x_n = b.name_str(0, "x");
    let y_n = b.name_str(0, "y");
    let h_n = b.name_str(0, "h");
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let nat_rec_1 = b.cnst(p.nat_rec_n, &[p.l1]);
    let nat_motive = b.lam(x_n, p.nat_c, p.nat_c);
    let add_n = b.name_str(p.nat_n, "add");
    let add_ty = {
        let p1 = b.forall_e(y_n, p.nat_c, p.nat_c);
        b.forall_e(x_n, p.nat_c, p1)
    };
    let add_val = {
        let step = {
            let s = b.app(p.nat_succ_c, bv0);
            let l2 = b.lam(h_n, p.nat_c, s);
            b.lam(y_n, p.nat_c, l2)
        };
        let body = b.apps(nat_rec_1, &[nat_motive, bv1, step, bv0]);
        let l2 = b.lam(y_n, p.nat_c, body);
        b.lam(x_n, p.nat_c, l2)
    };
    b.add_def(add_n, &[], add_ty, add_val, "\"abbrev\"");
    let add_c = b.cnst(add_n, &[]);
    let eq_1 = b.cnst(p.eq_n, &[p.l1]);
    let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);

    // Emit 25 sequential theorems so retention_limit=32 triggers eviction repeatedly between decls.
    for i in 0..25u32 {
        let a_lit = b.nat_lit(&format!("{}", 1000 + i));
        let b_lit = b.nat_lit(&format!("{}", 2000 + i));
        let sum_lit = b.nat_lit(&format!("{}", 3000 + 2 * i));
        let lhs = b.apps(add_c, &[a_lit, b_lit]);
        let ty = b.apps(eq_1, &[p.nat_c, lhs, sum_lit]);
        let pf = b.apps(eq_refl_1, &[p.nat_c, sum_lit]);
        let tn = b.name_str(0, &format!("evict_thm_{i}"));
        b.add_thm(tn, &[], ty, pf);
    }
    let bytes = b.finish();

    for ret in [32usize, 128, 8_000_000] {
        let mut k = Kernel::new(1);
        k.retention_limit = ret;
        let v = k.check_bytes(&bytes);
        assert!(
            v.is_ok(),
            "retention_limit={ret} unexpectedly failed: {v:?}"
        );
    }
}

#[test]
fn spec_indexed_one_ctor_proj_and_def_aliased_reflexive() {
    // Regression tests from running official `leanprover/lean4@v4.36.0/tests/elab/`:
    // 1. `inductive_rec_proj.lean`: numeric `Proj` is allowed on indexed 1-ctor inductives
    //    (passing the first `nparams` args to ctor type and validating `nargs == nparams + nindices`),
    //    even though structure eta remains forbidden on indexed inductives.
    let make_indexed_proj = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let v_n = b.name_str(0, "v");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);

        // `IdxBox : Nat -> Type 0` with `IdxBox.mk : (x : Nat) -> IdxBox x` (nparams=0, nindices=1, nfields=1)
        let ind_n = b.name_str(0, "IdxBox");
        let mk_n = b.name_str(ind_n, "mk");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let mk_c = b.cnst(mk_n, &[]);
        let ind_ty = b.forall_e(x_n, p.nat_c, p.type0);
        let mk_ty = {
            let ret = b.app(ind_c, bv0);
            b.forall_e(x_n, p.nat_c, ret)
        };
        let mot_ty = {
            let idx_x = b.app(ind_c, bv0);
            let p1 = b.forall_e(v_n, idx_x, sort_u);
            b.forall_e(x_n, p.nat_c, p1)
        };
        let minor_ty = {
            let mk_x = b.app(mk_c, bv0);
            let ret = b.apps(bv1, &[bv0, mk_x]);
            b.forall_e(x_n, p.nat_c, ret)
        };
        let rec_ty = {
            let idx_n = b.app(ind_c, bv0);
            let ret = b.apps(bv3, &[bv1, bv0]);
            let p3 = b.forall_e(v_n, idx_n, ret);
            let p2 = b.forall_e(x_n, p.nat_c, p3);
            let p1 = b.forall_e(h_n, minor_ty, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_rhs = {
            let body = b.app(bv1, bv0);
            let l2 = b.lam(x_n, p.nat_c, body);
            let l1 = b.lam(h_n, minor_ty, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":1,\"numParams\":0,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":1,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":1,\"numNested\":0,\"numParams\":0,\"type\":{ind_ty}}}]}}}}"
        )
        .unwrap();

        // `def proj_idx (n : Nat) (v : IdxBox n) : Nat := IdxBox.0 v`
        let proj_fn_n = b.name_str(0, "proj_idx");
        let idx_n_ty = b.app(ind_c, bv0);
        let proj_fn_ty = {
            let p1 = b.forall_e(v_n, idx_n_ty, p.nat_c);
            b.forall_e(x_n, p.nat_c, p1)
        };
        let proj_fn_val = {
            let pr = b.proj(ind_n, 0, bv0);
            let l1 = b.lam(v_n, idx_n_ty, pr);
            b.lam(x_n, p.nat_c, l1)
        };
        b.add_def(proj_fn_n, &[], proj_fn_ty, proj_fn_val, "\"abbrev\"");

        // `theorem proj_idx_red : Eq (IdxBox.0 (IdxBox.mk Nat.zero)) Nat.zero := rfl`
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let mk_0 = b.app(mk_c, p.nat_zero_c);
        let pr_0 = b.proj(ind_n, 0, mk_0);
        let t_n = b.name_str(0, "proj_idx_red");
        let t_ty = b.apps(eq_1, &[p.nat_c, pr_0, p.nat_zero_c]);
        let t_pf = b.apps(eq_refl_1, &[p.nat_c, p.nat_zero_c]);
        b.add_thm(t_n, &[], t_ty, t_pf);
        let _ = bv2;
        b.finish()
    };
    assert_all_modes_exit("spec_indexed_one_ctor_proj_ok", &make_indexed_proj(), 0);

    // 2. `nestedInductiveUniverse.lean`: Lean 4's `inductive.cpp` computes `isReflexive` syntactically
    //    without unfolding Def aliases / nested container beta-redexes, so a reflexive inductive whose
    //    function field is hidden behind a `Def` exports `isReflexive: false` and MUST be accepted (0),
    //    whereas a forged `isReflexive: true` on a non-reflexive inductive MUST still reject (1).
    let make_def_aliased_reflexive = |forged_true_on_nonrec: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let t_n = b.name_str(0, "T");
        let x_n = b.name_str(0, "x");
        let f_n = b.name_str(0, "f");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let bv4 = b.bvar(4);

        if forged_true_on_nonrec {
            let ind_n = b.name_str(0, "BadRefFlag");
            let mk_n = b.name_str(ind_n, "mk");
            let rec_n = b.name_str(ind_n, "rec");
            let ind_c = b.cnst(ind_n, &[]);
            let mk_c = b.cnst(mk_n, &[]);
            let mot_ty = b.forall_e(x_n, ind_c, sort_u);
            let min_ty = b.app(bv0, mk_c);
            let rec_ty = {
                let ret = b.app(bv2, bv0);
                let p2 = b.forall_e(x_n, ind_c, ret);
                let p1 = b.forall_e(h_n, min_ty, p2);
                b.forall_e(m_n, mot_ty, p1)
            };
            let rule_rhs = {
                let l1 = b.lam(h_n, min_ty, bv0);
                b.lam(m_n, mot_ty, l1)
            };
            writeln!(
                b.buf,
                "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":0,\"numParams\":0,\"type\":{ind_c}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":0,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{mk_n}],\"isRec\":false,\"isReflexive\":true,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
                type0 = p.type0
            )
            .unwrap();
            return b.finish();
        }

        // `def FunNat (T : Type 0) : Type 0 := Nat -> T`
        let fn_n = b.name_str(0, "FunNat");
        let fn_ty = b.forall_e(t_n, p.type0, p.type0);
        let fn_body = b.forall_e(x_n, p.nat_c, bv1);
        let fn_val = b.lam(t_n, p.type0, fn_body);
        b.add_def(fn_n, &[], fn_ty, fn_val, "\"abbrev\"");
        let fn_c = b.cnst(fn_n, &[]);

        let ind_n = b.name_str(0, "AliasedTree");
        let leaf_n = b.name_str(ind_n, "leaf");
        let node_n = b.name_str(ind_n, "node");
        let rec_n = b.name_str(ind_n, "rec");
        let ind_c = b.cnst(ind_n, &[]);
        let leaf_c = b.cnst(leaf_n, &[]);
        let node_c = b.cnst(node_n, &[]);
        let rec_u = b.cnst(rec_n, &[u]);

        let fn_ind = b.app(fn_c, ind_c);
        let node_ty = b.forall_e(f_n, fn_ind, ind_c);
        let mot_ty = b.forall_e(x_n, ind_c, sort_u);
        let minor_leaf = b.app(bv0, leaf_c);
        let minor_node = {
            let f_n_app = b.app(bv1, bv0);
            let m_fn = b.app(bv3, f_n_app);
            let ih_ty = b.forall_e(x_n, p.nat_c, m_fn);
            let node_f = b.app(node_c, bv1);
            let ret = b.app(bv3, node_f);
            let inner = b.forall_e(h_n, ih_ty, ret);
            b.forall_e(f_n, fn_ind, inner)
        };
        let rec_ty = {
            let ret = b.app(bv3, bv0);
            let p3 = b.forall_e(x_n, ind_c, ret);
            let p2 = b.forall_e(h_n, minor_node, p3);
            let p1 = b.forall_e(h_n, minor_leaf, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_leaf = {
            let l2 = b.lam(h_n, minor_node, bv1);
            let l1 = b.lam(h_n, minor_leaf, l2);
            b.lam(m_n, mot_ty, l1)
        };
        let rule_node = {
            let f_n_app = b.app(bv1, bv0);
            let rec_fn = b.apps(rec_u, &[bv4, bv3, bv2, f_n_app]);
            let ih_lam = b.lam(x_n, p.nat_c, rec_fn);
            let body = b.apps(bv1, &[bv0, ih_lam]);
            let l3 = b.lam(f_n, fn_ind, body);
            let l2 = b.lam(h_n, minor_node, l3);
            let l1 = b.lam(h_n, minor_leaf, l2);
            b.lam(m_n, mot_ty, l1)
        };
        // Note: `isReflexive: false` matches Lean 4's syntactic `is_reflexive()` on `FunNat AliasedTree`!
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{ind_n},\"levelParams\":[],\"name\":{leaf_n},\"numFields\":0,\"numParams\":0,\"type\":{ind_c}}},{{\"cidx\":1,\"induct\":{ind_n},\"levelParams\":[],\"name\":{node_n},\"numFields\":1,\"numParams\":0,\"type\":{node_ty}}}],\"recs\":[{{\"all\":[{ind_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{leaf_n},\"nfields\":0,\"rhs\":{rule_leaf}}},{{\"ctor\":{node_n},\"nfields\":1,\"rhs\":{rule_node}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{ind_n}],\"ctors\":[{leaf_n},{node_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ind_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();
        b.finish()
    };
    assert_all_modes_exit(
        "spec_def_aliased_reflexive_syntactic_false_ok",
        &make_def_aliased_reflexive(false),
        0,
    );
    assert_all_modes_exit(
        "spec_forged_is_reflexive_true_reject",
        &make_def_aliased_reflexive(true),
        1,
    );
}

#[test]
fn spec_poly_struct_derive_parametricity_and_egraph_transitivity() {
    // Spec 26:
    // (1) Universe-polymorphic structure `PolyBox.{u} (α : Sort u)` projection helper `unbox.{u}`
    //     invoked >32 times (triggering `derive.rs` polymorphic Struct split with wildcard levels
    //     and `SENTINEL_PARAM` parametricity check) MUST soundly reduce across distinct universe
    //     instantiations (`u = 1` for `Nat`, `u = 2` for `Type 0`) and MUST reject mismatches.
    // (2) Transitive `def_eq` chains (`a == b`, `b == c` => `a == c`) via `Store::uf_parent`
    //     MUST preserve exact soundness and reject unequal endpoints.
    let make_case = |corrupt: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let v_name = b.name_str(0, "v");
        let u = b.level_param(u_name);
        let su = b.level_succ(u);
        let v = b.level_param(v_name);
        let type_u = b.sort(su);
        let sort_v = b.sort(v);
        let l2 = b.level_succ(p.l1);
        let a_n = b.name_str(0, "a");
        let x_n = b.name_str(0, "x");
        let b_n = b.name_str(0, "b");
        let m_n = b.name_str(0, "m");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);

        let box_n = b.name_str(0, "PolyBox");
        let mk_n = b.name_str(box_n, "mk");
        let rec_n = b.name_str(box_n, "rec");
        let box_u = b.cnst(box_n, &[u]);
        let mk_u = b.cnst(mk_n, &[u]);

        let ind_ty = b.forall_e(a_n, type_u, type_u);
        let mk_ty = {
            let ret = b.app(box_u, bv1);
            let inner = b.forall_e(x_n, bv0, ret);
            b.forall_e(a_n, type_u, inner)
        };
        let rec_ty = {
            let box_a = b.app(box_u, bv0);
            let mot_ty = b.forall_e(b_n, box_a, sort_v);
            let mk_ax = b.apps(mk_u, &[bv2, bv0]);
            let minor_ret = b.app(bv1, mk_ax);
            let minor_ty = b.forall_e(x_n, bv1, minor_ret);
            let box_a2 = b.app(box_u, bv2);
            let rec_ret = b.app(bv2, bv0);
            let p_major = b.forall_e(b_n, box_a2, rec_ret);
            let p_minor = b.forall_e(h_n, minor_ty, p_major);
            let p_mot = b.forall_e(m_n, mot_ty, p_minor);
            b.forall_e(a_n, type_u, p_mot)
        };
        let rule_rhs = {
            let box_a = b.app(box_u, bv0);
            let mot_ty = b.forall_e(b_n, box_a, sort_v);
            let mk_ax = b.apps(mk_u, &[bv2, bv0]);
            let minor_ret = b.app(bv1, mk_ax);
            let minor_ty = b.forall_e(x_n, bv1, minor_ret);
            let body = b.app(bv1, bv0);
            let l_x = b.lam(x_n, bv2, body);
            let l_h = b.lam(h_n, minor_ty, l_x);
            let l_m = b.lam(m_n, mot_ty, l_h);
            b.lam(a_n, type_u, l_m)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{box_n},\"levelParams\":[{u_name}],\"name\":{mk_n},\"numFields\":1,\"numParams\":1,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{box_n}],\"k\":false,\"levelParams\":[{v_name},{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":1,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{box_n}],\"ctors\":[{mk_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[{u_name}],\"name\":{box_n},\"numIndices\":0,\"numNested\":0,\"numParams\":1,\"type\":{ind_ty}}}]}}}}"
        )
        .unwrap();

        // `def unbox.{u} (a : Type u) (b : PolyBox.{u} a) : a := PolyBox.0 b`
        let unbox_n = b.name_str(0, "unbox");
        let unbox_ty = {
            let box_a = b.app(box_u, bv0);
            let inner = b.forall_e(b_n, box_a, bv1);
            b.forall_e(a_n, type_u, inner)
        };
        let unbox_val = {
            let box_a = b.app(box_u, bv0);
            let proj = b.proj(box_n, 0, bv0);
            let inner = b.lam(b_n, box_a, proj);
            b.lam(a_n, type_u, inner)
        };
        b.add_def(unbox_n, &[u_name], unbox_ty, unbox_val, "{\"regular\":1}");

        // Warm `unbox.{0}` (Nat : Type 0) and `unbox.{1}` (Type 0 : Type 1) past `HOT_THRESHOLD = 32`!
        let unbox_0 = b.cnst(unbox_n, &[0]);
        let mk_0 = b.cnst(mk_n, &[0]);
        let unbox_1 = b.cnst(unbox_n, &[p.l1]);
        let mk_1 = b.cnst(mk_n, &[p.l1]);
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let eq_2 = b.cnst(p.eq_n, &[l2]);
        let eq_refl_2 = b.cnst(p.eq_refl_n, &[l2]);

        let mut cur_nat = p.nat_zero_c;
        for i in 0..40u32 {
            let boxed = b.apps(mk_0, &[p.nat_c, cur_nat]);
            let unboxed = b.apps(unbox_0, &[p.nat_c, boxed]);
            let tn = b.name_str(0, &format!("warm_u0_{i}"));
            let ty = b.apps(eq_1, &[p.nat_c, unboxed, cur_nat]);
            let pf = b.apps(eq_refl_1, &[p.nat_c, cur_nat]);
            b.add_thm(tn, &[], ty, pf);
            cur_nat = b.app(p.nat_succ_c, cur_nat);
        }

        // Now exercise `unbox.{1}` across `Type 0` (distinct universe level!) 40 times
        let boxed_nat_ty = b.apps(mk_1, &[p.type0, p.nat_c]);
        let mut cur_ty = p.nat_c;
        for i in 0..40u32 {
            let bx = b.apps(mk_1, &[p.type0, cur_ty]);
            let ub = b.apps(unbox_1, &[p.type0, bx]);
            let tn = b.name_str(0, &format!("warm_u1_{i}"));
            let target = if corrupt && i == 39 { p.prop } else { p.nat_c };
            let ty = b.apps(eq_2, &[p.type0, ub, target]);
            let pf = b.apps(eq_refl_2, &[p.type0, target]);
            b.add_thm(tn, &[], ty, pf);
            cur_ty = ub;
        }
        // Transitive E-graph chain: `unbox.{1} (mk.{1} Nat) == Nat`
        let ub_final = b.apps(unbox_1, &[p.type0, boxed_nat_ty]);
        let tn_trans = b.name_str(0, "egraph_trans");
        let ty_trans = b.apps(eq_2, &[p.type0, cur_ty, ub_final]);
        let pf_trans = b.apps(eq_refl_2, &[p.type0, p.nat_c]);
        b.add_thm(tn_trans, &[], ty_trans, pf_trans);
        b.finish()
    };

    assert_all_modes_exit(
        "spec_poly_struct_derive_and_egraph_ok",
        &make_case(false),
        0,
    );
    assert_all_modes_exit(
        "spec_poly_struct_derive_mismatch_reject",
        &make_case(true),
        1,
    );
}

#[test]
fn spec_deep_recursion_stack_safety_nat_ops_proj_let() {
    // Spec #27: Deep recursion stack safety across:
    //  1. 2^19 = 524,288-deep left-nested `Nat.add` (`g 19 0`, matching Arena `slowA`) — accept & reject
    //  2. 2^17 = 131,072-deep right-nested `Nat.add` (`h 17 0`) — accept & reject
    //  3. Open-child native Nat fallback (`Nat.add (Nat.mul x 0) 1 == 1` with free axiom `x : Nat`)
    //  4. 20,000-deep `Proj` chain — accept & reject
    //  5. 20,000-deep `Let` telescope — accept & reject
    let make_deep_nat_add = |depth_pow: u32, right_nested: bool, corrupt: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let y_n = b.name_str(0, "y");
        let a_n = b.name_str(0, "a");
        let ih_n = b.name_str(0, "ih");
        let n_n = b.name_str(0, "n");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);

        // def Nat.add (a b : Nat) : Nat := Nat.rec.{1} (fun _ => Nat) a (fun _ ih => Nat.succ ih) b
        let nat_add_n = b.name_str(p.nat_n, "add");
        let nat_add_ty = {
            let inner = b.forall_e(y_n, p.nat_c, p.nat_c);
            b.forall_e(x_n, p.nat_c, inner)
        };
        let nat_rec_1 = b.cnst(p.nat_rec_n, &[p.l1]);
        let nat_add_val = {
            let mot = b.lam(x_n, p.nat_c, p.nat_c);
            let step_body = b.app(p.nat_succ_c, bv0);
            let step1 = b.lam(y_n, p.nat_c, step_body);
            let step = b.lam(x_n, p.nat_c, step1);
            let body = b.apps(nat_rec_1, &[mot, bv1, step, bv0]);
            let l2 = b.lam(y_n, p.nat_c, body);
            b.lam(x_n, p.nat_c, l2)
        };
        b.add_def(nat_add_n, &[], nat_add_ty, nat_add_val, "{\"regular\":1}");
        let nat_add_c = b.cnst(nat_add_n, &[]);

        // def g (n : Nat) : Nat -> Nat :=
        //   Nat.rec.{1} (fun _ => Nat -> Nat) (fun a => a + 1 / 1 + a) (fun _ ih a => ih (ih a)) n
        let nat_to_nat = b.forall_e(a_n, p.nat_c, p.nat_c);
        let lit1 = b.nat_lit("1");
        let g_n = b.name_str(0, "g");
        let g_ty = b.forall_e(n_n, p.nat_c, nat_to_nat);
        let g_val = {
            let mot = b.lam(n_n, p.nat_c, nat_to_nat);
            let base_body = if right_nested {
                b.apps(nat_add_c, &[lit1, bv0])
            } else {
                b.apps(nat_add_c, &[bv0, lit1])
            };
            let base = b.lam(a_n, p.nat_c, base_body);
            let ih_a = b.app(bv1, bv0);
            let ih_ih_a = b.app(bv1, ih_a);
            let s3 = b.lam(a_n, p.nat_c, ih_ih_a);
            let s2 = b.lam(ih_n, nat_to_nat, s3);
            let s1 = b.lam(n_n, p.nat_c, s2);
            let body = b.apps(nat_rec_1, &[mot, base, s1, bv0]);
            b.lam(n_n, p.nat_c, body)
        };
        b.add_def(g_n, &[], g_ty, g_val, "{\"regular\":2}");
        let g_c = b.cnst(g_n, &[]);

        let lit_pow = b.nat_lit(&depth_pow.to_string());
        let lit0 = b.nat_lit("0");
        let slow_n = b.name_str(0, "slow");
        let slow_val = b.apps(g_c, &[lit_pow, lit0]);
        b.add_def(slow_n, &[], p.nat_c, slow_val, "{\"regular\":3}");
        let slow_c = b.cnst(slow_n, &[]);

        let expected_u64 = (1u64 << depth_pow) - u64::from(corrupt);
        let expected_lit = b.nat_lit(&expected_u64.to_string());
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let thm_n = b.name_str(0, "check_deep_add");
        let thm_ty = b.apps(eq_1, &[p.nat_c, slow_c, expected_lit]);
        let thm_pf = b.apps(eq_refl_1, &[p.nat_c, expected_lit]);
        b.add_thm(thm_n, &[], thm_ty, thm_pf);
        b.finish()
    };

    assert_all_modes_exit(
        "spec_deep_nat_add_left_nested_ok",
        &make_deep_nat_add(19, false, false),
        0,
    );
    assert_all_modes_exit(
        "spec_deep_nat_add_left_nested_reject",
        &make_deep_nat_add(19, false, true),
        1,
    );
    assert_all_modes_exit(
        "spec_deep_nat_add_right_nested_ok",
        &make_deep_nat_add(17, true, false),
        0,
    );
    assert_all_modes_exit(
        "spec_deep_nat_add_right_nested_reject",
        &make_deep_nat_add(17, true, true),
        1,
    );

    // Open-child fallback inside iterative `reduce_nat_binop`:
    // `Nat.add (Nat.mul x 0) 1 == 1` where `x : Nat` is an opaque axiom!
    let make_open_child_mul_zero = || -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let y_n = b.name_str(0, "y");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv3 = b.bvar(3);
        let nat_rec_1 = b.cnst(p.nat_rec_n, &[p.l1]);

        let nat_add_n = b.name_str(p.nat_n, "add");
        let nat_bin_ty = {
            let inner = b.forall_e(y_n, p.nat_c, p.nat_c);
            b.forall_e(x_n, p.nat_c, inner)
        };
        let nat_add_val = {
            let mot = b.lam(x_n, p.nat_c, p.nat_c);
            let step_body = b.app(p.nat_succ_c, bv0);
            let step1 = b.lam(y_n, p.nat_c, step_body);
            let step = b.lam(x_n, p.nat_c, step1);
            let body = b.apps(nat_rec_1, &[mot, bv1, step, bv0]);
            let l2 = b.lam(y_n, p.nat_c, body);
            b.lam(x_n, p.nat_c, l2)
        };
        b.add_def(nat_add_n, &[], nat_bin_ty, nat_add_val, "{\"regular\":1}");
        let nat_add_c = b.cnst(nat_add_n, &[]);

        // def Nat.mul (a b : Nat) : Nat := Nat.rec.{1} (fun _ => Nat) 0 (fun _ ih => Nat.add ih a) b
        let nat_mul_n = b.name_str(p.nat_n, "mul");
        let nat_mul_val = {
            let mot = b.lam(x_n, p.nat_c, p.nat_c);
            let step_body = b.apps(nat_add_c, &[bv0, bv3]);
            let step1 = b.lam(y_n, p.nat_c, step_body);
            let step = b.lam(x_n, p.nat_c, step1);
            let body = b.apps(nat_rec_1, &[mot, p.nat_zero_c, step, bv0]);
            let l2 = b.lam(y_n, p.nat_c, body);
            b.lam(x_n, p.nat_c, l2)
        };
        b.add_def(nat_mul_n, &[], nat_bin_ty, nat_mul_val, "{\"regular\":2}");
        let nat_mul_c = b.cnst(nat_mul_n, &[]);

        let ax_n = b.name_str(0, "free_x");
        b.add_axiom(ax_n, &[], p.nat_c);
        let ax_c = b.cnst(ax_n, &[]);
        let lit0 = b.nat_lit("0");
        let lit1 = b.nat_lit("1");
        let mul_x_0 = b.apps(nat_mul_c, &[ax_c, lit0]);
        let lhs = b.apps(nat_add_c, &[mul_x_0, lit1]);
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let thm_n = b.name_str(0, "open_mul_zero_child");
        let thm_ty = b.apps(eq_1, &[p.nat_c, lhs, lit1]);
        let thm_pf = b.apps(eq_refl_1, &[p.nat_c, lit1]);
        b.add_thm(thm_n, &[], thm_ty, thm_pf);
        b.finish()
    };
    assert_all_modes_exit(
        "spec_nat_binop_open_child_unfold_ok",
        &make_open_child_mul_zero(),
        0,
    );

    // Deep `Proj` chain (20,000 nested `RecWrap.0` projections over a `def` built via 20,000 `let`s —
    // exercises iterative `eval_node(Let/Proj)`, `infer_let`, `infer_proj`, and `proj_core` in O(1) C-stack!)
    let make_deep_proj = |depth: usize, corrupt: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let u_name = b.name_str(0, "u");
        let u = b.level_param(u_name);
        let sort_u = b.sort(u);
        let x_n = b.name_str(0, "x");
        let m_n = b.name_str(0, "motive");
        let h_n = b.name_str(0, "h");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);

        // `inductive RecWrap : Type 0 | mk : RecWrap -> RecWrap` (1-ctor inductive allows `.0` projections!)
        let wrap_n = b.name_str(0, "RecWrap");
        let mk_n = b.name_str(wrap_n, "mk");
        let rec_n = b.name_str(wrap_n, "rec");
        let wrap_c = b.cnst(wrap_n, &[]);
        let mk_c = b.cnst(mk_n, &[]);
        let rec_u = b.cnst(rec_n, &[u]);
        let mk_ty = b.forall_e(x_n, wrap_c, wrap_c);
        let mot_ty = b.forall_e(x_n, wrap_c, sort_u);
        let minor_ty = {
            let mx = b.app(bv1, bv0);
            let mk_x = b.app(mk_c, bv1);
            let m_mk = b.app(bv2, mk_x);
            let inner = b.forall_e(h_n, mx, m_mk);
            b.forall_e(x_n, wrap_c, inner)
        };
        let rec_ty = {
            let ret = b.app(bv2, bv0);
            let p2 = b.forall_e(x_n, wrap_c, ret);
            let p1 = b.forall_e(h_n, minor_ty, p2);
            b.forall_e(m_n, mot_ty, p1)
        };
        let rule_rhs = {
            let ih = b.apps(rec_u, &[bv2, bv1, bv0]);
            let body = b.apps(bv1, &[bv0, ih]);
            let l2 = b.lam(x_n, wrap_c, body);
            let l1 = b.lam(h_n, minor_ty, l2);
            b.lam(m_n, mot_ty, l1)
        };
        writeln!(
            b.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{wrap_n},\"levelParams\":[],\"name\":{mk_n},\"numFields\":1,\"numParams\":0,\"type\":{mk_ty}}}],\"recs\":[{{\"all\":[{wrap_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{rec_n},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{mk_n},\"nfields\":1,\"rhs\":{rule_rhs}}}],\"type\":{rec_ty}}}],\"types\":[{{\"all\":[{wrap_n}],\"ctors\":[{mk_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{wrap_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}",
            type0 = p.type0
        )
        .unwrap();

        let ax0_n = b.name_str(0, "rw0");
        let ax1_n = b.name_str(0, "rw1");
        b.add_axiom(ax0_n, &[], wrap_c);
        b.add_axiom(ax1_n, &[], wrap_c);
        let ax0_c = b.cnst(ax0_n, &[]);
        let ax1_c = b.cnst(ax1_n, &[]);

        // Build `RecWrap.mk^depth rw0` via a `let` telescope (O(1) RHS depth per step!)
        let mk_bv0 = b.app(mk_c, bv0);
        let mk_ax0 = b.app(mk_c, ax0_c);
        let mut let_body = bv0;
        for _ in 1..depth {
            let_body = b.let_e(x_n, wrap_c, mk_bv0, let_body);
        }
        let_body = b.let_e(x_n, wrap_c, mk_ax0, let_body);

        let w_n = b.name_str(0, "deep_wrapped");
        b.add_def(w_n, &[], wrap_c, let_body, "{\"regular\":1}");
        let mut proj_expr = b.cnst(w_n, &[]);
        for _ in 0..depth {
            proj_expr = b.proj(wrap_n, 0, proj_expr);
        }
        let target = if corrupt { ax1_c } else { ax0_c };
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let thm_n = b.name_str(0, "check_deep_proj");
        let thm_ty = b.apps(eq_1, &[wrap_c, proj_expr, target]);
        let thm_pf = b.apps(eq_refl_1, &[wrap_c, target]);
        b.add_thm(thm_n, &[], thm_ty, thm_pf);
        b.finish()
    };

    assert_all_modes_exit("spec_deep_proj_chain_ok", &make_deep_proj(20_000, false), 0);
    assert_all_modes_exit(
        "spec_deep_proj_chain_reject",
        &make_deep_proj(20_000, true),
        1,
    );

    // Deep `Let` telescope (20,000 nested lets — tests iterative `eval_node`/`infer_let`)
    let make_deep_let = |depth: usize, corrupt: bool| -> Vec<u8> {
        let mut b = SpecBuilder::new();
        let p = b.emit_eq_and_nat();
        let x_n = b.name_str(0, "x");
        let bv0 = b.bvar(0);
        let lit0 = b.nat_lit("0");
        let lit1 = b.nat_lit("1");
        let mut expr = bv0;
        for _ in 1..depth {
            expr = b.let_e(x_n, p.nat_c, bv0, expr);
        }
        expr = b.let_e(x_n, p.nat_c, lit0, expr);
        let target = if corrupt { lit1 } else { lit0 };
        let eq_1 = b.cnst(p.eq_n, &[p.l1]);
        let eq_refl_1 = b.cnst(p.eq_refl_n, &[p.l1]);
        let thm_n = b.name_str(0, "check_deep_let");
        let thm_ty = b.apps(eq_1, &[p.nat_c, expr, target]);
        let thm_pf = b.apps(eq_refl_1, &[p.nat_c, target]);
        b.add_thm(thm_n, &[], thm_ty, thm_pf);
        b.finish()
    };

    assert_all_modes_exit(
        "spec_deep_let_telescope_ok",
        &make_deep_let(20_000, false),
        0,
    );
    assert_all_modes_exit(
        "spec_deep_let_telescope_reject",
        &make_deep_let(20_000, true),
        1,
    );
}
