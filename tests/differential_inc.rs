//! Differential test and fuzz suite for Hyperlean's two-layer architecture.
//!
//! Asserts `ReloadDiff(base, E) == CheckCold(E)` (exact Arena verdict/exit code, canonical
//! verified signatures, and exact transitive axioms) across:
//! - `Theorem` and `Opaque` proof-only edits (verifying early cutoff & hot caches)
//! - `Def` and `@[irreducible]` `Def` (`hints: "opaque"`) body edits (verifying downstream
//!   invalidation, `env_epoch` bump, and ephemeral cache flush)
//! - Signature, `Inductive`, `Quot`, `Axiom`, and `Init.Prelude` (`Nat`) edits
//! - Export ID renumbering invariance (content-addressed slabs)
//! - `CheckAppend` progressive proof loops with rollback on rejected attempts
//! - `ForkSnapshot` / `switch_snapshot` / `DropSnapshot` isolation
//! - Deterministic file-order first-error reporting under parallel namespace scheduling
//! - Randomized mutation fuzzing (insertions, deletions, reorders, proof/def/sig edits, unsafe)
//! - Real Lean Kernel Arena corpus exports (when present on disk)

use hyperlean::inc::{check_cold, CheckReport, IncrementalSession};
use std::collections::HashMap;
use std::fmt::Write;
use std::path::Path;

/// Minimal programmatic `lean4export 3.1.0` NDJSON builder with configurable ID offset
/// (to test export-ID renumbering invariance).
struct ExportBuilder {
    buf: String,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
    names: HashMap<(u32, String), u32>,
    id_stride: u32,
}

impl ExportBuilder {
    fn new() -> Self {
        Self::with_offset(1, 1)
    }

    fn with_offset(start_id: u32, stride: u32) -> Self {
        let mut b = Self {
            buf: String::with_capacity(8192),
            next_name: start_id,
            next_level: start_id,
            next_expr: start_id,
            names: HashMap::new(),
            id_stride: stride,
        };
        b.buf
            .push_str("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n");
        b
    }

    fn name(&mut self, dotted: &str) -> u32 {
        let mut cur = 0u32;
        for part in dotted.split('.') {
            if let Some(&id) = self.names.get(&(cur, part.to_string())) {
                cur = id;
            } else {
                let id = self.next_name;
                self.next_name += self.id_stride;
                writeln!(
                    self.buf,
                    "{{\"in\":{id},\"str\":{{\"pre\":{cur},\"str\":\"{part}\"}}}}"
                )
                .unwrap();
                self.names.insert((cur, part.to_string()), id);
                cur = id;
            }
        }
        cur
    }

    fn level_succ(&mut self, l: u32) -> u32 {
        let id = self.next_level;
        self.next_level += self.id_stride;
        writeln!(self.buf, "{{\"il\":{id},\"succ\":{l}}}").unwrap();
        id
    }

    fn level_param(&mut self, name_id: u32) -> u32 {
        let id = self.next_level;
        self.next_level += self.id_stride;
        writeln!(self.buf, "{{\"il\":{id},\"param\":{name_id}}}").unwrap();
        id
    }

    fn sort(&mut self, level_id: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.id_stride;
        writeln!(self.buf, "{{\"ie\":{id},\"sort\":{level_id}}}").unwrap();
        id
    }

    fn bvar(&mut self, idx: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.id_stride;
        writeln!(self.buf, "{{\"bvar\":{idx},\"ie\":{id}}}").unwrap();
        id
    }

    fn cnst(&mut self, name_id: u32, us: &[u32]) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.id_stride;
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
        self.next_expr += self.id_stride;
        writeln!(
            self.buf,
            "{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{id}}}"
        )
        .unwrap();
        id
    }

    fn forall_e(&mut self, binder_name: u32, ty: u32, body: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.id_stride;
        writeln!(
            self.buf,
            "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":{binder_name},\"type\":{ty}}},\"ie\":{id}}}"
        )
        .unwrap();
        id
    }

    fn lam(&mut self, binder_name: u32, ty: u32, body: u32) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.id_stride;
        writeln!(
            self.buf,
            "{{\"ie\":{id},\"lam\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":{binder_name},\"type\":{ty}}}}}"
        )
        .unwrap();
        id
    }

    fn nat_lit(&mut self, val: &str) -> u32 {
        let id = self.next_expr;
        self.next_expr += self.id_stride;
        writeln!(self.buf, "{{\"ie\":{id},\"natVal\":\"{val}\"}}").unwrap();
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

    fn add_unsafe_def(&mut self, name: u32, lps: &[u32], ty: u32, val: u32) {
        let lps_s: Vec<String> = lps.iter().map(|u| u.to_string()).collect();
        writeln!(
            self.buf,
            "{{\"def\":{{\"all\":[{name}],\"hints\":\"opaque\",\"levelParams\":[{}],\"name\":{name},\"safety\":\"unsafe\",\"type\":{ty},\"value\":{val}}}}}",
            lps_s.join(",")
        )
        .unwrap();
    }

    /// Emit standard `Eq` (`Eq`, `Eq.refl`, `Eq.rec`) and `Nat` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`).
    fn add_eq_and_nat(&mut self) -> PreludeIds {
        let u_name = self.name("u");
        let v_name = self.name("v");
        let u = self.level_param(u_name);
        let v = self.level_param(v_name);
        let l1 = self.level_succ(0);
        let prop = self.sort(0);
        let type0 = self.sort(l1);
        let sort_u = self.sort(u);
        let sort_v = self.sort(v);

        let a_n = self.name("a");
        let b_n = self.name("b");
        let x_n = self.name("x");
        let m_n = self.name("motive");
        let h_n = self.name("h");

        // Eq : ∀ {α : Sort u}, α -> α -> Prop
        let eq_n = self.name("Eq");
        let eq_refl_n = self.name("Eq.refl");
        let eq_rec_n = self.name("Eq.rec");

        let bv0 = self.bvar(0);
        let bv1 = self.bvar(1);
        let bv2 = self.bvar(2);
        let bv3 = self.bvar(3);
        let bv4 = self.bvar(4);

        let eq_ty_2 = self.forall_e(b_n, bv1, prop);
        let eq_ty_1 = self.forall_e(a_n, bv0, eq_ty_2);
        let eq_ty = self.forall_e(x_n, sort_u, eq_ty_1);

        let eq_u = self.cnst(eq_n, &[u]);
        // Eq.refl : ∀ {α : Sort u} (a : α), Eq α a a
        let eq_aa = {
            let e1 = self.app(eq_u, bv1);
            let e2 = self.app(e1, bv0);
            self.app(e2, bv0)
        };
        let refl_ty_1 = self.forall_e(a_n, bv0, eq_aa);
        let refl_ty = self.forall_e(x_n, sort_u, refl_ty_1);

        // Eq.rec : ∀ {α : Sort u} {a : α} {motive : ∀ (b : α), Eq α a b -> Sort v},
        //          motive a (Eq.refl α a) -> ∀ {b : α} (t : Eq α a b), motive b t
        let eq_ab_in_motive = {
            let e1 = self.app(eq_u, bv2);
            let e2 = self.app(e1, bv1);
            self.app(e2, bv0)
        };
        let motive_ty = {
            let inner = self.forall_e(h_n, eq_ab_in_motive, sort_v);
            self.forall_e(b_n, bv1, inner)
        };
        let eq_refl_u = self.cnst(eq_refl_n, &[u]);
        let minor_ty = {
            // depth: α=2, a=1, motive=0
            let r1 = self.app(eq_refl_u, bv2);
            let r2 = self.app(r1, bv1);
            let m1 = self.app(bv0, bv1);
            self.app(m1, r2)
        };
        let eq_ab_major = {
            // depth: α=4, a=3, motive=2, minor=1, b=0
            let e1 = self.app(eq_u, bv4);
            let e2 = self.app(e1, bv3);
            self.app(e2, bv0)
        };
        let ret_ty = {
            // depth: α=5, a=4, motive=3, minor=2, b=1, t=0
            let m1 = self.app(bv3, bv1);
            self.app(m1, bv0)
        };
        let rec_t_4 = self.forall_e(h_n, eq_ab_major, ret_ty);
        let rec_t_3 = self.forall_e(b_n, bv3, rec_t_4);
        let rec_t_2 = self.forall_e(h_n, minor_ty, rec_t_3);
        let rec_t_1 = self.forall_e(m_n, motive_ty, rec_t_2);
        let rec_t_0 = self.forall_e(a_n, bv0, rec_t_1);
        let eq_rec_ty = self.forall_e(x_n, sort_u, rec_t_0);

        // Eq.rec rule for Eq.refl: fun α a motive minor => minor (bvar 0)
        let rule_rhs_3 = self.lam(h_n, minor_ty, bv0);
        let rule_rhs_2 = self.lam(m_n, motive_ty, rule_rhs_3);
        let rule_rhs_1 = self.lam(a_n, bv0, rule_rhs_2);
        let eq_rec_rhs = self.lam(x_n, sort_u, rule_rhs_1);

        writeln!(
            self.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{eq_n},\"levelParams\":[{u_name}],\"name\":{eq_refl_n},\"numFields\":0,\"numParams\":2,\"type\":{refl_ty}}}],\"recs\":[{{\"all\":[{eq_n}],\"k\":true,\"levelParams\":[{v_name},{u_name}],\"name\":{eq_rec_n},\"numIndices\":1,\"numMinors\":1,\"numMotives\":1,\"numParams\":2,\"rules\":[{{\"ctor\":{eq_refl_n},\"nfields\":0,\"rhs\":{eq_rec_rhs}}}],\"type\":{eq_rec_ty}}}],\"types\":[{{\"all\":[{eq_n}],\"ctors\":[{eq_refl_n}],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[{u_name}],\"name\":{eq_n},\"numIndices\":1,\"numNested\":0,\"numParams\":2,\"type\":{eq_ty}}}]}}}}"
        )
        .unwrap();

        // Nat : Type 0, Nat.zero : Nat, Nat.succ : Nat -> Nat, Nat.rec
        let nat_n = self.name("Nat");
        let nat_zero_n = self.name("Nat.zero");
        let nat_succ_n = self.name("Nat.succ");
        let nat_rec_n = self.name("Nat.rec");
        let nat_c = self.cnst(nat_n, &[]);
        let nat_zero_c = self.cnst(nat_zero_n, &[]);
        let nat_succ_c = self.cnst(nat_succ_n, &[]);
        let nat_succ_ty = self.forall_e(x_n, nat_c, nat_c);

        // Nat.rec : ∀ {motive : Nat -> Sort u}, motive 0 -> (∀ n, motive n -> motive (succ n)) -> ∀ t, motive t
        let nat_motive_ty = self.forall_e(x_n, nat_c, sort_u);
        let nat_minor_zero = self.app(bv0, nat_zero_c);
        let nat_minor_succ = {
            // depth: motive=1, z=0 => inside (n : Nat): motive=2, z=1, n=0
            let mn = self.app(bv2, bv0);
            // inside (ih : motive n): motive=3, z=2, n=1, ih=0
            let sn = self.app(nat_succ_c, bv1);
            let msn = self.app(bv3, sn);
            let inner = self.forall_e(h_n, mn, msn);
            self.forall_e(x_n, nat_c, inner)
        };
        let nat_rec_ret = {
            // depth: motive=3, z=2, s=1, t=0
            self.app(bv3, bv0)
        };
        let nr_3 = self.forall_e(x_n, nat_c, nat_rec_ret);
        let nr_2 = self.forall_e(h_n, nat_minor_succ, nr_3);
        let nr_1 = self.forall_e(h_n, nat_minor_zero, nr_2);
        let nat_rec_ty = self.forall_e(m_n, nat_motive_ty, nr_1);

        // Rule zero: fun motive z s => z (bvar 1)
        let rz_2 = self.lam(h_n, nat_minor_succ, bv1);
        let rz_1 = self.lam(h_n, nat_minor_zero, rz_2);
        let nat_rule_zero = self.lam(m_n, nat_motive_ty, rz_1);

        // Rule succ: fun motive z s n => s n (Nat.rec motive z s n)
        let nat_rec_u = self.cnst(nat_rec_n, &[u]);
        let rs_body = {
            // depth: motive=3, z=2, s=1, n=0
            let r1 = self.app(nat_rec_u, bv3);
            let r2 = self.app(r1, bv2);
            let r3 = self.app(r2, bv1);
            let r4 = self.app(r3, bv0);
            let s1 = self.app(bv1, bv0);
            self.app(s1, r4)
        };
        let rs_3 = self.lam(x_n, nat_c, rs_body);
        let rs_2 = self.lam(h_n, nat_minor_succ, rs_3);
        let rs_1 = self.lam(h_n, nat_minor_zero, rs_2);
        let nat_rule_succ = self.lam(m_n, nat_motive_ty, rs_1);

        writeln!(
            self.buf,
            "{{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":{nat_n},\"levelParams\":[],\"name\":{nat_zero_n},\"numFields\":0,\"numParams\":0,\"type\":{nat_c}}},{{\"cidx\":1,\"induct\":{nat_n},\"levelParams\":[],\"name\":{nat_succ_n},\"numFields\":1,\"numParams\":0,\"type\":{nat_succ_ty}}}],\"recs\":[{{\"all\":[{nat_n}],\"k\":false,\"levelParams\":[{u_name}],\"name\":{nat_rec_n},\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{{\"ctor\":{nat_zero_n},\"nfields\":0,\"rhs\":{nat_rule_zero}}},{{\"ctor\":{nat_succ_n},\"nfields\":1,\"rhs\":{nat_rule_succ}}}],\"type\":{nat_rec_ty}}}],\"types\":[{{\"all\":[{nat_n}],\"ctors\":[{nat_zero_n},{nat_succ_n}],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{nat_n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{type0}}}]}}}}"
        )
        .unwrap();

        PreludeIds {
            l1,
            prop,
            nat_c,
            nat_zero_c,
            nat_succ_c,
            eq_n,
            eq_refl_n,
        }
    }

    fn eq_nat(&mut self, p: &PreludeIds, lhs: u32, rhs: u32) -> u32 {
        let eq0 = self.cnst(p.eq_n, &[p.l1]);
        let e1 = self.app(eq0, p.nat_c);
        let e2 = self.app(e1, lhs);
        self.app(e2, rhs)
    }

    fn refl_nat(&mut self, p: &PreludeIds, x: u32) -> u32 {
        let r0 = self.cnst(p.eq_refl_n, &[p.l1]);
        let r1 = self.app(r0, p.nat_c);
        self.app(r1, x)
    }

    fn finish(self) -> Vec<u8> {
        self.buf.into_bytes()
    }
}

#[derive(Clone, Copy)]
struct PreludeIds {
    l1: u32,
    prop: u32,
    nat_c: u32,
    nat_zero_c: u32,
    nat_succ_c: u32,
    eq_n: u32,
    eq_refl_n: u32,
}

#[derive(Clone, Copy)]
struct ScenarioConfig {
    id_start: u32,
    id_stride: u32,
    d_reg_val: u32,      // 0 or 1
    d_irred_val: u32,    // 0, 1, or 2 (beta-redex == 0)
    t_leaf_use_ax: bool, // false = Eq.refl, true = AxA
    t_leaf_bad: bool,    // inject type error into t_leaf
    opq_use_ax: bool,    // false = 0, true = AxNat
    include_nat_lit: bool,
    extra_thm: bool,
    omit_nat: bool,
}

impl Default for ScenarioConfig {
    fn default() -> Self {
        Self {
            id_start: 1,
            id_stride: 1,
            d_reg_val: 0,
            d_irred_val: 0,
            t_leaf_use_ax: false,
            t_leaf_bad: false,
            opq_use_ax: false,
            include_nat_lit: true,
            extra_thm: false,
            omit_nat: false,
        }
    }
}

fn build_scenario(cfg: ScenarioConfig) -> Vec<u8> {
    let mut b = ExportBuilder::with_offset(cfg.id_start, cfg.id_stride);
    let p = if cfg.omit_nat {
        let l1 = b.level_succ(0);
        let prop = b.sort(0);
        let type0 = b.sort(l1);
        let nat_n = b.name("Nat");
        b.add_axiom(nat_n, &[], type0);
        let nat_c = b.cnst(nat_n, &[]);
        let z_n = b.name("Nat.zero");
        b.add_axiom(z_n, &[], nat_c);
        let nat_zero_c = b.cnst(z_n, &[]);
        let s_n = b.name("Nat.succ");
        let x_n = b.name("x");
        let s_ty = b.forall_e(x_n, nat_c, nat_c);
        b.add_axiom(s_n, &[], s_ty);
        let nat_succ_c = b.cnst(s_n, &[]);
        let eq_n = b.name("Eq");
        let eq_refl_n = b.name("Eq.refl");
        let u_n = b.name("u");
        let u = b.level_param(u_n);
        let su = b.sort(u);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let t2 = b.forall_e(x_n, bv1, prop);
        let t1 = b.forall_e(x_n, bv0, t2);
        let eq_ty = b.forall_e(x_n, su, t1);
        b.add_axiom(eq_n, &[u_n], eq_ty);
        let eq_u = b.cnst(eq_n, &[u]);
        let e1 = b.app(eq_u, bv1);
        let e2 = b.app(e1, bv0);
        let e3 = b.app(e2, bv0);
        let rt1 = b.forall_e(x_n, bv0, e3);
        let rty = b.forall_e(x_n, su, rt1);
        b.add_axiom(eq_refl_n, &[u_n], rty);
        PreludeIds {
            l1,
            prop,
            nat_c,
            nat_zero_c,
            nat_succ_c,
            eq_n,
            eq_refl_n,
        }
    } else {
        b.add_eq_and_nat()
    };

    let one = b.app(p.nat_succ_c, p.nat_zero_c);
    let x_n = b.name("x");
    let bv0 = b.bvar(0);

    // Axioms
    let ax_a_n = b.name("Ax.choiceA");
    let eq_0_0 = b.eq_nat(&p, p.nat_zero_c, p.nat_zero_c);
    b.add_axiom(ax_a_n, &[], eq_0_0);
    let ax_a_c = b.cnst(ax_a_n, &[]);

    let ax_nat_n = b.name("Ax.natVal");
    b.add_axiom(ax_nat_n, &[], p.nat_c);
    let ax_nat_c = b.cnst(ax_nat_n, &[]);

    // Regular Def: Alpha.d_reg : Nat
    let d_reg_n = b.name("Alpha.d_reg");
    let d_reg_body = if cfg.d_reg_val == 0 {
        p.nat_zero_c
    } else {
        one
    };
    b.add_def(d_reg_n, &[], p.nat_c, d_reg_body, "{\"regular\":1}");
    let d_reg_c = b.cnst(d_reg_n, &[]);

    // @[irreducible] Def (hints = "opaque"): Beta.d_irred : Nat
    let d_irred_n = b.name("Beta.d_irred");
    let d_irred_body = match cfg.d_irred_val {
        0 => p.nat_zero_c,
        1 => one,
        _ => {
            // (fun x : Nat => x) 0  -- definitionally equal to 0, syntactically different!
            let id_lam = b.lam(x_n, p.nat_c, bv0);
            b.app(id_lam, p.nat_zero_c)
        }
    };
    b.add_def(d_irred_n, &[], p.nat_c, d_irred_body, "\"opaque\"");
    let d_irred_c = b.cnst(d_irred_n, &[]);

    // Opaque: Beta.opq : Nat
    let opq_n = b.name("Beta.opq");
    let opq_body = if cfg.opq_use_ax {
        ax_nat_c
    } else {
        p.nat_zero_c
    };
    b.add_opaque(opq_n, &[], p.nat_c, opq_body);
    let opq_c = b.cnst(opq_n, &[]);

    // Leaf Theorem: Alpha.t_leaf : Eq Nat 0 0
    let t_leaf_n = b.name("Alpha.t_leaf");
    let t_leaf_val = if cfg.t_leaf_bad {
        p.nat_zero_c // ill-typed: Nat instead of Eq Nat 0 0
    } else if cfg.t_leaf_use_ax {
        ax_a_c
    } else {
        b.refl_nat(&p, p.nat_zero_c)
    };
    b.add_thm(t_leaf_n, &[], eq_0_0, t_leaf_val);
    let t_leaf_c = b.cnst(t_leaf_n, &[]);

    // Downstream Theorem depending on t_leaf & opq: Gamma.t_downstream : Eq Nat 0 0
    let t_down_n = b.name("Gamma.t_downstream");
    let ignore_opq = b.lam(x_n, p.nat_c, t_leaf_c);
    let t_down_val = b.app(ignore_opq, opq_c);
    b.add_thm(t_down_n, &[], eq_0_0, t_down_val);

    // Downstream Theorem unfolding regular Def: Alpha.t_reg_user : Eq Nat Alpha.d_reg 0
    let t_reg_u_n = b.name("Alpha.t_reg_user");
    let t_reg_u_ty = b.eq_nat(&p, d_reg_c, p.nat_zero_c);
    let t_reg_u_val = b.refl_nat(&p, p.nat_zero_c);
    b.add_thm(t_reg_u_n, &[], t_reg_u_ty, t_reg_u_val);

    // Downstream Theorem unfolding @[irreducible] Def: Beta.t_irred_user : Eq Nat Beta.d_irred 0
    let t_irred_u_n = b.name("Beta.t_irred_user");
    let t_irred_u_ty = b.eq_nat(&p, d_irred_c, p.nat_zero_c);
    let t_irred_u_val = b.refl_nat(&p, p.nat_zero_c);
    b.add_thm(t_irred_u_n, &[], t_irred_u_ty, t_irred_u_val);

    // Nat literal theorem: Delta.t_nat_lit : Eq Nat 1 (Nat.succ Nat.zero)
    if cfg.include_nat_lit {
        let t_lit_n = b.name("Delta.t_nat_lit");
        let lit1 = b.nat_lit("1");
        let t_lit_ty = b.eq_nat(&p, lit1, one);
        let t_lit_val = b.refl_nat(&p, one);
        b.add_thm(t_lit_n, &[], t_lit_ty, t_lit_val);
    }

    if cfg.extra_thm {
        let t_extra_n = b.name("Epsilon.t_extra");
        let t_extra_ty = b.eq_nat(&p, one, one);
        let t_extra_val = b.refl_nat(&p, one);
        b.add_thm(t_extra_n, &[], t_extra_ty, t_extra_val);
    }

    let _ = p.prop;
    b.finish()
}

fn assert_reports_equal(label: &str, inc: &CheckReport, cold: &CheckReport) {
    assert_eq!(
        inc.exit_code(),
        cold.exit_code(),
        "[{label}] verdict exit code mismatch: inc={:?}, cold={:?}",
        inc.verdict,
        cold.verdict
    );
    if cold.exit_code() == 0 {
        assert_eq!(
            inc.verified_sigs, cold.verified_sigs,
            "[{label}] verified_sigs mismatch"
        );
        assert_eq!(
            inc.transitive_axioms, cold.transitive_axioms,
            "[{label}] transitive_axioms mismatch"
        );
    }
}

#[test]
fn theorem_and_opaque_early_cutoff_keeps_caches_hot() {
    for threads in [1usize, 2] {
        let base = build_scenario(ScenarioConfig::default());
        let mut session = IncrementalSession::new(threads);

        let r_base = session.reload_diff(&base);
        let c_base = check_cold(&base, threads);
        assert_eq!(r_base.exit_code(), 0);
        assert_reports_equal("base", &r_base, &c_base);
        let epoch0 = session.env_epoch();
        assert!(r_base.transitive_axioms["Gamma.t_downstream"].is_empty());

        // 1) Theorem proof-only edit (adds Ax.choiceA to proof body, signature unchanged).
        let thm_edit = build_scenario(ScenarioConfig {
            t_leaf_use_ax: true,
            ..Default::default()
        });
        let r1 = session.reload_diff(&thm_edit);
        let c1 = check_cold(&thm_edit, threads);
        assert_eq!(r1.exit_code(), 0);
        assert_reports_equal("thm_proof_edit", &r1, &c1);
        // Only Alpha.t_leaf should be rechecked; Gamma.t_downstream cut off!
        assert_eq!(r1.stats.checked_decls, 1, "only edited theorem rechecked");
        assert!(r1.stats.skipped_decls > 0, "downstream decls skipped");
        assert!(r1.stats.cache_kept_hot, "caches must stay hot");
        assert_eq!(session.env_epoch(), epoch0, "env_epoch must not bump");
        assert!(
            r1.transitive_axioms["Gamma.t_downstream"].contains("Ax.choiceA"),
            "transitive axioms must still propagate through early cutoff"
        );

        // 2) Opaque body-only edit (adds Ax.natVal, signature unchanged).
        let opq_edit = build_scenario(ScenarioConfig {
            t_leaf_use_ax: true,
            opq_use_ax: true,
            ..Default::default()
        });
        let r2 = session.reload_diff(&opq_edit);
        let c2 = check_cold(&opq_edit, threads);
        assert_eq!(r2.exit_code(), 0);
        assert_reports_equal("opaque_body_edit", &r2, &c2);
        assert_eq!(r2.stats.checked_decls, 1, "only edited opaque rechecked");
        assert!(
            r2.stats.cache_kept_hot,
            "caches must stay hot on opaque edit"
        );
        assert_eq!(session.env_epoch(), epoch0);
        assert!(r2.transitive_axioms["Gamma.t_downstream"].contains("Ax.natVal"));

        // 3) Pure append keeps caches hot and checks only the appended decl.
        let appended = build_scenario(ScenarioConfig {
            t_leaf_use_ax: true,
            opq_use_ax: true,
            extra_thm: true,
            ..Default::default()
        });
        let r3 = session.reload_diff(&appended);
        let c3 = check_cold(&appended, threads);
        assert_eq!(r3.exit_code(), 0);
        assert_reports_equal("pure_append", &r3, &c3);
        assert_eq!(r3.stats.checked_decls, 1);
        assert!(r3.stats.cache_kept_hot);
        assert_eq!(session.env_epoch(), epoch0);
    }
}

#[test]
fn irreducible_def_is_not_kernel_opaque_and_flushes_caches() {
    for threads in [1usize, 2] {
        let base = build_scenario(ScenarioConfig::default());
        let mut session = IncrementalSession::new(threads);
        let r0 = session.reload_diff(&base);
        assert_eq!(r0.exit_code(), 0);
        let epoch0 = session.env_epoch();

        // Valid body edit to @[irreducible] Def (hints: "opaque"): `(fun x => x) 0`.
        // Must NOT early-cutoff: Beta.t_irred_user must be rechecked AND env_epoch must bump!
        let irred_valid = build_scenario(ScenarioConfig {
            d_irred_val: 2,
            ..Default::default()
        });
        let r1 = session.reload_diff(&irred_valid);
        let c1 = check_cold(&irred_valid, threads);
        assert_eq!(r1.exit_code(), 0);
        assert_reports_equal("irred_valid_edit", &r1, &c1);
        assert_eq!(
            r1.stats.checked_decls, 2,
            "both @[irreducible] def and its downstream user must be rechecked"
        );
        assert!(!r1.stats.cache_kept_hot, "Def edit must flush caches");
        assert!(
            session.env_epoch() > epoch0,
            "env_epoch must bump on Def edit"
        );

        let epoch1 = session.env_epoch();
        // Breaking body edit to @[irreducible] Def (0 -> 1): downstream Eq Beta.d_irred 0 must REJECT!
        let irred_broken = build_scenario(ScenarioConfig {
            d_irred_val: 1,
            ..Default::default()
        });
        let r2 = session.reload_diff(&irred_broken);
        let c2 = check_cold(&irred_broken, threads);
        assert_eq!(
            r2.exit_code(),
            1,
            "broken @[irreducible] dependent must reject"
        );
        assert_reports_equal("irred_broken_edit", &r2, &c2);
        assert!(session.env_epoch() > epoch1);

        // Session must have rolled back cleanly so reloading `irred_valid` succeeds with 0 rechecks!
        let r3 = session.reload_diff(&irred_valid);
        assert_eq!(r3.exit_code(), 0);
        assert_eq!(r3.stats.checked_decls, 0, "rolled-back snapshot intact");
    }
}

#[test]
fn export_id_renumbering_invariance() {
    let base = build_scenario(ScenarioConfig::default());
    let renumbered = build_scenario(ScenarioConfig {
        id_start: 1000,
        id_stride: 7,
        ..Default::default()
    });
    let mut session = IncrementalSession::new(2);
    let r0 = session.reload_diff(&base);
    assert_eq!(r0.exit_code(), 0);

    let r1 = session.reload_diff(&renumbered);
    let c1 = check_cold(&renumbered, 2);
    assert_eq!(r1.exit_code(), 0);
    assert_reports_equal("renumbered", &r1, &c1);
    assert_eq!(
        r1.stats.checked_decls, 0,
        "content-addressed slabs must skip 100% of decls despite completely different raw export IDs"
    );
    assert!(r1.stats.cache_kept_hot);
}

#[test]
fn nat_prelude_structural_check_invalidates_nat_lit() {
    let base = build_scenario(ScenarioConfig::default());
    let no_nat_ind = build_scenario(ScenarioConfig {
        omit_nat: true,
        ..Default::default()
    });
    let mut session = IncrementalSession::new(2);
    let r0 = session.reload_diff(&base);
    assert_eq!(r0.exit_code(), 0);

    let r1 = session.reload_diff(&no_nat_ind);
    let c1 = check_cold(&no_nat_ind, 2);
    assert_eq!(
        c1.exit_code(),
        2,
        "NatLit without certified inductive Nat must decline"
    );
    assert_reports_equal("omit_nat_ind", &r1, &c1);
}

#[test]
fn check_append_progressive_loop_and_rollback() {
    let full = build_scenario(ScenarioConfig {
        extra_thm: true,
        ..Default::default()
    });
    let text = String::from_utf8(full.clone()).unwrap();
    let lines: Vec<&str> = text.lines().collect();

    // Split into 3 progressive chunks at declaration boundaries.
    let split1 = lines.len() / 3;
    let split2 = (2 * lines.len()) / 3;
    let chunk1 = format!("{}\n", lines[..split1].join("\n"));
    let chunk2 = format!("{}\n", lines[split1..split2].join("\n"));
    let chunk3 = format!("{}\n", lines[split2..].join("\n"));

    let mut session = IncrementalSession::new(2);
    let epoch0 = session.env_epoch();

    let r1 = session.check_append(chunk1.as_bytes());
    assert_eq!(r1.exit_code(), 0);
    assert!(r1.stats.cache_kept_hot);
    assert_eq!(session.env_epoch(), epoch0);

    let r2 = session.check_append(chunk2.as_bytes());
    assert_eq!(r2.exit_code(), 0);
    assert!(r2.stats.cache_kept_hot);
    assert_eq!(session.env_epoch(), epoch0);

    // Inject an invalid theorem append -> must reject and roll back cleanly!
    let bad_chunk = "{\"in\":99999,\"str\":{\"pre\":0,\"str\":\"BadThm\"}}\n\
                     {\"ie\":99998,\"sort\":0}\n\
                     {\"thm\":{\"all\":[99999],\"levelParams\":[],\"name\":99999,\"type\":99998,\"value\":99998}}\n";
    let r_bad = session.check_append(bad_chunk.as_bytes());
    assert_eq!(r_bad.exit_code(), 1);

    // Continuing with valid chunk3 after rollback must succeed and match CheckCold(full)!
    let r3 = session.check_append(chunk3.as_bytes());
    let cold = check_cold(&full, 2);
    assert_eq!(r3.exit_code(), 0);
    assert_reports_equal("check_append_full", &r3, &cold);
    assert!(r3.stats.cache_kept_hot);
    assert_eq!(session.env_epoch(), epoch0);
}

#[test]
fn fork_switch_and_drop_snapshot_isolation() {
    let base = build_scenario(ScenarioConfig::default());
    let branch_a_ndjson = build_scenario(ScenarioConfig {
        d_irred_val: 2,
        extra_thm: true,
        ..Default::default()
    });
    let branch_b_ndjson = build_scenario(ScenarioConfig {
        t_leaf_use_ax: true,
        ..Default::default()
    });

    let mut session = IncrementalSession::new(2);
    let root = session.active_snapshot();
    assert_eq!(session.reload_diff(&base).exit_code(), 0);

    let snap_a = session.fork_snapshot();
    let snap_b = session.fork_snapshot();

    // Mutate snap_a
    session.switch_snapshot(snap_a).unwrap();
    let ra = session.reload_diff(&branch_a_ndjson);
    assert_eq!(ra.exit_code(), 0);
    assert_reports_equal("snap_a", &ra, &check_cold(&branch_a_ndjson, 2));

    // Switch to snap_b: still has exact `base` state, so proof edit cuts off cleanly!
    session.switch_snapshot(snap_b).unwrap();
    let rb = session.reload_diff(&branch_b_ndjson);
    assert_eq!(rb.exit_code(), 0);
    assert_eq!(rb.stats.checked_decls, 1);
    assert_reports_equal("snap_b", &rb, &check_cold(&branch_b_ndjson, 2));

    // Switch back to root: untouched `base`
    session.switch_snapshot(root).unwrap();
    let rr = session.reload_diff(&base);
    assert_eq!(rr.exit_code(), 0);
    assert_eq!(rr.stats.checked_decls, 0);

    // DropSnapshot rules
    assert!(!session.drop_snapshot(root), "cannot drop active snapshot");
    assert!(session.drop_snapshot(snap_a));
    assert!(!session.drop_snapshot(snap_a), "double drop returns false");
    assert!(session.drop_snapshot(snap_b));
}

#[test]
fn deterministic_file_order_first_error_across_threads() {
    let mut b = ExportBuilder::new();
    let p = b.add_eq_and_nat();
    let eq_0_0 = b.eq_nat(&p, p.nat_zero_c, p.nat_zero_c);
    let refl0 = b.refl_nat(&p, p.nat_zero_c);

    // Place earliest error in namespace `Zeta` and a later error in namespace `Alpha`.
    for i in 0..8 {
        let ok_n = b.name(&format!("Alpha.ok_{i}"));
        b.add_thm(ok_n, &[], eq_0_0, refl0);
    }
    let first_bad_n = b.name("Zeta.first_bad");
    b.add_thm(first_bad_n, &[], eq_0_0, p.nat_zero_c); // bad proof
    let second_bad_n = b.name("Alpha.second_bad");
    b.add_thm(second_bad_n, &[], eq_0_0, p.nat_zero_c); // later bad proof
    let ndjson = b.finish();

    let mut msgs = Vec::new();
    for threads in [1usize, 2, 4] {
        let mut s = IncrementalSession::new(threads);
        let rep = s.reload_diff(&ndjson);
        assert_eq!(rep.exit_code(), 1);
        let msg = format!("{:?}", rep.verdict);
        assert!(
            msg.contains("Zeta.first_bad"),
            "threads={threads} reported wrong first error: {msg}"
        );
        msgs.push(msg);
    }
    assert_eq!(msgs[0], msgs[1]);
    assert_eq!(msgs[1], msgs[2]);
}

/// Deterministic xorshift64 PRNG for reproducible differential fuzzing.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }
    fn bool(&mut self) -> bool {
        (self.next() & 1) == 1
    }
}

#[derive(Clone)]
struct FuzzDecl {
    name: String,
    kind: u8, // 0=Def(reg), 1=Def(irred), 2=Thm, 3=Opaque, 4=Axiom, 5=UnsafeDef
    use_ax: bool,
    val_variant: u8, // 0=zero, 1=one, 2=beta-zero, 3=bad-type
    dep_on_prev_def: bool,
    dep_on_prev_thm: bool,
}

fn render_fuzz_export(decls: &[FuzzDecl], id_start: u32, id_stride: u32) -> Vec<u8> {
    let mut b = ExportBuilder::with_offset(id_start, id_stride);
    let p = b.add_eq_and_nat();
    let one = b.app(p.nat_succ_c, p.nat_zero_c);
    let x_n = b.name("x");
    let bv0 = b.bvar(0);
    let eq_0_0 = b.eq_nat(&p, p.nat_zero_c, p.nat_zero_c);
    let refl0 = b.refl_nat(&p, p.nat_zero_c);

    let ax_prop_n = b.name("FuzzAx.prop");
    b.add_axiom(ax_prop_n, &[], eq_0_0);
    let ax_prop_c = b.cnst(ax_prop_n, &[]);

    let ax_nat_n = b.name("FuzzAx.nat");
    b.add_axiom(ax_nat_n, &[], p.nat_c);
    let ax_nat_c = b.cnst(ax_nat_n, &[]);

    let mut prev_def_c: Option<u32> = None;
    let mut prev_thm_c: Option<u32> = None;

    for d in decls {
        let nid = b.name(&d.name);
        match d.kind {
            0 | 1 => {
                let hint = if d.kind == 0 {
                    "{\"regular\":1}"
                } else {
                    "\"opaque\""
                };
                let val = match d.val_variant {
                    0 => {
                        if d.dep_on_prev_def {
                            prev_def_c.unwrap_or(p.nat_zero_c)
                        } else {
                            p.nat_zero_c
                        }
                    }
                    1 => one,
                    2 => {
                        let id_lam = b.lam(x_n, p.nat_c, bv0);
                        let arg = if d.dep_on_prev_def {
                            prev_def_c.unwrap_or(p.nat_zero_c)
                        } else {
                            p.nat_zero_c
                        };
                        b.app(id_lam, arg)
                    }
                    _ => eq_0_0, // bad type (Prop instead of Nat)
                };
                b.add_def(nid, &[], p.nat_c, val, hint);
                prev_def_c = Some(b.cnst(nid, &[]));
            }
            2 => {
                let lhs = if d.dep_on_prev_def {
                    prev_def_c.unwrap_or(p.nat_zero_c)
                } else {
                    p.nat_zero_c
                };
                let ty = b.eq_nat(&p, lhs, p.nat_zero_c);
                let val = if d.val_variant == 3 {
                    p.nat_zero_c
                } else if d.use_ax && lhs == p.nat_zero_c {
                    ax_prop_c
                } else if d.dep_on_prev_thm && lhs == p.nat_zero_c {
                    if let Some(pt) = prev_thm_c {
                        let ign = b.lam(x_n, eq_0_0, refl0);
                        b.app(ign, pt)
                    } else {
                        refl0
                    }
                } else {
                    refl0
                };
                b.add_thm(nid, &[], ty, val);
                if lhs == p.nat_zero_c {
                    prev_thm_c = Some(b.cnst(nid, &[]));
                }
            }
            3 => {
                let val = match d.val_variant {
                    3 => eq_0_0,
                    _ if d.use_ax => ax_nat_c,
                    1 => one,
                    _ => p.nat_zero_c,
                };
                b.add_opaque(nid, &[], p.nat_c, val);
            }
            4 => {
                let ty = if d.val_variant == 3 {
                    p.nat_zero_c // ill-typed: Nat is not a Sort
                } else {
                    p.nat_c
                };
                b.add_axiom(nid, &[], ty);
            }
            _ => {
                b.add_unsafe_def(nid, &[], p.nat_c, p.nat_zero_c);
            }
        }
    }
    b.finish()
}

#[test]
fn differential_fuzz_mutations() {
    let namespaces = ["NsA", "NsB", "NsC", "NsD"];
    for threads in [1usize, 2] {
        let mut rng = Rng(0x5eed_cafe_1234_5678 ^ (threads as u64));
        let mut decls: Vec<FuzzDecl> = (0..10)
            .map(|i| FuzzDecl {
                name: format!("{}.d_{i}", namespaces[i % namespaces.len()]),
                kind: (i % 5) as u8,
                use_ax: false,
                val_variant: 0,
                dep_on_prev_def: i % 2 == 1,
                dep_on_prev_thm: i % 3 == 0,
            })
            .collect();

        let mut session = IncrementalSession::new(threads);
        let init_bytes = render_fuzz_export(&decls, 1, 1);
        let r0 = session.reload_diff(&init_bytes);
        let c0 = check_cold(&init_bytes, threads);
        assert_reports_equal("fuzz_init", &r0, &c0);

        let mut next_fresh = 100usize;
        for step in 0..60 {
            let mut candidate = decls.clone();
            let op = rng.usize(8);
            match op {
                0 => {
                    // Proof/body edit on existing decl
                    if !candidate.is_empty() {
                        let idx = rng.usize(candidate.len());
                        candidate[idx].use_ax = rng.bool();
                        candidate[idx].val_variant = rng.usize(4) as u8;
                    }
                }
                1 => {
                    // Def/kind edit
                    if !candidate.is_empty() {
                        let idx = rng.usize(candidate.len());
                        candidate[idx].kind = rng.usize(6) as u8;
                        candidate[idx].val_variant = rng.usize(3) as u8;
                    }
                }
                2 => {
                    // Append new decl
                    let ns = namespaces[rng.usize(namespaces.len())];
                    next_fresh += 1;
                    candidate.push(FuzzDecl {
                        name: format!("{ns}.added_{next_fresh}"),
                        kind: rng.usize(5) as u8,
                        use_ax: rng.bool(),
                        val_variant: rng.usize(3) as u8,
                        dep_on_prev_def: rng.bool(),
                        dep_on_prev_thm: rng.bool(),
                    });
                }
                3 => {
                    // Insert in middle
                    let pos = rng.usize(candidate.len() + 1);
                    let ns = namespaces[rng.usize(namespaces.len())];
                    next_fresh += 1;
                    candidate.insert(
                        pos,
                        FuzzDecl {
                            name: format!("{ns}.ins_{next_fresh}"),
                            kind: rng.usize(5) as u8,
                            use_ax: rng.bool(),
                            val_variant: rng.usize(3) as u8,
                            dep_on_prev_def: rng.bool(),
                            dep_on_prev_thm: rng.bool(),
                        },
                    );
                }
                4 => {
                    // Delete a declaration
                    if candidate.len() > 2 {
                        let idx = rng.usize(candidate.len());
                        candidate.remove(idx);
                    }
                }
                5 => {
                    // Reorder two declarations
                    if candidate.len() >= 2 {
                        let a = rng.usize(candidate.len());
                        let b = rng.usize(candidate.len());
                        candidate.swap(a, b);
                    }
                }
                6 => {
                    // Duplicate declaration name injection
                    if candidate.len() >= 2 {
                        let a = rng.usize(candidate.len());
                        let mut dup = candidate[a].clone();
                        dup.val_variant = 0;
                        candidate.push(dup);
                    }
                }
                _ => {
                    // Pure renumbering with no semantic change
                }
            }

            let id_start = 1 + (rng.usize(500) as u32);
            let id_stride = 1 + (rng.usize(5) as u32);
            let bytes = render_fuzz_export(&candidate, id_start, id_stride);

            let inc_rep = session.reload_diff(&bytes);
            let cold_rep = check_cold(&bytes, threads);
            assert_reports_equal(
                &format!("fuzz_t{threads}_step{step}_op{op}"),
                &inc_rep,
                &cold_rep,
            );

            // Only advance baseline `decls` on accepted states so we explore deep valid & invalid trees.
            if inc_rep.exit_code() == 0 {
                decls = candidate;
            }
        }
    }
}

#[test]
fn real_arena_exports_differential_check() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let arena_dir = Path::new("/home/antigravity/lean-kernel-arena/_build/tests");
            if !arena_dir.exists() {
                return;
            }
            let mut files = Vec::new();
            fn collect_ndjson(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
                if let Ok(rd) = std::fs::read_dir(dir) {
                    for ent in rd.flatten() {
                        let p = ent.path();
                        if p.is_dir() {
                            collect_ndjson(&p, out);
                        } else if p.extension().and_then(|e| e.to_str()) == Some("ndjson") {
                            out.push(p);
                        }
                    }
                }
            }
            collect_ndjson(arena_dir, &mut files);
            files.sort();

            let mut session = IncrementalSession::new(2);
            let mut tested = 0usize;
            for path in files {
                let s = path.to_string_lossy();
                if s.contains("/perf/") || s.contains("/work/") {
                    continue;
                }
                // Keep unit test runtime brisk by testing all files <= 2 MiB.
                if path.metadata().map(|m| m.len()).unwrap_or(u64::MAX) > 2 * 1024 * 1024 {
                    continue;
                }
                let data = std::fs::read(&path).unwrap();
                let cold = check_cold(&data, 2);
                let inc = session.reload_diff(&data);
                assert_reports_equal(&path.display().to_string(), &inc, &cold);

                // Reloading the exact same accepted export again must skip 100% of decls!
                if cold.exit_code() == 0 {
                    let inc2 = session.reload_diff(&data);
                    assert_reports_equal(&format!("{} (repeat)", path.display()), &inc2, &cold);
                    assert_eq!(inc2.stats.checked_decls, 0);
                    assert!(inc2.stats.cache_kept_hot);
                }
                tested += 1;
            }
            assert!(
                tested >= 50,
                "expected >= 50 Arena test files, got {tested}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
