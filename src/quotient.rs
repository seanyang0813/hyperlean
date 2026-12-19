use crate::ast::{Declaration, HINT_OPAQUE};
use crate::env::Kernel;
use crate::error::{KResult, Verdict};
use crate::json::JsonVal;
use crate::level::LEVEL_ZERO;
use crate::value::{ValId, ENV_EMPTY};

impl Kernel {
    pub fn check_quotient(&mut self, d: &JsonVal) -> KResult<()> {
        let kind = d.req("kind")?.as_str()?;
        if !matches!(kind, "type" | "ctor" | "lift" | "ind") {
            return Err(Verdict::reject("unknown quotient kind"));
        }
        let qid = self
            .names
            .lookup_str(0, b"Quot")
            .ok_or_else(|| Verdict::reject("missing Quot name"))?;
        let expected = match kind {
            "type" => qid,
            "ctor" => self
                .names
                .lookup_str(qid, b"mk")
                .ok_or_else(|| Verdict::reject("missing Quot.mk name"))?,
            "lift" => self
                .names
                .lookup_str(qid, b"lift")
                .ok_or_else(|| Verdict::reject("missing Quot.lift name"))?,
            "ind" => self
                .names
                .lookup_str(qid, b"ind")
                .ok_or_else(|| Verdict::reject("missing Quot.ind name"))?,
            _ => unreachable!(),
        };
        let id = self.lookup_exp_name(d.req("name")?.as_u32()?)?;
        if id != expected || self.is_taken(id) {
            return Err(Verdict::reject("incorrect or duplicate quotient name"));
        }
        let ps_arr = d.req("levelParams")?.as_arr()?;
        let mut ps = Vec::with_capacity(ps_arr.len());
        for x in ps_arr {
            ps.push(self.lookup_exp_name(x.as_u32()?)?);
        }
        let need_lp = if kind == "lift" { 2 } else { 1 };
        if ps.len() != need_lp || ps.contains(&0) || (ps.len() == 2 && ps[0] == ps[1]) {
            return Err(Verdict::reject("incorrect quotient universe parameters"));
        }
        // Check prerequisites
        if kind != "type" && self.quot_ty == 0 {
            return Err(Verdict::reject("Quot must be declared first"));
        }
        if matches!(kind, "lift" | "ind") && self.quot_mk == 0 {
            return Err(Verdict::reject(
                "Quot.mk must be declared before Quot.lift/ind",
            ));
        }

        let mut us = Vec::with_capacity(ps.len());
        for &p in &ps {
            us.push(self.levels.mk_param(p));
        }
        let u = us[0];
        let prop = self.mk_sort(LEVEL_ZERO);
        let eq_id = self.check_quot_eq(u, prop)?;

        self.enter_params(&ps);
        let ty_node = self.lookup_exp_term(d.req("type")?.as_u32()?)?;
        crate::kfast!(self, self.sort_of(ty_node, ENV_EMPTY, 0, true));

        let mut cur = crate::kfast!(self, self.eval(ty_node, ENV_EMPTY, 0));
        let sort_u = self.mk_sort(u);
        let mut fresh = 0x8000_0000u32;
        let a_var = self.mk_var(fresh, sort_u);
        fresh += 1;
        cur = self.peel_pi_expect(cur, a_var, sort_u)?;

        let cur_pi = crate::kfast!(self, self.expect_pi(cur));
        let r_dom = self.rec(cur_pi).b;
        let r_var = self.mk_var(fresh, r_dom);
        fresh += 1;
        // r : A -> A -> Prop
        let x1 = self.mk_var(fresh, a_var);
        fresh += 1;
        let x2 = self.mk_var(fresh, a_var);
        fresh += 1;
        let rel1 = self.peel_pi_expect(r_dom, x1, a_var)?;
        let rel2 = self.peel_pi_expect(rel1, x2, a_var)?;
        if !crate::kfast!(self, self.rigid(rel2, prop)) {
            return Err(Verdict::reject("incorrect quotient relation codomain"));
        }
        cur = crate::kfast!(self, self.enter_binder(cur_pi, r_var));

        let u_list = self.levels.intern_list(&[u]);
        let q_const = self.mk_const(qid, u_list);
        let q_app = crate::kfast!(self, self.apply_slice(q_const, &[a_var, r_var]));

        match kind {
            "type" => {
                let one = self.levels.mk_succ(LEVEL_ZERO);
                let lifted = self.levels.mk_max(one, u);
                let s_l = self.mk_sort(lifted);
                let ok = if self.export_version >= (3, 2) {
                    crate::kfast!(self, self.rigid(cur, s_l))
                } else {
                    let s_u = self.mk_sort(u);
                    crate::kfast!(self, self.rigid(cur, s_u))
                        || crate::kfast!(self, self.rigid(cur, s_l))
                };
                if !ok {
                    return Err(Verdict::reject("incorrect Quot return sort"));
                }
            }
            "ctor" => {
                let a_val = self.mk_var(fresh, a_var);
                let res = self.peel_pi_expect(cur, a_val, a_var)?;
                if !crate::kfast!(self, self.rigid(res, q_app)) {
                    return Err(Verdict::reject("incorrect Quot.mk result type"));
                }
            }
            "lift" => {
                let v = us[1];
                let sort_v = self.mk_sort(v);
                let b_var = self.mk_var(fresh, sort_v);
                fresh += 1;
                cur = self.peel_pi_expect(cur, b_var, sort_v)?;

                let cur_pi = crate::kfast!(self, self.expect_pi(cur));
                let f_dom = self.rec(cur_pi).b;
                let f_var = self.mk_var(fresh, f_dom);
                fresh += 1;
                let fa = self.mk_var(fresh, a_var);
                fresh += 1;
                let f_cod = self.peel_pi_expect(f_dom, fa, a_var)?;
                if !crate::kfast!(self, self.rigid(f_cod, b_var)) {
                    return Err(Verdict::reject("incorrect Quot.lift function type"));
                }
                cur = crate::kfast!(self, self.enter_binder(cur_pi, f_var));

                let cur_pi = crate::kfast!(self, self.expect_pi(cur));
                let h_dom = self.rec(cur_pi).b;
                let h_var = self.mk_var(fresh, h_dom);
                fresh += 1;
                let ha = self.mk_var(fresh, a_var);
                fresh += 1;
                let hb = self.mk_var(fresh, a_var);
                fresh += 1;
                let h1 = self.peel_pi_expect(h_dom, ha, a_var)?;
                let h2 = self.peel_pi_expect(h1, hb, a_var)?;
                let rab = crate::kfast!(self, self.apply_slice(r_var, &[ha, hb]));
                let hr_v = self.mk_var(fresh, rab);
                fresh += 1;
                let h_res = self.peel_pi_expect(h2, hr_v, rab)?;
                let v_list = self.levels.intern_list(&[v]);
                let eq_c = self.mk_const(eq_id, v_list);
                let f_ha = crate::kfast!(self, self.apply1(f_var, ha));
                let f_hb = crate::kfast!(self, self.apply1(f_var, hb));
                let expected_eq = crate::kfast!(self, self.apply_slice(eq_c, &[b_var, f_ha, f_hb]));
                if !crate::kfast!(self, self.rigid(h_res, expected_eq)) {
                    return Err(Verdict::reject("incorrect Quot.lift proof hypothesis"));
                }
                cur = crate::kfast!(self, self.enter_binder(cur_pi, h_var));

                let qv = self.mk_var(fresh, q_app);
                let final_res = self.peel_pi_expect(cur, qv, q_app)?;
                if !crate::kfast!(self, self.rigid(final_res, b_var)) {
                    return Err(Verdict::reject("incorrect Quot.lift return type"));
                }
            }
            "ind" => {
                let cur_pi = crate::kfast!(self, self.expect_pi(cur));
                let p_dom = self.rec(cur_pi).b;
                let p_var = self.mk_var(fresh, p_dom);
                fresh += 1;
                let pq = self.mk_var(fresh, q_app);
                fresh += 1;
                let p_cod = self.peel_pi_expect(p_dom, pq, q_app)?;
                if !crate::kfast!(self, self.rigid(p_cod, prop)) {
                    return Err(Verdict::reject("incorrect Quot.ind motive type"));
                }
                cur = crate::kfast!(self, self.enter_binder(cur_pi, p_var));

                let cur_pi = crate::kfast!(self, self.expect_pi(cur));
                let h_dom = self.rec(cur_pi).b;
                let h_var = self.mk_var(fresh, h_dom);
                fresh += 1;
                let ha = self.mk_var(fresh, a_var);
                fresh += 1;
                let h_res = self.peel_pi_expect(h_dom, ha, a_var)?;
                let mk_c = self.mk_const(self.quot_mk, u_list);
                let mk_app = crate::kfast!(self, self.apply_slice(mk_c, &[a_var, r_var, ha]));
                let p_mk = crate::kfast!(self, self.apply1(p_var, mk_app));
                if !crate::kfast!(self, self.rigid(h_res, p_mk)) {
                    return Err(Verdict::reject("incorrect Quot.ind minor premise"));
                }
                cur = crate::kfast!(self, self.enter_binder(cur_pi, h_var));

                let qv = self.mk_var(fresh, q_app);
                let final_res = self.peel_pi_expect(cur, qv, q_app)?;
                let p_qv = crate::kfast!(self, self.apply1(p_var, qv));
                if !crate::kfast!(self, self.rigid(final_res, p_qv)) {
                    return Err(Verdict::reject("incorrect Quot.ind return type"));
                }
            }
            _ => unreachable!(),
        }

        let seq = self.alloc_seq();
        let decl = Declaration {
            params_id: self.cur_params_id,
            ty: ty_node,
            body: 0,
            height: HINT_OPAQUE,
            seq,
        };
        {
            let sh = self.shared_mut();
            sh.decls.insert(id, decl);
            match kind {
                "type" => sh.quot_ty = id,
                "ctor" => sh.quot_mk = id,
                "lift" => sh.quot_lift = id,
                "ind" => sh.quot_ind = id,
                _ => {}
            }
        }
        self.classify_and_set_sort_class(id, ty_node);
        if matches!(kind, "lift" | "ind") {
            self.set_head_class(id, crate::env::HC_REC);
        }
        Ok(())
    }

    fn peel_pi_expect(&mut self, t: ValId, var: ValId, expected_dom: ValId) -> KResult<ValId> {
        let pi = crate::kfast!(self, self.expect_pi(t));
        let dom = self.rec(pi).b;
        if !crate::kfast!(self, self.rigid(dom, expected_dom)) {
            return Err(Verdict::reject("quotient binder domain mismatch"));
        }
        Ok(crate::kfast!(self, self.enter_binder(pi, var)))
    }

    fn check_quot_eq(&mut self, u: u32, prop: ValId) -> KResult<u32> {
        let eq = self
            .names
            .lookup_str(0, b"Eq")
            .ok_or_else(|| Verdict::reject("missing Eq for Quot"))?;
        let st = *self
            .structures
            .get(eq)
            .ok_or_else(|| Verdict::reject("Eq is not an inductive structure"))?;
        let refl_name = self
            .names
            .lookup_str(eq, b"refl")
            .ok_or_else(|| Verdict::reject("missing Eq.refl"))?;
        if !st.indexed || st.nfields != 0 || st.nparams != 2 || st.ctor != refl_name {
            return Err(Verdict::reject("invalid Eq structure for Quot"));
        }
        let ed = *self
            .decls
            .get(eq)
            .ok_or_else(|| Verdict::reject("missing Eq declaration"))?;
        if self.levels.list_slice(ed.params_id).len() != 1 {
            return Err(Verdict::reject("invalid Eq universe count"));
        }
        let u_list = self.levels.intern_list(&[u]);
        let esub = self.levels.intern_sub(ed.params_id, u_list);
        let mut eqty = crate::kfast!(self, self.eval(ed.ty, ENV_EMPTY, esub));
        let sort_u = self.mk_sort(u);
        let a = self.mk_var(0x8001_0000, sort_u);
        eqty = self.peel_pi_expect(eqty, a, sort_u)?;
        let x = self.mk_var(0x8001_0001, a);
        eqty = self.peel_pi_expect(eqty, x, a)?;
        let y = self.mk_var(0x8001_0002, a);
        eqty = self.peel_pi_expect(eqty, y, a)?;
        if !crate::kfast!(self, self.rigid(eqty, prop)) {
            return Err(Verdict::reject("invalid Eq return sort"));
        }
        let cd = *self
            .decls
            .get(st.ctor)
            .ok_or_else(|| Verdict::reject("missing Eq.refl declaration"))?;
        let csub = self.levels.intern_sub(cd.params_id, u_list);
        let cty = crate::kfast!(self, self.eval(cd.ty, ENV_EMPTY, csub));
        let c1 = self.peel_pi_expect(cty, a, sort_u)?;
        let c2 = self.peel_pi_expect(c1, x, a)?;
        let eq_c = self.mk_const(eq, u_list);
        let expected = crate::kfast!(self, self.apply_slice(eq_c, &[a, x, x]));
        if !crate::kfast!(self, self.rigid(c2, expected)) {
            return Err(Verdict::reject("invalid Eq.refl type"));
        }
        Ok(eq)
    }
}
