use crate::ast::{
    ComputationRule, CtorMeta, Declaration, FamilyMeta, RecInfo, StructInfo, HINT_OPAQUE,
};
use crate::env::Kernel;
use crate::error::{KResult, Verdict};
use crate::json::JsonVal;
use crate::level::LEVEL_ZERO;
use crate::value::{ValId, ValKind, ENV_EMPTY};
use std::collections::{HashMap, HashSet};

struct SingleCtor {
    cid: u32,
    decl: Declaration,
    fields: Vec<ValId>,
    out_indices: Vec<ValId>,
    recursive: Vec<(ValId, Vec<ValId>, Vec<ValId>)>, // (field_var, binders, rec_indices)
}

struct RecField {
    target: usize, // index into group.families
    field: ValId,
    binders: Vec<ValId>,
    indices: Vec<ValId>,
}

struct RecMinor {
    ctor: ValId,
    ctor_params: u32,
    fields: Vec<ValId>,
    indices: Vec<ValId>,
    recursive: Vec<RecField>,
    reflexive: bool,
}

impl Kernel {
    pub fn check_inductive(&mut self, d: &JsonVal) -> KResult<()> {
        let types = d.req("types")?.as_arr()?;
        if types.is_empty() {
            return Err(Verdict::reject("empty inductive block"));
        }
        // Check isUnsafe flag on any type/ctor/rec
        for t in types {
            if t.get("isUnsafe")
                .and_then(|v| v.as_bool().ok())
                .unwrap_or(false)
            {
                return self.defer_unsafe_inductive(d);
            }
        }
        if types.len() == 1 && types[0].req("numNested")?.as_u32()? == 0 {
            self.check_single_inductive(d, &types[0])
        } else {
            self.check_group_inductive(d, types)
        }
    }

    fn defer_unsafe_inductive(&mut self, d: &JsonVal) -> KResult<()> {
        for key in ["types", "ctors", "recs"] {
            if let Some(arr) = d.get(key).and_then(|v| v.as_arr().ok()) {
                for item in arr {
                    let id = self.lookup_exp_name(item.req("name")?.as_u32()?)?;
                    if id == 0 || self.is_taken(id) {
                        return Err(Verdict::reject(
                            "duplicate or anonymous unsafe inductive name",
                        ));
                    }
                    self.shared_mut().unsafe_names.insert(id);
                }
            }
        }
        if self.deferred_decline.is_none() {
            self.deferred_decline = Some("unsafe inductive declaration".to_string());
        }
        Ok(())
    }

    fn parse_ind_decl(&mut self, item: &JsonVal) -> KResult<(u32, Declaration, Vec<u32>)> {
        let id = self.lookup_exp_name(item.req("name")?.as_u32()?)?;
        if id == 0 || self.is_taken(id) {
            return Err(Verdict::reject("duplicate or anonymous inductive item"));
        }
        let ps_arr = item.req("levelParams")?.as_arr()?;
        let mut ps = Vec::with_capacity(ps_arr.len());
        for x in ps_arr {
            let p = self.lookup_exp_name(x.as_u32()?)?;
            if p == 0 || ps.contains(&p) {
                return Err(Verdict::reject("invalid universe parameters in inductive"));
            }
            ps.push(p);
        }
        self.enter_params(&ps);
        let ty = self.lookup_exp_term(item.req("type")?.as_u32()?)?;
        let seq = self.next_seq;
        let decl = Declaration {
            params_id: self.cur_params_id,
            ty,
            body: 0,
            height: HINT_OPAQUE,
            seq,
        };
        Ok((id, decl, ps))
    }

    fn param_levels(&mut self, ps: &[u32]) -> Vec<u32> {
        ps.iter().map(|&p| self.levels.mk_param(p)).collect()
    }

    fn fresh_var(&mut self, fresh: &mut u32, dom: ValId) -> ValId {
        let d = *fresh;
        *fresh += 1;
        // Disjoint high-bit namespace so inductive parameters/fields/motives can never collide
        // with canonical `enter_binder_local` `same_key_local_depth` indices (0, 1, 2, ...).
        self.mk_var(0x8000_0000 | d, dom)
    }

    fn telescope(
        &mut self,
        mut t: ValId,
        count: usize,
        fresh: &mut u32,
    ) -> KResult<(Vec<ValId>, ValId)> {
        let mut vars = Vec::with_capacity(count);
        for _ in 0..count {
            let pi = crate::kfast!(self, self.expect_pi(t));
            let dom = self.rec(pi).b;
            let x = self.fresh_var(fresh, dom);
            vars.push(x);
            t = crate::kfast!(self, self.enter_binder(pi, x));
        }
        Ok((vars, t))
    }

    fn open_params(&mut self, mut t: ValId, params: &[ValId]) -> KResult<ValId> {
        for &p in params {
            let pi = crate::kfast!(self, self.expect_pi(t));
            let dom = self.rec(pi).b;
            let p_ty = crate::kfast!(self, self.value_type(p));
            if !crate::kfast!(self, self.rigid(dom, p_ty)) {
                return Err(Verdict::reject("inductive parameter type mismatch"));
            }
            t = crate::kfast!(self, self.enter_binder(pi, p));
        }
        Ok(t)
    }

    fn peel_binder(&mut self, t: ValId, x: ValId, want_pi: bool) -> KResult<ValId> {
        let w = crate::kfast!(self, self.whnf(t));
        let r = self.rec(w);
        if r.kind() != ValKind::Binder || r.is_pi() != want_pi {
            return Err(Verdict::reject(if want_pi {
                "expected Pi binder"
            } else {
                "expected Lam binder"
            }));
        }
        let dom = crate::kfast!(self, self.binder_dom(w));
        let x_ty = crate::kfast!(self, self.value_type(x));
        if !crate::kfast!(self, self.rigid(dom, x_ty)) {
            return Err(Verdict::reject(
                "binder domain mismatch in inductive/recursor",
            ));
        }
        Ok(crate::kfast!(self, self.enter_binder(w, x)))
    }

    fn spine_of(&self, v: ValId) -> (ValId, Vec<ValId>) {
        let r = self.rec(v);
        if r.kind() == ValKind::App {
            (r.a, self.store.app_args(v).to_vec())
        } else {
            (v, Vec::new())
        }
    }

    fn family_indices(
        &mut self,
        result: ValId,
        family_head: ValId,
        params: &[ValId],
        ni: usize,
    ) -> KResult<Vec<ValId>> {
        let w = crate::kfast!(self, self.whnf(result));
        let (hd, args) = self.spine_of(w);
        if !crate::kfast!(self, self.rigid(hd, family_head)) || args.len() != params.len() + ni {
            return Err(Verdict::reject(
                "constructor result does not match inductive family",
            ));
        }
        for (a, &p) in args.iter().zip(params.iter()) {
            if !crate::kfast!(self, self.rigid(*a, p)) {
                return Err(Verdict::reject("constructor parameter mismatch"));
            }
        }
        Ok(args[params.len()..].to_vec())
    }

    /// Check whether semantic value `v` syntactically mentions constant `target` (through binders/let-vars).
    /// Avoids unfolding previously declared constants (which cannot reference a newly-declared inductive!).
    fn mentions(&mut self, v: ValId, target: u32) -> KResult<bool> {
        let mut cache = [0u32; 256];
        let mut visits = 0u32;
        let mut overflow: Option<HashSet<ValId>> = None;
        self.mentions_rec(v, target, &mut cache, &mut visits, &mut overflow)
    }

    fn mentions_rec(
        &mut self,
        v: ValId,
        target: u32,
        cache: &mut [u32; 256],
        visits: &mut u32,
        overflow: &mut Option<HashSet<ValId>>,
    ) -> KResult<bool> {
        let v = crate::kfast!(self, self.force(v));
        let slot = ((v.wrapping_mul(0x9e37_79b9)) >> 24) as usize;
        if cache[slot] == v {
            return Ok(false);
        }
        if let Some(set) = overflow.as_mut() {
            if !set.insert(v) {
                return Ok(false);
            }
        } else {
            *visits += 1;
            if *visits > 128 {
                let mut set = HashSet::with_capacity(256);
                for &x in cache.iter() {
                    if x != 0 {
                        set.insert(x);
                    }
                }
                set.insert(v);
                *overflow = Some(set);
            }
        }
        cache[slot] = v;
        let r = self.rec(v);
        match r.kind() {
            ValKind::Const => Ok(r.a == target),
            ValKind::App => {
                if self.mentions_rec(r.a, target, cache, visits, overflow)? {
                    return Ok(true);
                }
                let start = r.b as usize;
                let len = r.d() as usize;
                for i in 0..len {
                    let a = self.store.args[start + i];
                    if self.mentions_rec(a, target, cache, visits, overflow)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ValKind::Proj => {
                if r.a == target {
                    return Ok(true);
                }
                self.mentions_rec(r.b, target, cache, visits, overflow)
            }
            ValKind::Binder => {
                let dom = crate::kfast!(self, self.binder_dom(v));
                if self.mentions_rec(dom, target, cache, visits, overflow)? {
                    return Ok(true);
                }
                let saved_depth = self.depth;
                let x = self.mk_var(1 << 27 | saved_depth, dom);
                self.enter_unused_binder();
                let body_res = self.enter_binder(v, x);
                let res = match body_res {
                    Ok(b) => self.mentions_rec(b, target, cache, visits, overflow),
                    Err(_) => Err(self.take_err()),
                };
                self.restore_depth(saved_depth);
                res
            }
            ValKind::Var => {
                if r.has_let_val() {
                    self.mentions_rec(r.c, target, cache, visits, overflow)
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        }
    }

    fn mentions_any(&mut self, v: ValId, ids: &[u32]) -> KResult<bool> {
        for &id in ids {
            if self.mentions(v, id)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn check_single_inductive(&mut self, d: &JsonVal, t: &JsonVal) -> KResult<()> {
        let recs = d.req("recs")?.as_arr()?;
        if recs.len() != 1 {
            return Err(Verdict::reject(
                "expected single recursor for simple inductive",
            ));
        }
        let (id, decl, ps) = self.parse_ind_decl(t)?;
        let all_arr = t.req("all")?.as_arr()?;
        if all_arr.len() != 1 || self.lookup_exp_name(all_arr[0].as_u32()?)? != id {
            return Err(Verdict::reject("incorrect inductive 'all' field"));
        }
        crate::kfast!(self, self.sort_of(decl.ty, ENV_EMPTY, 0, true));
        let us = self.param_levels(&ps);
        let us_id = self.levels.intern_list(&us);
        let family_head = self.mk_const(id, us_id);
        let np = t.req("numParams")?.as_u32()? as usize;
        let ni = t.req("numIndices")?.as_u32()? as usize;
        let mut fresh = 0u32;
        let ty_val = crate::kfast!(self, self.eval(decl.ty, ENV_EMPTY, 0));
        let (params, index_ty) = self.telescope(ty_val, np, &mut fresh)?;
        let (indices, mut terminal) = self.telescope(index_ty, ni, &mut fresh)?;
        if self.val_kind(terminal) != ValKind::Sort {
            terminal = crate::kfast!(self, self.whnf(terminal));
        }
        if self.val_kind(terminal) != ValKind::Sort {
            return Err(Verdict::reject("inductive family does not return a Sort"));
        }
        let term_level = self.rec(terminal).a;
        self.shared_mut().decls.insert(id, decl);
        self.classify_and_set_sort_class(id, decl.ty);

        // Constructors
        let ctors_json = d.req("ctors")?.as_arr()?;
        let ctor_ids_arr = t.req("ctors")?.as_arr()?;
        let mut ctor_ids = Vec::with_capacity(ctor_ids_arr.len());
        for x in ctor_ids_arr {
            ctor_ids.push(self.lookup_exp_name(x.as_u32()?)?);
        }
        if ctor_ids.len() != ctors_json.len() {
            return Err(Verdict::reject("constructor count mismatch"));
        }
        {
            let mut seen = HashSet::new();
            for (i, c) in ctors_json.iter().enumerate() {
                let cid = self.lookup_exp_name(c.req("name")?.as_u32()?)?;
                if cid != ctor_ids[i] || !seen.insert(cid) {
                    return Err(Verdict::reject("constructor list mismatch"));
                }
            }
        }
        let one = self.levels.mk_succ(LEVEL_ZERO);
        let nonzero = self.levels.is_never_zero(term_level);
        let is_zero = self.levels.ueq(term_level, LEVEL_ZERO);
        let flagged = self.export_version >= (3, 2) || t.get("isImpredicative").is_some();
        let (is_impredicative, is_k_flag, has_projections_flag, has_eta_flag, has_large_elim_flag) =
            if flagged {
                (
                    t.req("isImpredicative")?.as_bool()?,
                    t.req("isK")?.as_bool()?,
                    t.req("hasProjections")?.as_bool()?,
                    t.req("hasEta")?.as_bool()?,
                    t.req("hasLargeElim")?.as_bool()?,
                )
            } else {
                (false, false, true, false, false)
            };
        if flagged && is_impredicative && !is_zero {
            return Err(Verdict::reject(
                "inductive marked as impredicative must live in Prop",
            ));
        }
        let mut singleton = ctors_json.len() <= 1;
        let mut is_rec = false;
        let mut reflexive = false;
        let mut ctor_infos = Vec::with_capacity(ctors_json.len());

        for (i, c) in ctors_json.iter().enumerate() {
            let (cid, cd, _) = self.parse_ind_decl(c)?;
            if cd.params_id != decl.params_id
                || self.lookup_exp_name(c.req("induct")?.as_u32()?)? != id
                || c.req("cidx")?.as_u32()? as usize != i
                || c.req("numParams")?.as_u32()? as usize != np
            {
                return Err(Verdict::reject("constructor metadata mismatch"));
            }
            crate::kfast!(self, self.sort_of(cd.ty, ENV_EMPTY, 0, true));
            let cty_val = crate::kfast!(self, self.eval(cd.ty, ENV_EMPTY, 0));
            let field_ty = self.open_params(cty_val, &params)?;
            let nfields = c.req("numFields")?.as_u32()? as usize;
            let (fields, result) = self.telescope(field_ty, nfields, &mut fresh)?;
            let out_indices = self.family_indices(result, family_head, &params, ni)?;
            for &oi in &out_indices {
                if self.mentions(oi, id)? {
                    return Err(Verdict::reject("inductive occurs in constructor index"));
                }
            }
            let mut recursive = Vec::new();
            for &x in &fields {
                let x_ty = self.rec(x).b;
                let flev = crate::kfast!(self, self.value_sort_level(x_ty));
                let check_field_univ = if flagged { !is_impredicative } else { !is_zero };
                if check_field_univ && !self.levels.ule(flev, term_level) {
                    return Err(Verdict::reject("constructor field universe too large"));
                }
                if self.mentions(x_ty, id)? {
                    let (binders, rec_args) = self.check_single_rec_field(
                        x_ty,
                        id,
                        family_head,
                        &params,
                        ni,
                        &mut fresh,
                    )?;
                    reflexive |= !binders.is_empty();
                    recursive.push((x, binders, rec_args));
                }
                if !flagged {
                    let flev_is_zero = self.levels.ueq(flev, LEVEL_ZERO);
                    let in_out = out_indices
                        .iter()
                        .any(|&y| self.force(y).map(|fy| fy == x).unwrap_or(false));
                    singleton &= flev_is_zero || in_out;
                }
            }
            is_rec |= !recursive.is_empty();
            ctor_infos.push(SingleCtor {
                cid,
                decl: cd,
                fields,
                out_indices,
                recursive,
            });
        }

        if t.req("isRec")?.as_bool()? != is_rec {
            return Err(Verdict::reject("incorrect isRec flag"));
        }
        if flagged {
            if let Some(v) = t.get("isReflexive") {
                if v.as_bool()? && !reflexive {
                    return Err(Verdict::reject("incorrect isReflexive flag"));
                }
            }
        } else if t.req("isReflexive")?.as_bool()? && !reflexive {
            return Err(Verdict::reject("incorrect isReflexive flag"));
        }

        // Validate 3.2.0 feature flags
        if flagged {
            if is_k_flag && !(is_zero && ctor_infos.len() == 1 && ctor_infos[0].fields.is_empty()) {
                return Err(Verdict::reject("incorrect isK flag"));
            }
            if has_eta_flag && !has_projections_flag {
                return Err(Verdict::reject("type cannot have eta without projections"));
            }
            if has_projections_flag && (ctor_infos.len() != 1 || ni != 0 || is_impredicative) {
                return Err(Verdict::reject("incorrect hasProjections flag"));
            }
            if has_eta_flag && is_rec {
                return Err(Verdict::reject("recursive type cannot have eta"));
            }
            if has_large_elim_flag {
                if is_impredicative {
                    return Err(Verdict::reject(
                        "impredicative type cannot have large elimination",
                    ));
                }
                let ok = nonzero
                    || ctor_infos.is_empty()
                    || (ctor_infos.len() == 1 && (has_eta_flag || is_k_flag));
                if !ok {
                    return Err(Verdict::reject("incorrect hasLargeElim flag"));
                }
            }
        }

        for ci in &ctor_infos {
            self.shared_mut().decls.insert(ci.cid, ci.decl);
            self.classify_and_set_sort_class(ci.cid, ci.decl.ty);
        }

        // Recursor validation
        let r = &recs[0];
        let (rid, rd, rps) = self.parse_ind_decl(r)?;
        let expected_rid = self.names.lookup_str(id, b"rec").unwrap_or(0);
        if rid != expected_rid {
            return Err(Verdict::reject("incorrect recursor name"));
        }
        let r_all = r.req("all")?.as_arr()?;
        if r_all.len() != 1
            || self.lookup_exp_name(r_all[0].as_u32()?)? != id
            || r.req("numParams")?.as_u32()? as usize != np
            || r.req("numIndices")?.as_u32()? as usize != ni
            || r.req("numMotives")?.as_u32()? != 1
            || r.req("numMinors")?.as_u32()? as usize != ctor_infos.len()
        {
            return Err(Verdict::reject("incorrect recursor metadata"));
        }
        let is_k = if flagged {
            is_k_flag
        } else {
            is_zero && ctor_infos.len() == 1 && ctor_infos[0].fields.is_empty()
        };
        if r.req("k")?.as_bool()? != is_k {
            return Err(Verdict::reject("incorrect K flag"));
        }
        let large_elim = if flagged {
            has_large_elim_flag
        } else {
            nonzero || singleton
        };
        let target_sort = if large_elim {
            if rps.len() != ps.len() + 1 || rps[1..] != ps[..] {
                return Err(Verdict::reject("incorrect large elimination universe"));
            }
            let u0 = self.levels.mk_param(rps[0]);
            self.mk_sort(u0)
        } else {
            if rd.params_id != decl.params_id {
                return Err(Verdict::reject("illegal large elimination from Prop"));
            }
            self.mk_sort(LEVEL_ZERO)
        };
        crate::kfast!(self, self.sort_of(rd.ty, ENV_EMPTY, 0, true));
        let rty_val = crate::kfast!(self, self.eval(rd.ty, ENV_EMPTY, 0));
        let mut cursor = self.open_params(rty_val, &params)?;

        // Motive
        let c_pi = crate::kfast!(self, self.expect_pi(cursor));
        let motive_dom = self.rec(c_pi).b;
        let motive = self.fresh_var(&mut fresh, motive_dom);
        let fam_params = crate::kfast!(self, self.apply_slice(family_head, &params));
        let fam_at = crate::kfast!(self, self.apply_slice(fam_params, &indices));
        let major = self.fresh_var(&mut fresh, fam_at);
        let m_body = self.open_params(motive_dom, &indices)?;
        let m_ret = self.peel_binder(m_body, major, true)?;
        if !crate::kfast!(self, self.rigid(m_ret, target_sort)) {
            return Err(Verdict::reject("incorrect motive return sort"));
        }
        cursor = crate::kfast!(self, self.enter_binder(c_pi, motive));

        // Minors
        let mut minors = Vec::with_capacity(ctor_infos.len());
        for ci in &ctor_infos {
            let mpi = crate::kfast!(self, self.expect_pi(cursor));
            let mdom = self.rec(mpi).b;
            let minor_v = self.fresh_var(&mut fresh, mdom);
            let mut m = self.open_params(mdom, &ci.fields)?;
            for (x, binders, rec_args) in &ci.recursive {
                let ih_pi = crate::kfast!(self, self.expect_pi(m));
                let ih_dom = self.rec(ih_pi).b;
                let ih = self.fresh_var(&mut fresh, ih_dom);
                let ih_target = self.open_params(ih_dom, binders)?;
                let mot_at = crate::kfast!(self, self.apply_slice(motive, rec_args));
                let x_app = crate::kfast!(self, self.apply_slice(*x, binders));
                let expected_ih = crate::kfast!(self, self.apply1(mot_at, x_app));
                if !crate::kfast!(self, self.rigid_no_proof_irrel(ih_target, expected_ih)) {
                    return Err(Verdict::reject("incorrect induction hypothesis in minor"));
                }
                m = crate::kfast!(self, self.enter_binder(ih_pi, ih));
            }
            let ctor_c = self.mk_const(ci.cid, us_id);
            let ctor_p = crate::kfast!(self, self.apply_slice(ctor_c, &params));
            let ctor_app = crate::kfast!(self, self.apply_slice(ctor_p, &ci.fields));
            let mot_out = crate::kfast!(self, self.apply_slice(motive, &ci.out_indices));
            let expected_minor_ret = crate::kfast!(self, self.apply1(mot_out, ctor_app));
            if !crate::kfast!(self, self.rigid_no_proof_irrel(m, expected_minor_ret)) {
                return Err(Verdict::reject("incorrect minor premise result type"));
            }
            minors.push(minor_v);
            cursor = crate::kfast!(self, self.enter_binder(mpi, minor_v));
        }

        // Recursor final result
        let res_body = self.open_params(cursor, &indices)?;
        let res_final = self.peel_binder(res_body, major, true)?;
        let mot_idx = crate::kfast!(self, self.apply_slice(motive, &indices));
        let expected_res = crate::kfast!(self, self.apply1(mot_idx, major));
        if !crate::kfast!(self, self.rigid_no_proof_irrel(res_final, expected_res)) {
            return Err(Verdict::reject("incorrect recursor return type"));
        }
        self.shared_mut().decls.insert(rid, rd);
        self.classify_and_set_sort_class(rid, rd.ty);

        // Computation rules
        let rules_json = r.req("rules")?.as_arr()?;
        let rules_out = if flagged && !has_large_elim_flag {
            if !rules_json.is_empty() {
                return Err(Verdict::reject(
                    "recursor without large elimination must have empty rules",
                ));
            }
            Vec::new()
        } else {
            let rus = self.param_levels(&rps);
            let rus_id = self.levels.intern_list(&rus);
            let mut prefix = Vec::with_capacity(np + 1 + minors.len());
            prefix.extend_from_slice(&params);
            prefix.push(motive);
            prefix.extend_from_slice(&minors);
            let rec_const = self.mk_const(rid, rus_id);
            let rec_applied = crate::kfast!(self, self.apply_slice(rec_const, &prefix));

            if rules_json.len() != ctor_infos.len() {
                return Err(Verdict::reject("computation rule count mismatch"));
            }
            let mut rules_out = Vec::with_capacity(rules_json.len());
            let mut seen_ctors = HashSet::new();
            for rule in rules_json {
                let cid = self.lookup_exp_name(rule.req("ctor")?.as_u32()?)?;
                if !seen_ctors.insert(cid) {
                    return Err(Verdict::reject("duplicate computation rule"));
                }
                let Some(cidx) = ctor_infos.iter().position(|ci| ci.cid == cid) else {
                    return Err(Verdict::reject("computation rule for unknown constructor"));
                };
                let ci = &ctor_infos[cidx];
                let nf = rule.req("nfields")?.as_u32()? as usize;
                if nf != ci.fields.len() {
                    return Err(Verdict::reject("computation rule nfields mismatch"));
                }
                let rhs = self.lookup_exp_term(rule.req("rhs")?.as_u32()?)?;
                self.enter_params(&rps);
                crate::kfast!(self, self.infer(rhs, ENV_EMPTY, 0, true));
                let mut body = crate::kfast!(self, self.eval(rhs, ENV_EMPTY, 0));
                for &x in &prefix {
                    body = self.peel_binder(body, x, false)?;
                }
                for &x in &ci.fields {
                    body = self.peel_binder(body, x, false)?;
                }
                let (bh, bargs) = self.spine_of(body);
                if !crate::kfast!(self, self.rigid_no_proof_irrel(bh, minors[cidx]))
                    || bargs.len() != nf + ci.recursive.len()
                {
                    return Err(Verdict::reject("incorrect computation rule body"));
                }
                for (a, &f) in bargs[..nf].iter().zip(ci.fields.iter()) {
                    if !crate::kfast!(self, self.rigid_no_proof_irrel(*a, f)) {
                        return Err(Verdict::reject("incorrect computation rule field arg"));
                    }
                }
                for ((x, binders, rec_args), &hyp_arg) in
                    ci.recursive.iter().zip(bargs[nf..].iter())
                {
                    let mut hyp = hyp_arg;
                    for &y in binders {
                        hyp = self.peel_binder(hyp, y, false)?;
                    }
                    let rec_at = crate::kfast!(self, self.apply_slice(rec_applied, rec_args));
                    let x_at = crate::kfast!(self, self.apply_slice(*x, binders));
                    let expected_call = crate::kfast!(self, self.apply1(rec_at, x_at));
                    if !crate::kfast!(self, self.rigid_no_proof_irrel(hyp, expected_call)) {
                        return Err(Verdict::reject(
                            "incorrect recursive call in computation rule",
                        ));
                    }
                }
                let direct = ci
                    .recursive
                    .iter()
                    .map(|(x, binders, rec_args)| {
                        if !binders.is_empty() || !rec_args.is_empty() {
                            return None;
                        }
                        let fi = ci.fields.iter().position(|f| *f == *x)?;
                        Some((fi as u32, rid))
                    })
                    .collect::<Option<Vec<(u32, u32)>>>();
                rules_out.push(ComputationRule {
                    ctor_id: cid,
                    nfields: nf as u32,
                    rhs,
                    ctor_params: np as u32,
                    minor: (np + 1 + cidx) as u32,
                    direct_rec_fields: direct,
                });
            }
            rules_out
        };

        // Install recursor, family, constructors, structure, and Nat/Bool/String/ByteArray primitives!
        let ind_seq = self.alloc_seq();
        {
            let sh = self.shared_mut();
            sh.recursors.insert(
                rid,
                RecInfo {
                    nparams: np as u32,
                    nmotives: 1,
                    nindices: ni as u32,
                    nminors: ctor_infos.len() as u32,
                    k: is_k,
                    has_large_elim: !flagged || has_large_elim_flag,
                    major_family: id,
                    rules: rules_out,
                },
            );
            sh.families.insert(
                id,
                FamilyMeta {
                    nparams: np as u32,
                    nindices: ni as u32,
                    ctors: ctor_ids.clone(),
                    all: vec![id],
                },
            );
            for ci in &ctor_infos {
                sh.constructors.insert(
                    ci.cid,
                    CtorMeta {
                        family: id,
                        nparams: np as u32,
                        nfields: ci.fields.len() as u32,
                        non_prop: nonzero,
                    },
                );
            }
            if ctor_infos.len() == 1 {
                sh.structures.insert(
                    id,
                    StructInfo {
                        ctor: ctor_infos[0].cid,
                        nparams: np as u32,
                        nindices: ni as u32,
                        nfields: ctor_infos[0].fields.len() as u32,
                        indexed: ni != 0,
                        recursive: is_rec,
                        proof_eta: if flagged {
                            has_eta_flag
                        } else {
                            !nonzero && singleton
                        },
                        has_projections: if flagged { has_projections_flag } else { true },
                        has_eta: if flagged {
                            has_eta_flag
                        } else {
                            !is_rec && ni == 0
                        },
                        flagged,
                    },
                );
            }
        }
        self.set_head_class(rid, crate::env::HC_REC);

        // Recognize exact Nat, Bool, String, and ByteArray inductive shapes!
        if ps.is_empty() && np == 0 && ni == 0 && self.levels.ueq(term_level, one) {
            if ctor_infos.len() == 2 {
                if self.names.lookup_str(0, b"Nat") == Some(id)
                    && !reflexive
                    && ctor_infos[0].fields.is_empty()
                    && ctor_infos[1].fields.len() == 1
                    && ctor_infos[1].recursive.len() == 1
                    && self.names.lookup_str(id, b"zero") == Some(ctor_ids[0])
                    && self.names.lookup_str(id, b"succ") == Some(ctor_ids[1])
                {
                    {
                        let sh = self.shared_mut();
                        sh.nat_ty = id;
                        sh.nat_seq = ind_seq;
                        sh.nat_zero = ctor_ids[0];
                        sh.nat_succ = ctor_ids[1];
                    }
                    self.set_head_class(ctor_ids[0], crate::env::HC_NAT_ZERO);
                    self.set_head_class(ctor_ids[1], crate::env::HC_NAT_SUCC);
                } else if self.names.lookup_str(0, b"Bool") == Some(id)
                    && ctor_infos[0].fields.is_empty()
                    && ctor_infos[1].fields.is_empty()
                    && self.names.lookup_str(id, b"false") == Some(ctor_ids[0])
                    && self.names.lookup_str(id, b"true") == Some(ctor_ids[1])
                {
                    let sh = self.shared_mut();
                    sh.bool_ty = id;
                    sh.bool_false = ctor_ids[0];
                    sh.bool_true = ctor_ids[1];
                }
            } else if ctor_infos.len() == 1
                && !is_rec
                && !reflexive
                && (!flagged || (has_projections_flag && has_eta_flag))
            {
                if self.names.lookup_str(0, b"ByteArray") == Some(id)
                    && self.names.lookup_str(id, b"mk") == Some(ctor_ids[0])
                    && ctor_infos[0].fields.len() == 1
                {
                    if let (Some(arr_id), Some(u8_id)) = (
                        self.names.lookup_str(0, b"Array"),
                        self.names.lookup_str(0, b"UInt8"),
                    ) {
                        if self.families.contains(arr_id) && self.families.contains(u8_id) {
                            let u0 = self.levels.intern_list(&[LEVEL_ZERO]);
                            let arr_c = self.mk_const(arr_id, u0);
                            let u8_c = self.mk_const(u8_id, 0);
                            let expected = crate::kfast!(self, self.apply1(arr_c, u8_c));
                            let f0_ty = self.rec(ctor_infos[0].fields[0]).b;
                            if crate::kfast!(self, self.rigid(f0_ty, expected)) {
                                let sh = self.shared_mut();
                                sh.byte_array_ty = id;
                                sh.byte_array_seq = ind_seq;
                            }
                        }
                    }
                } else if self.names.lookup_str(0, b"String") == Some(id) {
                    let is_of_byte_array = self.names.lookup_str(id, b"ofByteArray")
                        == Some(ctor_ids[0])
                        && ctor_infos[0].fields.len() == 2
                        && self.byte_array_ty != 0
                        && {
                            let ba_c = self.mk_const(self.byte_array_ty, 0);
                            let f0_ty = self.rec(ctor_infos[0].fields[0]).b;
                            let f1_ty = self.rec(ctor_infos[0].fields[1]).b;
                            crate::kfast!(self, self.rigid(f0_ty, ba_c))
                                && crate::kfast!(self, self.is_prop(f1_ty))
                        };
                    let valid_string = if self.export_version >= (3, 2) {
                        is_of_byte_array
                    } else {
                        is_of_byte_array
                            || (self.names.lookup_str(id, b"mk") == Some(ctor_ids[0])
                                && ctor_infos[0].fields.len() == 1)
                    };
                    if valid_string {
                        let sh = self.shared_mut();
                        sh.string_ty = id;
                        sh.string_seq = ind_seq;
                    }
                }
            }
        }
        Ok(())
    }

    fn check_single_rec_field(
        &mut self,
        ty: ValId,
        id: u32,
        family_head: ValId,
        params: &[ValId],
        ni: usize,
        fresh: &mut u32,
    ) -> KResult<(Vec<ValId>, Vec<ValId>)> {
        let mut target = crate::kfast!(self, self.whnf(ty));
        let mut binders = Vec::new();
        while self.val_kind(target) == ValKind::Binder && self.rec(target).is_pi() {
            let dom = self.rec(target).b;
            if self.mentions(dom, id)? {
                return Err(Verdict::reject("negative inductive occurrence"));
            }
            let y = self.fresh_var(fresh, dom);
            binders.push(y);
            let next = crate::kfast!(self, self.enter_binder(target, y));
            target = crate::kfast!(self, self.whnf(next));
        }
        let ft = crate::kfast!(self, self.force(target));
        let hd = self.head_val(ft);
        let hr = self.rec(hd);
        if hr.kind() != ValKind::Const || hr.a != id {
            if hr.kind() == ValKind::Const && self.families.contains(hr.a) {
                return Err(Verdict::decline(
                    "nested recursive field in single inductive",
                ));
            }
            return Err(Verdict::reject("invalid non-positive inductive occurrence"));
        }
        let args = self.family_indices(target, family_head, params, ni)?;
        for &a in &args {
            if self.mentions(a, id)? {
                return Err(Verdict::reject("inductive occurs in recursive field index"));
            }
        }
        Ok((binders, args))
    }

    /// Complete mutual & nested inductive group verification!
    fn check_group_inductive(&mut self, d: &JsonVal, types: &[JsonVal]) -> KResult<()> {
        let mut ids = Vec::with_capacity(types.len());
        for t in types {
            let id = self.lookup_exp_name(t.req("name")?.as_u32()?)?;
            if id == 0 || ids.contains(&id) {
                return Err(Verdict::reject(
                    "invalid or duplicate mutual inductive name",
                ));
            }
            ids.push(id);
        }
        let first_t = &types[0];
        let np = first_t.req("numParams")?.as_u32()? as usize;
        let naux = first_t.req("numNested")?.as_u32()? as usize;
        let (first_id, first_decl, first_ps) = self.parse_ind_decl(first_t)?;
        crate::kfast!(self, self.sort_of(first_decl.ty, ENV_EMPTY, 0, true));
        let mut fresh = 0u32;
        let first_ty_val = crate::kfast!(self, self.eval(first_decl.ty, ENV_EMPTY, 0));
        let (outer_params, _) = self.telescope(first_ty_val, np, &mut fresh)?;
        let one = self.levels.mk_succ(LEVEL_ZERO);

        let mut sorts = Vec::with_capacity(types.len());
        let mut fam_indices: Vec<Vec<ValId>> = Vec::with_capacity(types.len() + naux);
        let mut families: Vec<ValId> = Vec::with_capacity(types.len() + naux);
        let mut ctor_lists: Vec<Vec<u32>> = Vec::with_capacity(types.len() + naux);
        let mut outer_decls = Vec::with_capacity(types.len());

        let first_us = self.param_levels(&first_ps);
        let first_us_id = self.levels.intern_list(&first_us);

        for (j, t) in types.iter().enumerate() {
            let all_arr = t.req("all")?.as_arr()?;
            if all_arr.len() != ids.len() {
                return Err(Verdict::reject("inconsistent mutual inductive 'all'"));
            }
            for (k, x) in all_arr.iter().enumerate() {
                if self.lookup_exp_name(x.as_u32()?)? != ids[k] {
                    return Err(Verdict::reject("inconsistent mutual inductive 'all'"));
                }
            }
            if t.req("numParams")?.as_u32()? as usize != np
                || t.req("numNested")?.as_u32()? as usize != naux
            {
                return Err(Verdict::reject(
                    "inconsistent mutual inductive params/nested",
                ));
            }
            let (fid, fd) = if j == 0 {
                (first_id, first_decl)
            } else {
                let (id_j, d_j, _) = self.parse_ind_decl(t)?;
                if d_j.params_id != first_decl.params_id {
                    return Err(Verdict::reject("inconsistent mutual universe params"));
                }
                crate::kfast!(self, self.sort_of(d_j.ty, ENV_EMPTY, 0, true));
                (id_j, d_j)
            };
            let fty = crate::kfast!(self, self.eval(fd.ty, ENV_EMPTY, 0));
            let idx_ty = self.open_params(fty, &outer_params)?;
            let ni = t.req("numIndices")?.as_u32()? as usize;
            let (vars, res) = self.telescope(idx_ty, ni, &mut fresh)?;
            let res_w = crate::kfast!(self, self.whnf(res));
            if self.val_kind(res_w) != ValKind::Sort {
                return Err(Verdict::reject("mutual inductive does not return Sort"));
            }
            sorts.push(self.rec(res_w).a);
            fam_indices.push(vars);
            let fc = self.mk_const(fid, first_us_id);
            let fapp = crate::kfast!(self, self.apply_slice(fc, &outer_params));
            families.push(fapp);
            outer_decls.push((fid, fd));
            let cl_arr = t.req("ctors")?.as_arr()?;
            let mut cl = Vec::with_capacity(cl_arr.len());
            for x in cl_arr {
                cl.push(self.lookup_exp_name(x.as_u32()?)?);
            }
            ctor_lists.push(cl);
        }

        let base_sort = sorts[0];
        for &s in &sorts[1..] {
            if !self.levels.ueq(s, base_sort) {
                return Err(Verdict::reject("mutual inductives must share universe"));
            }
        }
        let flagged = self.export_version >= (3, 2) || types[0].get("isImpredicative").is_some();
        let base_nonzero = self.levels.is_never_zero(base_sort);
        let sort_is_zero = self.levels.ueq(base_sort, LEVEL_ZERO);
        let mut is_impredicative = false;
        let mut has_large_elim_flag = false;
        let mut has_projs_flags = Vec::with_capacity(types.len());
        let mut has_eta_flags = Vec::with_capacity(types.len());
        if flagged {
            for (j, t) in types.iter().enumerate() {
                let imp = t.req("isImpredicative")?.as_bool()?;
                let k_f = t.req("isK")?.as_bool()?;
                let proj = t.req("hasProjections")?.as_bool()?;
                let eta = t.req("hasEta")?.as_bool()?;
                let le = t.req("hasLargeElim")?.as_bool()?;
                if k_f {
                    return Err(Verdict::reject(
                        "mutual or nested inductive cannot be marked isK",
                    ));
                }
                if j == 0 {
                    is_impredicative = imp;
                    has_large_elim_flag = le;
                } else {
                    if imp != is_impredicative {
                        return Err(Verdict::reject(
                            "mutual inductives must agree on isImpredicative",
                        ));
                    }
                    if le != has_large_elim_flag {
                        return Err(Verdict::reject(
                            "mutual inductives must agree on hasLargeElim",
                        ));
                    }
                }
                has_projs_flags.push(proj);
                has_eta_flags.push(eta);
            }
            if is_impredicative && !sort_is_zero {
                return Err(Verdict::reject(
                    "impredicative mutual/nested inductive must live in Prop",
                ));
            }
            if has_large_elim_flag {
                if is_impredicative {
                    return Err(Verdict::reject(
                        "impredicative mutual/nested inductive cannot have large elimination",
                    ));
                }
                if !base_nonzero {
                    return Err(Verdict::reject(
                        "mutual/nested inductive predicate cannot have large elimination",
                    ));
                }
            }
        }
        let prop_rec = if flagged {
            !has_large_elim_flag
        } else {
            !base_nonzero
        };
        let _ = one;

        for &(fid, fd) in &outer_decls {
            self.shared_mut().decls.insert(fid, fd);
            self.classify_and_set_sort_class(fid, fd.ty);
        }

        // Validate constructor metadata
        let ctors_json = d.req("ctors")?.as_arr()?;
        let mut ctor_meta_map: HashMap<u32, (Declaration, usize)> = HashMap::new();
        let mut offset = 0usize;
        for (j, &fid) in ids.iter().enumerate() {
            for (cidx, &cid) in ctor_lists[j].iter().enumerate() {
                if offset >= ctors_json.len() {
                    return Err(Verdict::reject("missing mutual/nested constructor"));
                }
                let cj = &ctors_json[offset];
                offset += 1;
                let (actual, cd, _) = self.parse_ind_decl(cj)?;
                if cd.params_id != first_decl.params_id
                    || self.lookup_exp_name(cj.req("induct")?.as_u32()?)? != fid
                    || cj.req("numParams")?.as_u32()? as usize != np
                    || cj.req("cidx")?.as_u32()? as usize != cidx
                    || actual != cid
                    || ctor_meta_map.contains_key(&cid)
                {
                    return Err(Verdict::reject(
                        "incorrect mutual/nested constructor metadata",
                    ));
                }
                crate::kfast!(self, self.sort_of(cd.ty, ENV_EMPTY, 0, true));
                let nf = cj.req("numFields")?.as_u32()? as usize;
                ctor_meta_map.insert(cid, (cd, nf));
            }
        }
        if offset != ctors_json.len() {
            return Err(Verdict::reject("extra mutual/nested constructor"));
        }

        // Discover nested container specializations and build minors!
        let outer_families = families.clone();
        let nouter = ids.len();
        let mut minors: Vec<Vec<RecMinor>> = Vec::new();
        let mut index = 0usize;
        while index < families.len() {
            let (head, fam_params) = self.spine_of(families[index]);
            let head_levels = self.rec(head).b;
            let cids = ctor_lists[index].clone();
            let mut group = Vec::with_capacity(cids.len());
            for cid in cids {
                let cd = if index < nouter {
                    ctor_meta_map[&cid].0
                } else {
                    *self
                        .decls
                        .get(cid)
                        .ok_or_else(|| Verdict::reject("missing nested container ctor"))?
                };
                let csub = self.levels.intern_sub(cd.params_id, head_levels);
                let mut cur = crate::kfast!(self, self.eval(cd.ty, ENV_EMPTY, csub));
                if index < nouter {
                    cur = self.open_params(cur, &outer_params)?;
                } else {
                    for &p in &fam_params {
                        let pi = crate::kfast!(self, self.expect_pi(cur));
                        cur = crate::kfast!(self, self.enter_binder(pi, p));
                    }
                }
                let ctor_c = self.mk_const(cid, head_levels);
                let ctor_applied = crate::kfast!(self, self.apply_slice(ctor_c, &fam_params));

                let mut fields = Vec::new();
                let mut recursive = Vec::new();
                let mut reflexive = false;
                while self.val_kind(cur) == ValKind::Binder && self.rec(cur).is_pi() {
                    let fty = self.rec(cur).b;
                    let x = self.fresh_var(&mut fresh, fty);
                    fields.push(x);
                    let check_field_univ = if flagged {
                        !is_impredicative
                    } else {
                        !sort_is_zero
                    };
                    if index < nouter && check_field_univ {
                        let flev = crate::kfast!(self, self.value_sort_level(fty));
                        if !self.levels.ule(flev, sorts[index]) {
                            return Err(Verdict::reject(
                                "nested constructor field universe too large",
                            ));
                        }
                    }
                    if self.mentions_any(fty, &ids)? {
                        if self.val_kind(fty) == ValKind::Binder && self.rec(fty).is_pi() {
                            reflexive = true;
                        }
                        let (binders, leaf) = self.nested_recursive_leaf(fty, &ids, &mut fresh)?;
                        if !binders.is_empty() {
                            reflexive = true;
                        }
                        let (target, rec_args) = self.nested_target(
                            leaf,
                            &ids,
                            &outer_params,
                            &outer_families,
                            naux,
                            base_sort,
                            flagged && is_impredicative,
                            &mut families,
                            &mut ctor_lists,
                            &mut fam_indices,
                            &mut fresh,
                        )?;
                        recursive.push(RecField {
                            target,
                            field: x,
                            binders,
                            indices: rec_args,
                        });
                    }
                    cur = crate::kfast!(self, self.enter_binder(cur, x));
                }
                let out_idx =
                    self.mutual_indices(cur, families[index], fam_indices[index].len(), &ids)?;
                if index < nouter && ctor_meta_map[&cid].1 != fields.len() {
                    return Err(Verdict::reject("incorrect nested field count"));
                }
                group.push(RecMinor {
                    ctor: ctor_applied,
                    ctor_params: fam_params.len() as u32,
                    fields,
                    indices: out_idx,
                    recursive,
                    reflexive,
                });
            }
            minors.push(group);
            index += 1;
        }

        let nm = families.len();
        if nm != nouter + naux || nm <= 1 {
            return Err(Verdict::reject("incorrect nested auxiliary count"));
        }
        let is_rec = minors
            .iter()
            .flat_map(|g| g.iter())
            .any(|m| !m.recursive.is_empty());
        let reflexive = minors.iter().flat_map(|g| g.iter()).any(|m| m.reflexive);
        for (j, t) in types.iter().enumerate() {
            if t.req("isRec")?.as_bool()? != is_rec {
                return Err(Verdict::reject("incorrect mutual/nested isRec flag"));
            }
            if flagged {
                if let Some(v) = t.get("isReflexive") {
                    if v.as_bool()? && !reflexive {
                        return Err(Verdict::reject("incorrect mutual/nested isReflexive flag"));
                    }
                }
                let proj = has_projs_flags[j];
                let eta = has_eta_flags[j];
                if eta && !proj {
                    return Err(Verdict::reject(
                        "mutual/nested type cannot have eta without projections",
                    ));
                }
                if proj
                    && (ctor_lists[j].len() != 1 || !fam_indices[j].is_empty() || is_impredicative)
                {
                    return Err(Verdict::reject(
                        "incorrect mutual/nested hasProjections flag",
                    ));
                }
                if eta && is_rec {
                    return Err(Verdict::reject(
                        "recursive mutual/nested type cannot have eta",
                    ));
                }
            } else if t.req("isReflexive")?.as_bool()? && !reflexive {
                return Err(Verdict::reject("incorrect mutual/nested isReflexive flag"));
            }
        }
        for (&cid, &(cd, _)) in &ctor_meta_map {
            self.shared_mut().decls.insert(cid, cd);
            self.classify_and_set_sort_class(cid, cd.ty);
        }

        // Recursor names & validation
        let mut rec_names = Vec::with_capacity(nm);
        for &fid in &ids {
            rec_names.push(self.names.lookup_str(fid, b"rec").unwrap_or(0));
        }
        for k in 1..=naux {
            let label = format!("rec_{k}");
            rec_names.push(
                self.names
                    .lookup_str(first_id, label.as_bytes())
                    .unwrap_or(0),
            );
        }
        for &rn in &rec_names {
            if rn != 0 && self.is_taken(rn) {
                return Err(Verdict::reject("nested recursor already declared"));
            }
        }
        let recs_json = d.req("recs")?.as_arr()?;
        if rec_names.contains(&0) || recs_json.len() != nm {
            return Err(Verdict::decline("incomplete nested recursor group"));
        }
        let mut recs_by_name: HashMap<u32, &JsonVal> = HashMap::new();
        for rj in recs_json {
            let rname = self.lookup_exp_name(rj.req("name")?.as_u32()?)?;
            recs_by_name.insert(rname, rj);
        }
        for &rn in &rec_names {
            if !recs_by_name.contains_key(&rn) {
                return Err(Verdict::reject("nested recursor names mismatch"));
            }
        }
        let total_minors: usize = minors.iter().map(|g| g.len()).sum();

        // Check each recursor's type
        let mut rec_decls = Vec::with_capacity(nm);
        for (i, &rid) in rec_names.iter().enumerate() {
            let rj = recs_by_name[&rid];
            let (_, rd, rps) = self.parse_ind_decl(rj)?;
            let valid_levels = if prop_rec {
                rd.params_id == first_decl.params_id
            } else {
                rps.len() == first_ps.len() + 1 && rps[1..] == first_ps[..]
            };
            let r_all = rj.req("all")?.as_arr()?;
            let all_ok = r_all.len() == ids.len()
                && r_all.iter().enumerate().all(|(k, x)| {
                    self.lookup_exp_name(x.as_u32().unwrap_or(u32::MAX)).ok() == Some(ids[k])
                });
            if !valid_levels
                || !all_ok
                || rj.req("numParams")?.as_u32()? as usize != np
                || rj.req("numIndices")?.as_u32()? as usize != fam_indices[i].len()
                || rj.req("numMotives")?.as_u32()? as usize != nm
                || rj.req("numMinors")?.as_u32()? as usize != total_minors
                || rj.req("k")?.as_bool()?
            {
                return Err(Verdict::reject("incorrect nested recursor metadata"));
            }
            crate::kfast!(self, self.sort_of(rd.ty, ENV_EMPTY, 0, true));
            let rty = crate::kfast!(self, self.eval(rd.ty, ENV_EMPTY, 0));
            let mut cursor = self.open_params(rty, &outer_params)?;
            let (motives, next_cur) = self.telescope(cursor, nm, &mut fresh)?;
            cursor = next_cur;
            let target_sort = if prop_rec {
                self.mk_sort(LEVEL_ZERO)
            } else {
                let u0 = self.levels.mk_param(rps[0]);
                self.mk_sort(u0)
            };
            for j in 0..nm {
                let fam_at = crate::kfast!(self, self.apply_slice(families[j], &fam_indices[j]));
                let x = self.fresh_var(&mut fresh, fam_at);
                let m_dom = self.rec(motives[j]).b;
                let mb = self.open_params(m_dom, &fam_indices[j])?;
                let mr = self.peel_binder(mb, x, true)?;
                if !crate::kfast!(self, self.rigid(mr, target_sort)) {
                    return Err(Verdict::reject("nested motive sort mismatch"));
                }
            }
            let (ms, next_cur) = self.telescope(cursor, total_minors, &mut fresh)?;
            cursor = next_cur;
            let mut mi = 0usize;
            for (j, group) in minors.iter().enumerate() {
                for spec in group {
                    let mut m = self.open_params(self.rec(ms[mi]).b, &spec.fields)?;
                    mi += 1;
                    for rf in &spec.recursive {
                        let ih_pi = crate::kfast!(self, self.expect_pi(m));
                        let ih_dom = self.rec(ih_pi).b;
                        let ih = self.fresh_var(&mut fresh, ih_dom);
                        let ih_target = self.open_params(ih_dom, &rf.binders)?;
                        let mot_at =
                            crate::kfast!(self, self.apply_slice(motives[rf.target], &rf.indices));
                        let f_at = crate::kfast!(self, self.apply_slice(rf.field, &rf.binders));
                        let exp_ih = crate::kfast!(self, self.apply1(mot_at, f_at));
                        if !crate::kfast!(self, self.rigid_no_proof_irrel(ih_target, exp_ih)) {
                            return Err(Verdict::reject("incorrect nested induction hypothesis"));
                        }
                        m = crate::kfast!(self, self.enter_binder(ih_pi, ih));
                    }
                    let mot_res = crate::kfast!(self, self.apply_slice(motives[j], &spec.indices));
                    let ctor_app = crate::kfast!(self, self.apply_slice(spec.ctor, &spec.fields));
                    let exp_m = crate::kfast!(self, self.apply1(mot_res, ctor_app));
                    if !crate::kfast!(self, self.rigid_no_proof_irrel(m, exp_m)) {
                        return Err(Verdict::reject("incorrect nested minor premise"));
                    }
                }
            }
            let fam_i_at = crate::kfast!(self, self.apply_slice(families[i], &fam_indices[i]));
            let major = self.fresh_var(&mut fresh, fam_i_at);
            let res_b = self.open_params(cursor, &fam_indices[i])?;
            let res_f = self.peel_binder(res_b, major, true)?;
            let mot_i = crate::kfast!(self, self.apply_slice(motives[i], &fam_indices[i]));
            let exp_res = crate::kfast!(self, self.apply1(mot_i, major));
            if !crate::kfast!(self, self.rigid_no_proof_irrel(res_f, exp_res)) {
                return Err(Verdict::reject("incorrect nested recursor result"));
            }
            self.shared_mut().decls.insert(rid, rd);
            self.classify_and_set_sort_class(rid, rd.ty);
            rec_decls.push((rid, rd, rps));
        }

        // Check computation rules for all recursors
        for (i, &(rid, rd, ref rps)) in rec_decls.iter().enumerate() {
            let rj = recs_by_name[&rid];
            let rules_json = rj.req("rules")?.as_arr()?;
            let rules_out = if flagged && !has_large_elim_flag {
                if !rules_json.is_empty() {
                    return Err(Verdict::reject(
                        "nested recursor without large elimination must have empty rules",
                    ));
                }
                Vec::new()
            } else {
                self.enter_params(rps);
                let rus = self.param_levels(rps);
                let rus_id = self.levels.intern_list(&rus);
                let rty = crate::kfast!(self, self.eval(rd.ty, ENV_EMPTY, 0));
                let c1 = self.open_params(rty, &outer_params)?;
                let (rest, _) = self.telescope(c1, nm + total_minors, &mut fresh)?;
                let mut prefix = Vec::with_capacity(np + rest.len());
                prefix.extend_from_slice(&outer_params);
                prefix.extend_from_slice(&rest);
                let mut rec_vals = Vec::with_capacity(nm);
                for &rn in &rec_names {
                    let rc = self.mk_const(rn, rus_id);
                    rec_vals.push(crate::kfast!(self, self.apply_slice(rc, &prefix)));
                }
                let minor_offset = np + nm + minors[..i].iter().map(|g| g.len()).sum::<usize>();
                if rules_json.len() != ctor_lists[i].len() {
                    return Err(Verdict::reject("nested computation rule count mismatch"));
                }
                let mut rules_out = Vec::with_capacity(rules_json.len());
                let mut seen = HashSet::new();
                for rule in rules_json {
                    let cid = self.lookup_exp_name(rule.req("ctor")?.as_u32()?)?;
                    if !seen.insert(cid) {
                        return Err(Verdict::reject("duplicate nested rule"));
                    }
                    let Some(j) = ctor_lists[i].iter().position(|&c| c == cid) else {
                        return Err(Verdict::reject("invalid nested rule constructor"));
                    };
                    let spec = &minors[i][j];
                    let nf = rule.req("nfields")?.as_u32()? as usize;
                    if nf != spec.fields.len() {
                        return Err(Verdict::reject("incorrect nested rule nfields"));
                    }
                    let rhs = self.lookup_exp_term(rule.req("rhs")?.as_u32()?)?;
                    crate::kfast!(self, self.infer(rhs, ENV_EMPTY, 0, true));
                    let mut body = crate::kfast!(self, self.eval(rhs, ENV_EMPTY, 0));
                    for &x in &prefix {
                        body = self.peel_binder(body, x, false)?;
                    }
                    for &x in &spec.fields {
                        body = self.peel_binder(body, x, false)?;
                    }
                    let (bh, bargs) = self.spine_of(body);
                    if !crate::kfast!(self, self.rigid_no_proof_irrel(bh, prefix[minor_offset + j]))
                        || bargs.len() != nf + spec.recursive.len()
                    {
                        return Err(Verdict::reject("incorrect nested computation rule body"));
                    }
                    for (a, &f) in bargs[..nf].iter().zip(spec.fields.iter()) {
                        if !crate::kfast!(self, self.rigid_no_proof_irrel(*a, f)) {
                            return Err(Verdict::reject("incorrect nested rule field arg"));
                        }
                    }
                    for (rf, &hyp_arg) in spec.recursive.iter().zip(bargs[nf..].iter()) {
                        let mut hyp = hyp_arg;
                        for &y in &rf.binders {
                            hyp = self.peel_binder(hyp, y, false)?;
                        }
                        let rv_at =
                            crate::kfast!(self, self.apply_slice(rec_vals[rf.target], &rf.indices));
                        let f_at = crate::kfast!(self, self.apply_slice(rf.field, &rf.binders));
                        let expected_call = crate::kfast!(self, self.apply1(rv_at, f_at));
                        if !crate::kfast!(self, self.rigid_no_proof_irrel(hyp, expected_call)) {
                            return Err(Verdict::reject("incorrect nested recursive call"));
                        }
                    }
                    let direct = spec
                        .recursive
                        .iter()
                        .map(|rf| {
                            if !rf.binders.is_empty() || !rf.indices.is_empty() {
                                return None;
                            }
                            let fi = spec.fields.iter().position(|&f| f == rf.field)?;
                            let target_rec = *rec_names.get(rf.target)?;
                            Some((fi as u32, target_rec))
                        })
                        .collect::<Option<Vec<(u32, u32)>>>();
                    rules_out.push(ComputationRule {
                        ctor_id: cid,
                        nfields: nf as u32,
                        rhs,
                        ctor_params: spec.ctor_params,
                        minor: (minor_offset + j) as u32,
                        direct_rec_fields: direct,
                    });
                }
                rules_out
            };
            self.shared_mut().recursors.insert(
                rid,
                RecInfo {
                    nparams: np as u32,
                    nmotives: nm as u32,
                    nindices: fam_indices[i].len() as u32,
                    nminors: total_minors as u32,
                    k: false,
                    has_large_elim: !flagged || has_large_elim_flag,
                    major_family: if i < ids.len() { ids[i] } else { 0 },
                    rules: rules_out,
                },
            );
            self.set_head_class(rid, crate::env::HC_REC);
        }

        // Install outer families, constructors, and structures
        let _ind_seq = self.alloc_seq();
        {
            let sh = self.shared_mut();
            for (i, &fid) in ids.iter().enumerate() {
                let ctors = &ctor_lists[i];
                let ni = fam_indices[i].len() as u32;
                sh.families.insert(
                    fid,
                    FamilyMeta {
                        nparams: np as u32,
                        nindices: ni,
                        ctors: ctors.clone(),
                        all: ids.clone(),
                    },
                );
                for (&cid, spec) in ctors.iter().zip(minors[i].iter()) {
                    sh.constructors.insert(
                        cid,
                        CtorMeta {
                            family: fid,
                            nparams: np as u32,
                            nfields: spec.fields.len() as u32,
                            non_prop: base_nonzero,
                        },
                    );
                }
                if ctors.len() == 1 {
                    sh.structures.insert(
                        fid,
                        StructInfo {
                            ctor: ctors[0],
                            nparams: np as u32,
                            nindices: ni,
                            nfields: minors[i][0].fields.len() as u32,
                            indexed: ni != 0,
                            recursive: is_rec,
                            proof_eta: if flagged { has_eta_flags[i] } else { false },
                            has_projections: if flagged { has_projs_flags[i] } else { true },
                            has_eta: if flagged {
                                has_eta_flags[i]
                            } else {
                                !is_rec && ni == 0
                            },
                            flagged,
                        },
                    );
                }
            }
        }
        Ok(())
    }

    fn nested_head(&mut self, ty: ValId, ids: &[u32]) -> KResult<bool> {
        let ft = crate::kfast!(self, self.force(ty));
        let hd = self.head_val(ft);
        let hr = self.rec(hd);
        Ok(hr.kind() == ValKind::Const && (ids.contains(&hr.a) || self.families.contains(hr.a)))
    }

    fn nested_recursive_leaf(
        &mut self,
        mut ty: ValId,
        ids: &[u32],
        fresh: &mut u32,
    ) -> KResult<(Vec<ValId>, ValId)> {
        let mut binders = Vec::new();
        loop {
            if self.val_kind(ty) == ValKind::Binder && self.rec(ty).is_pi() {
                let dom = self.rec(ty).b;
                if self.mentions_any(dom, ids)? {
                    return Err(Verdict::reject("negative nested inductive occurrence"));
                }
                let y = self.fresh_var(fresh, dom);
                binders.push(y);
                ty = crate::kfast!(self, self.enter_binder(ty, y));
            } else if self.nested_head(ty, ids)? {
                return Ok((binders, ty));
            } else {
                ty = crate::kfast!(self, self.whnf(ty));
                if !((self.val_kind(ty) == ValKind::Binder && self.rec(ty).is_pi())
                    || self.nested_head(ty, ids)?)
                {
                    return Err(Verdict::reject(
                        "invalid occurrence of mutual/nested inductive",
                    ));
                }
            }
        }
    }

    fn mutual_indices(
        &mut self,
        result: ValId,
        family: ValId,
        ni: usize,
        ids: &[u32],
    ) -> KResult<Vec<ValId>> {
        let (head, params) = self.spine_of(family);
        let args = self.family_indices(result, head, &params, ni)?;
        for &a in &args {
            if self.mentions_any(a, ids)? {
                return Err(Verdict::reject("mutual inductive occurrence in index"));
            }
        }
        Ok(args)
    }

    #[allow(clippy::too_many_arguments)]
    fn nested_target(
        &mut self,
        ty: ValId,
        ids: &[u32],
        outer_params: &[ValId],
        outer_families: &[ValId],
        naux: usize,
        base_sort: u32,
        forbid_proj_container: bool,
        families: &mut Vec<ValId>,
        ctor_lists: &mut Vec<Vec<u32>>,
        fam_indices: &mut Vec<Vec<ValId>>,
        fresh: &mut u32,
    ) -> KResult<(usize, Vec<ValId>)> {
        let (hd, args) = self.spine_of(ty);
        let hr = self.rec(hd);
        if hr.kind() == ValKind::Const {
            if let Some(pos) = ids.iter().position(|&id| id == hr.a) {
                let idxs = self.mutual_indices(ty, families[pos], fam_indices[pos].len(), ids)?;
                return Ok((pos, idxs));
            }
        }
        // Nested container specialization
        let container_name = hr.a;
        let (c_np, c_ni, c_all) = {
            let fm = self
                .families
                .get(container_name)
                .ok_or_else(|| Verdict::reject("unknown nested container"))?;
            (fm.nparams as usize, fm.nindices as usize, fm.all.clone())
        };
        if args.len() != c_np + c_ni {
            return Err(Verdict::decline("partially applied nested container"));
        }
        let idx_args = args[c_np..].to_vec();
        for &a in &idx_args {
            if self.mentions_any(a, ids)? {
                return Err(Verdict::reject(
                    "nested inductive occurs in container index",
                ));
            }
        }
        let c_params = &args[..c_np];
        let key = crate::kfast!(self, self.apply_slice(hd, c_params));
        for (idx, &f) in families.iter().enumerate() {
            if crate::kfast!(self, self.rigid(key, f)) {
                return Ok((idx, idx_args));
            }
        }
        // Validate container parameters only depend on outer_params & uniform occurrences
        for &p in c_params {
            if !self.container_param_ok(p, outer_params, outer_families, ids)? {
                return Err(Verdict::decline("open nested container parameter"));
            }
        }
        // Lean adds an auxiliary type for every member of the container's mutual block in block order.
        let mut target = None;
        for &member_id in &c_all {
            if forbid_proj_container
                && self
                    .structures
                    .get(member_id)
                    .is_some_and(|st| st.has_projections)
            {
                return Err(Verdict::reject(
                    "impredicative nested inductive cannot nest through container with projections",
                ));
            }
            let (m_ni, m_ctors) = {
                let fm = self
                    .families
                    .get(member_id)
                    .ok_or_else(|| Verdict::reject("unknown nested container mutual member"))?;
                (fm.nindices as usize, fm.ctors.clone())
            };
            let m_decl = *self
                .decls
                .get(member_id)
                .ok_or_else(|| Verdict::reject("missing container declaration"))?;
            let m_sub = self.levels.intern_sub(m_decl.params_id, hr.b);
            let mut cur = crate::kfast!(self, self.eval(m_decl.ty, ENV_EMPTY, m_sub));
            for &p in c_params {
                let pi = crate::kfast!(self, self.expect_pi(cur));
                cur = crate::kfast!(self, self.enter_binder(pi, p));
            }
            let (m_idx_vars, aux_res) = self.telescope(cur, m_ni, fresh)?;
            for &iv in &m_idx_vars {
                let iv_ty = self.rec(iv).b;
                if self.mentions_any(iv_ty, ids)? {
                    return Err(Verdict::reject(
                        "nested auxiliary index type mentions inductive being declared",
                    ));
                }
            }
            let aux_res_w = crate::kfast!(self, self.whnf(aux_res));
            if self.val_kind(aux_res_w) != ValKind::Sort
                || !self.levels.ueq(self.rec(aux_res_w).a, base_sort)
            {
                return Err(Verdict::reject("nested container universe mismatch"));
            }
            let m_hd = self.mk_const(member_id, hr.b);
            let m_key = crate::kfast!(self, self.apply_slice(m_hd, c_params));
            if member_id == container_name {
                target = Some(families.len());
            }
            families.push(m_key);
            ctor_lists.push(m_ctors);
            fam_indices.push(m_idx_vars);
        }
        if families.len() > ids.len() + naux {
            return Err(Verdict::reject("too few nested auxiliaries declared"));
        }
        let target =
            target.ok_or_else(|| Verdict::reject("nested container not in mutual block"))?;
        Ok((target, idx_args))
    }

    fn container_param_ok(
        &mut self,
        v: ValId,
        allowed: &[ValId],
        outer_families: &[ValId],
        ids: &[u32],
    ) -> KResult<bool> {
        let v = crate::kfast!(self, self.force(v));
        let hd = self.head_val(v);
        let hr = self.rec(hd);
        if hr.kind() == ValKind::Const {
            if let Some(pos) = ids.iter().position(|&id| id == hr.a) {
                return self.uniform_occurrence(
                    v,
                    outer_families[pos],
                    allowed,
                    outer_families,
                    ids,
                );
            }
        }
        let r = self.rec(v);
        match r.kind() {
            ValKind::Var => Ok(allowed.contains(&v)),
            ValKind::Binder => {
                let dom = crate::kfast!(self, self.binder_dom(v));
                if self.mentions_any(dom, ids)? {
                    return Ok(false);
                }
                if !self.container_param_ok(dom, allowed, outer_families, ids)? {
                    return Ok(false);
                }
                let x = self.mk_var(allowed.len() as u32 + 100_000, dom);
                let mut ext = allowed.to_vec();
                ext.push(x);
                let body = crate::kfast!(self, self.enter_binder(v, x));
                self.container_param_ok(body, &ext, outer_families, ids)
            }
            ValKind::App => {
                if !self.container_param_ok(r.a, allowed, outer_families, ids)? {
                    return Ok(false);
                }
                let args = self.store.app_args(v).to_vec();
                for a in args {
                    if !self.container_param_ok(a, allowed, outer_families, ids)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            ValKind::Sort
            | ValKind::Const
            | ValKind::Nat
            | ValKind::BigNat
            | ValKind::Str
            | ValKind::ByteArray => Ok(true),
            _ => Ok(false),
        }
    }

    fn uniform_occurrence(
        &mut self,
        v: ValId,
        family: ValId,
        allowed: &[ValId],
        outer_families: &[ValId],
        ids: &[u32],
    ) -> KResult<bool> {
        if crate::kfast!(self, self.rigid(v, family)) {
            return Ok(true);
        }
        let (fhead, fparams) = self.spine_of(family);
        let (vhead, vargs) = self.spine_of(v);
        if !crate::kfast!(self, self.rigid(vhead, fhead)) || vargs.len() < fparams.len() {
            return Ok(false);
        }
        for (&a, &b) in vargs.iter().zip(fparams.iter()) {
            if !crate::kfast!(self, self.rigid(a, b)) {
                return Err(Verdict::reject("nonuniform inductive parameter"));
            }
        }
        for &idx_arg in &vargs[fparams.len()..] {
            if self.mentions_any(idx_arg, ids)? {
                return Err(Verdict::reject("inductive occurs in nested index argument"));
            }
            if !self.container_param_ok(idx_arg, allowed, outer_families, ids)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
