//! Bidirectional type inference and checking over `lean4export` AST nodes.
//!
//! Architectural inspirations: `Lean.jl` (`uses >= 2` shared partial-application stopping,
//! agreeing-environment `infer_agrees` caching, first-use `Pi`-spine fusion, direct redex checking)
//! and `Pestka`/`Gruszka` (skipping unused binder arguments). See `ACKNOWLEDGMENTS.md`.

use crate::alpha::{ALPHA_CHECK, ALPHA_INFER};
use crate::ast::{Node, TermTag};
use crate::env::{pack_u64, Kernel};
use crate::error::{unlikely, FResult};
use crate::level::LEVEL_ZERO;
use crate::tables::{mix_key, mix_key96};
use crate::value::{EnvId, ValId, ValKind, ENV_EMPTY, VAL_NONE, VAL_UNUSED};

impl Kernel {
    #[inline(always)]
    fn infer_sub(&self, n: Node, sub: u32, check: bool) -> u32 {
        if !n.is_level_dep() {
            0
        } else if check {
            // Checked results depend on the declared universe parameters of the current declaration!
            self.cur_params_id
        } else {
            sub
        }
    }

    /// Infer the type of expression `id` in `env` under `sub`.
    /// When `check == true`, also verify all subterms and universe parameters!
    #[inline(always)]
    pub fn infer(&mut self, id: u32, env: EnvId, sub: u32, check: bool) -> FResult<ValId> {
        let n = self.node(id);
        self.infer_with_node(id, n, env, sub, check)
    }

    #[inline(always)]
    pub fn infer_with_node(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        check: bool,
    ) -> FResult<ValId> {
        if n.tag == TermTag::Bound {
            let v = self.env_get(env, n.a)?;
            return self.bound_type(v);
        }
        if n.tag == TermTag::Const && !n.is_level_dep() && !self.nomemo {
            let key = pack_u64(id, 0);
            let h = mix_key(key);
            let c = self.tables.heads.get(key, h) as ValId;
            if c != VAL_NONE {
                let ty = self.store.get_ty(c);
                if ty != VAL_NONE {
                    return Ok(ty);
                }
            }
            return self.infer_const_mono(n, key, h);
        }
        if n.tag == TermTag::App && !n.is_closed() {
            return self.infer_open_app(id, n, env, sub, check);
        }
        let s = self.infer_sub(n, sub, check);
        let cache_env = if n.is_closed() {
            ENV_EMPTY
        } else {
            if unlikely(env == ENV_EMPTY) {
                return Err(self.err_free_bvar());
            }
            env
        };
        let k0 = pack_u64(id, s);
        let h = mix_key96(k0, cache_env);
        let known = if check {
            self.tables.checked.get(k0, cache_env, h)
        } else {
            self.tables.inferred.get(k0, cache_env, h)
        };
        if known != VAL_NONE {
            return Ok(known);
        }
        self.infer_miss(id, n, cache_env, sub, check, k0, h)
    }

    #[inline(always)]
    fn bound_type(&mut self, v: ValId) -> FResult<ValId> {
        let r = self.rec(v);
        if r.kind() == ValKind::Var {
            Ok(r.b)
        } else {
            self.value_type(v)
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_miss(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        check: bool,
        k0: u64,
        h: u64,
    ) -> FResult<ValId> {
        if unlikely(self.is_stack_at_limit()) {
            return self.infer_miss_stack_low(id, n, env, sub, check, k0, h);
        }
        if !check && (!n.is_level_dep() || sub == 0) {
            // Reuse checked type if already checked under identity substitution!
            let cs = self.infer_sub(n, 0, true);
            let ck0 = pack_u64(id, cs);
            let ch = mix_key96(ck0, env);
            let known = self.tables.checked.get(ck0, env, ch);
            if known != VAL_NONE {
                return Ok(known);
            }
        }
        if unlikely(self.alpha_on && self.probe_fuel < 0) && !n.is_closed() {
            let mode = if check { ALPHA_CHECK } else { ALPHA_INFER };
            let s = self.infer_sub(n, sub, check);
            if let Some((handle, known)) = self.alpha_lookup(id, env, s, mode)? {
                if known != VAL_NONE {
                    return Ok(known);
                }
                let ty = match self.infer_node(id, n, env, sub, check) {
                    Ok(t) => {
                        self.alpha_insert(handle, t);
                        t
                    }
                    Err(e) => {
                        self.alpha_abort(handle);
                        return Err(e);
                    }
                };
                if check {
                    self.tables.checked.put(k0, env, h, ty);
                } else {
                    self.tables.inferred.put(k0, env, h, ty);
                }
                return Ok(ty);
            }
        }
        let ty = self.infer_node(id, n, env, sub, check)?;
        if check {
            self.tables.checked.put(k0, env, h, ty);
        } else {
            self.tables.inferred.put(k0, env, h, ty);
        }
        Ok(ty)
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_miss_stack_low(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        check: bool,
        k0: u64,
        h: u64,
    ) -> FResult<ValId> {
        if check
            && !self.stack_fallback
            && n.tag == TermTag::App
            && self.is_infer_unary_const_chain_start(id)
        {
            let saved_limit = self.stack_limit;
            self.stack_fallback = true;
            self.stack_limit = saved_limit.saturating_sub(128 * 1024);
            let res = self.infer_unary_const_chain(id, env, sub);
            self.stack_limit = saved_limit;
            self.stack_fallback = false;
            let ty = res?;
            self.tables.checked.put(k0, env, h, ty);
            return Ok(ty);
        }
        self.stack_limit_hit()?;
        unreachable!()
    }

    /// Infer an open App using 2-way `infer_agrees` ScopeWindow with bitmask agreement!
    #[inline(always)]
    fn infer_open_app(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        check: bool,
    ) -> FResult<ValId> {
        if unlikely(env == ENV_EMPTY) {
            return Err(self.err_free_bvar());
        }
        let s = self.infer_sub(n, sub, check);
        let key = pack_u64(id, s | ((check as u32) << 31));
        let h = mix_key(key);
        let last = self.tables.infer_agrees.get(key, h);
        if last != 0 {
            let prev = (last >> 32) as EnvId;
            if prev == env {
                return Ok(last as ValId);
            }
            let ok = if n.support_sat <= 64 {
                self.agree(prev, env, self.fact_mask(id))
            } else {
                self.deep_agree(prev, env, id)
            };
            if ok {
                return Ok(last as ValId);
            }
        }
        self.infer_open_app_miss(id, env, sub, check, s, key, h)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_open_app_miss(
        &mut self,
        id: u32,
        env: EnvId,
        sub: u32,
        check: bool,
        s: u32,
        key: u64,
        h: u64,
    ) -> FResult<ValId> {
        if unlikely(self.is_stack_at_limit()) {
            return self.infer_open_app_stack_low(id, env, sub, check, key, h);
        }
        if unlikely(self.alpha_on && self.probe_fuel < 0) {
            let mode = if check { ALPHA_CHECK } else { ALPHA_INFER };
            if let Some((handle, known)) = self.alpha_lookup(id, env, s, mode)? {
                if known != VAL_NONE {
                    self.tables.infer_agrees.put(key, h, pack_u64(env, known));
                    return Ok(known);
                }
                let ty = match self.infer_spine(id, env, sub, check) {
                    Ok(t) => {
                        self.alpha_insert(handle, t);
                        t
                    }
                    Err(e) => {
                        self.alpha_abort(handle);
                        return Err(e);
                    }
                };
                self.tables.infer_agrees.put(key, h, pack_u64(env, ty));
                return Ok(ty);
            }
        }
        let ty = self.infer_spine(id, env, sub, check)?;
        self.tables.infer_agrees.put(key, h, pack_u64(env, ty));
        Ok(ty)
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_open_app_stack_low(
        &mut self,
        id: u32,
        env: EnvId,
        sub: u32,
        check: bool,
        key: u64,
        h: u64,
    ) -> FResult<ValId> {
        if check && !self.stack_fallback && self.is_infer_unary_const_chain_start(id) {
            let saved_limit = self.stack_limit;
            self.stack_fallback = true;
            self.stack_limit = saved_limit.saturating_sub(128 * 1024);
            let res = self.infer_unary_const_chain(id, env, sub);
            self.stack_limit = saved_limit;
            self.stack_fallback = false;
            let ty = res?;
            self.tables.infer_agrees.put(key, h, pack_u64(env, ty));
            return Ok(ty);
        }
        self.stack_limit_hit()?;
        unreachable!()
    }

    fn infer_node(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        check: bool,
    ) -> FResult<ValId> {
        self.tick()?;
        match n.tag {
            TermTag::App => self.infer_spine(id, env, sub, check),
            TermTag::Const => self.infer_const(n, sub, check),
            TermTag::Sort => {
                if check && n.is_level_dep() && !self.levels.check_params(n.a, &self.cur_params) {
                    return Err(self.reject("undeclared universe parameter in Sort"));
                }
                let l = self.levels.inst_level(n.a, sub);
                let succ = self.levels.mk_succ(l);
                Ok(self.mk_sort(succ))
            }
            TermTag::Lam => self.infer_lam(id, n, env, sub, check),
            TermTag::Pi => self.infer_pi(n, env, sub, check),
            TermTag::Let => self.infer_let(n, env, sub, check),
            TermTag::Proj => self.infer_proj(n, env, sub, check),
            TermTag::NatLit => {
                if unlikely(self.nat_ty == 0 || self.nat_seq >= self.cur_seq) {
                    return Err(self.reject("Nat literal before Nat declaration"));
                }
                if check {
                    let s = self.literals[n.a as usize].as_bytes();
                    if unlikely(s.is_empty() || !s.iter().all(|b| b.is_ascii_digit())) {
                        return Err(self.reject("invalid Nat literal"));
                    }
                }
                Ok(self.mk_const(self.nat_ty, 0))
            }
            TermTag::StrLit => {
                let sid = if self.export_version >= (3, 2) {
                    match self.ensure_string_type_320() {
                        Ok(id) => id,
                        Err(v) => return Err(self.fail(v)),
                    }
                } else {
                    match self.ensure_string_ops() {
                        Ok(ops) => ops[0],
                        Err(v) => return Err(self.fail(v)),
                    }
                };
                Ok(self.mk_const(sid, 0))
            }
            TermTag::ByteArrayLit => {
                let bid = match self.ensure_byte_array_type() {
                    Ok(id) => id,
                    Err(v) => return Err(self.fail(v)),
                };
                Ok(self.mk_const(bid, 0))
            }
            TermTag::Annot => {
                let mut cur_id = n.a;
                let mut cur_n = self.node(cur_id);
                while cur_n.tag == TermTag::Annot {
                    cur_id = cur_n.a;
                    cur_n = self.node(cur_id);
                }
                self.infer_with_node(cur_id, cur_n, env, sub, check)
            }
            TermTag::Bound => {
                let v = self.env_get(env, n.a)?;
                self.bound_type(v)
            }
        }
    }

    #[inline(never)]
    fn infer_const_mono(&mut self, n: Node, key: u64, h: u64) -> FResult<ValId> {
        let Some(d) = self.get_decl(n.a) else {
            if self.unsafe_names.contains(&n.a) {
                return Err(self.reject("safe declaration uses unsafe constant"));
            }
            let name = self.names.format_name(n.a);
            return Err(self.reject(format!("undeclared constant {name}")));
        };
        let expected_n = self.levels.list_slice(d.params_id).len();
        let got_n = self.levels.list_slice(n.b).len();
        if unlikely(expected_n != got_n) {
            return Err(self.reject("constant universe parameter count mismatch"));
        }
        let c = self.mk_const(n.a, n.b);
        self.tables.heads.put(key, h, c as u64);
        let known = self.store.get_ty(c);
        if known != VAL_NONE {
            return Ok(known);
        }
        let csub = self.levels.intern_sub(d.params_id, n.b);
        let ty = self.eval(d.ty, ENV_EMPTY, csub)?;
        self.store.set_ty(c, ty);
        Ok(ty)
    }

    fn infer_const(&mut self, n: Node, sub: u32, check: bool) -> FResult<ValId> {
        let Some(d) = self.get_decl(n.a) else {
            if self.unsafe_names.contains(&n.a) {
                return Err(self.reject("safe declaration uses unsafe constant"));
            }
            let name = self.names.format_name(n.a);
            return Err(self.reject(format!("undeclared constant {name}")));
        };
        let expected_n = self.levels.list_slice(d.params_id).len();
        let got_n = self.levels.list_slice(n.b).len();
        if unlikely(expected_n != got_n) {
            return Err(self.reject("constant universe parameter count mismatch"));
        }
        if check && n.is_level_dep() && !self.levels.list_check_params(n.b, &self.cur_params) {
            return Err(self.reject("undeclared universe parameter in Const"));
        }
        let ls = self.levels.inst_list(n.b, sub);
        let c = self.mk_const(n.a, ls);
        let known = self.store.get_ty(c);
        if known != VAL_NONE {
            return Ok(known);
        }
        let csub = self.levels.intern_sub(d.params_id, ls);
        let ty = self.eval(d.ty, ENV_EMPTY, csub)?;
        if !self.nomemo {
            self.store.set_ty(c, ty);
        }
        Ok(ty)
    }

    fn infer_lam(&mut self, id: u32, n: Node, env: EnvId, sub: u32, check: bool) -> FResult<ValId> {
        if check {
            self.sort_of(n.a, env, sub, true)?;
        }
        let dom = self.eval(n.a, env, sub)?;
        if check {
            let reads = self.node(n.b).reads_zero();
            let saved_depth = self.depth;
            let x = if reads {
                self.enter_binder_local(dom)
            } else {
                self.enter_unused_binder();
                VAL_UNUSED
            };
            let next_env = self.push_env(env, x);
            let res = self.infer(n.b, next_env, sub, true);
            self.restore_depth(saved_depth);
            res?;
        }
        let body_env = if self.node(n.b).support_sat <= 1 {
            ENV_EMPTY
        } else {
            self.trim_env(env, id)?
        };
        self.mk_binder(true, true, n.b, dom, body_env, sub)
    }

    fn infer_pi(&mut self, n: Node, env: EnvId, sub: u32, check: bool) -> FResult<ValId> {
        let u1 = self.sort_of(n.a, env, sub, check)?;
        let reads = self.node(n.b).reads_zero();
        let saved_depth = self.depth;
        let x = if reads {
            let dom = self.eval(n.a, env, sub)?;
            self.enter_binder_local(dom)
        } else {
            self.enter_unused_binder();
            VAL_UNUSED
        };
        let next_env = self.push_env(env, x);
        let u2_res = self.sort_of(n.b, next_env, sub, check);
        self.restore_depth(saved_depth);
        let u2 = u2_res?;
        let imax = self.levels.mk_imax(u1, u2);
        Ok(self.mk_sort(imax))
    }

    fn infer_let(&mut self, n: Node, env: EnvId, sub: u32, check: bool) -> FResult<ValId> {
        let mut cur_n = n;
        let mut cur_env = env;
        loop {
            if check {
                self.sort_of(cur_n.a, cur_env, sub, true)?;
                let expected = self.eval(cur_n.a, cur_env, sub)?;
                let bn = self.node(cur_n.b);
                let handled = if bn.tag == TermTag::Lam {
                    let er = self.rec(expected);
                    if er.kind() == ValKind::Binder && er.is_pi() {
                        if unlikely(!self.check_lambda(cur_n.b, cur_env, sub, expected)?) {
                            return Err(self.reject("let value type mismatch"));
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };
                if !handled {
                    let actual = self.infer_with_node(cur_n.b, bn, cur_env, sub, true)?;
                    if unlikely(!self.def_eq(actual, expected)?) {
                        return Err(self.reject("let value type mismatch"));
                    }
                }
            }
            let val = if self.node(cur_n.c).reads_zero() {
                self.eval(cur_n.b, cur_env, sub)?
            } else {
                VAL_UNUSED
            };
            cur_env = self.push_env(cur_env, val);
            let next_id = cur_n.c;
            let next_n = self.node(next_id);
            if next_n.tag != TermTag::Let {
                return self.infer_with_node(next_id, next_n, cur_env, sub, check);
            }
            self.tick()?;
            cur_n = next_n;
        }
    }

    fn infer_proj(&mut self, n: Node, env: EnvId, sub: u32, check: bool) -> FResult<ValId> {
        if self.node(n.c).tag != TermTag::Proj {
            let struct_ty = self.infer(n.c, env, sub, check)?;
            let src_val = self.eval(n.c, env, sub)?;
            return self.proj_type(n.a, n.b, src_val, struct_ty);
        }
        let ebase = self.expr_stack.len();
        let mut cur_id = n.c;
        let mut cur_n = self.node(cur_id);
        while cur_n.tag == TermTag::Proj {
            self.expr_stack.push(cur_id);
            cur_id = cur_n.c;
            cur_n = self.node(cur_id);
        }
        let mut struct_ty = match self.infer_with_node(cur_id, cur_n, env, sub, check) {
            Ok(t) => t,
            Err(e) => {
                self.expr_stack.truncate(ebase);
                return Err(e);
            }
        };
        let mut src_val = match self.eval_with_node(cur_id, cur_n, env, sub) {
            Ok(v) => v,
            Err(e) => {
                self.expr_stack.truncate(ebase);
                return Err(e);
            }
        };
        while self.expr_stack.len() > ebase {
            let pid = self.expr_stack.pop().unwrap();
            let pn = self.node(pid);
            struct_ty = match self.proj_type(pn.a, pn.b, src_val, struct_ty) {
                Ok(t) => t,
                Err(e) => {
                    self.expr_stack.truncate(ebase);
                    return Err(e);
                }
            };
            src_val = match self.mk_proj(pn.a, pn.b, src_val) {
                Ok(v) => v,
                Err(e) => {
                    self.expr_stack.truncate(ebase);
                    return Err(e);
                }
            };
        }
        self.proj_type(n.a, n.b, src_val, struct_ty)
    }

    pub fn proj_type(
        &mut self,
        type_name: u32,
        field_idx: u32,
        src_val: ValId,
        struct_ty: ValId,
    ) -> FResult<ValId> {
        let Some(&st) = self.structures.get(type_name) else {
            return Err(self.reject("projection of non-structure"));
        };
        if unlikely(!st.has_projections) {
            return Err(self.reject("projection of type without projections"));
        }
        if unlikely(st.flagged && st.nindices != 0) {
            return Err(self.reject("projection of indexed inductive"));
        }
        if unlikely(field_idx >= st.nfields) {
            return Err(self.reject("invalid structure projection"));
        }
        let ty_w = self.whnf(struct_ty)?;
        let head = self.head_val(ty_w);
        let hr = self.rec(head);
        if unlikely(hr.kind() != ValKind::Const || hr.a != type_name) {
            return Err(self.reject("projection struct type mismatch"));
        }
        let np = st.nparams as usize;
        let expected_args = np + st.nindices as usize;
        if unlikely(self.app_nargs(ty_w) != expected_args) {
            return Err(self.reject("projection parameter count mismatch"));
        }
        let Some(&ctor_decl) = self.decls.get(st.ctor) else {
            return Err(self.reject("missing structure constructor"));
        };
        let plen = self.levels.list_slice(ctor_decl.params_id).len();
        let ulen = self.levels.list_slice(hr.b).len();
        if unlikely(plen != ulen) {
            return Err(self.reject("projection universe count mismatch"));
        }
        let sub = self.levels.intern_sub(ctor_decl.params_id, hr.b);
        let check_prop_fields = !st.flagged && self.is_prop(ty_w)?;
        // Fast uncurried Pi-telescope walk over `ctor_decl.ty` (Boespflug PADL 2010 §3.1):
        // avoids allocating intermediate Pi closures for every parameter & preceding field.
        let mut cur_n = self.node(ctor_decl.ty);
        let mut env = ENV_EMPTY;
        let mut fused_ok = true;
        if np > 0 {
            let pstart = self.rec(ty_w).b as usize;
            for i in 0..np {
                if cur_n.tag != TermTag::Pi {
                    fused_ok = false;
                    break;
                }
                let p = unsafe { *self.store.args.get_unchecked(pstart + i) };
                let body_n = self.node(cur_n.b);
                env = if body_n.is_closed() {
                    ENV_EMPTY
                } else {
                    let a = if body_n.reads_zero() { p } else { VAL_UNUSED };
                    self.push_env(env, a)
                };
                cur_n = body_n;
            }
        }
        if fused_ok {
            for i in 0..field_idx {
                if cur_n.tag != TermTag::Pi {
                    fused_ok = false;
                    break;
                }
                let body_n = self.node(cur_n.b);
                let reads = body_n.reads_zero();
                if reads && check_prop_fields {
                    let dom = self.eval(cur_n.a, env, sub)?;
                    if !self.is_prop(dom)? {
                        return Err(self.reject("dependent projection past data in Prop"));
                    }
                }
                env = if body_n.is_closed() {
                    ENV_EMPTY
                } else {
                    let arg = if reads {
                        self.mk_proj(type_name, i, src_val)?
                    } else {
                        VAL_UNUSED
                    };
                    self.push_env(env, arg)
                };
                cur_n = body_n;
            }
        }
        if fused_ok && cur_n.tag == TermTag::Pi {
            let field_ty = self.eval(cur_n.a, env, sub)?;
            if check_prop_fields && !self.is_prop(field_ty)? {
                return Err(self.reject("projection of non-Prop field from Prop"));
            }
            return Ok(field_ty);
        }

        // General fallback (if constructor type reduces via delta/beta to expose Pi)
        let mut cursor = self.eval(ctor_decl.ty, ENV_EMPTY, sub)?;
        if np > 0 {
            let pstart = self.rec(ty_w).b as usize;
            for i in 0..np {
                let p = unsafe { *self.store.args.get_unchecked(pstart + i) };
                let pi = self.expect_pi(cursor)?;
                cursor = self.enter_binder(pi, p)?;
            }
        }
        for i in 0..field_idx {
            let pi = self.expect_pi(cursor)?;
            let r = self.rec(pi);
            let dom = r.b;
            let reads = self.node(r.a).reads_zero();
            if reads && check_prop_fields && !self.is_prop(dom)? {
                return Err(self.reject("dependent projection past data in Prop"));
            }
            let arg = if reads {
                self.mk_proj(type_name, i, src_val)?
            } else {
                VAL_UNUSED
            };
            cursor = self.enter_binder(pi, arg)?;
        }
        let pi = self.expect_pi(cursor)?;
        let field_ty = self.rec(pi).b;
        if check_prop_fields && !self.is_prop(field_ty)? {
            return Err(self.reject("projection of non-Prop field from Prop"));
        }
        Ok(field_ty)
    }

    #[inline(always)]
    pub fn expect_pi(&mut self, v: ValId) -> FResult<ValId> {
        let r = self.rec(v);
        if r.kind() == ValKind::Binder && r.is_pi() {
            return Ok(v);
        }
        let w = self.whnf(v)?;
        let wr = self.rec(w);
        if wr.kind() == ValKind::Binder && wr.is_pi() {
            Ok(w)
        } else {
            Err(self.reject("expected function type (Pi)"))
        }
    }

    #[inline(always)]
    fn expect_pi_rec(&mut self, v: ValId) -> FResult<(ValId, crate::value::ValRec)> {
        let r = self.rec(v);
        if r.kind() == ValKind::Binder && r.is_pi() {
            return Ok((v, r));
        }
        let w = self.whnf(v)?;
        let wr = self.rec(w);
        if wr.kind() == ValKind::Binder && wr.is_pi() {
            Ok((w, wr))
        } else {
            Err(self.reject("expected function type (Pi)"))
        }
    }

    /// Infer an application spine `f a1 ... ak` using:
    /// - Shared partial-application stopping (`uses >= 2`)
    /// - Direct beta-redex checking (`infer_redex`) when head is a `Lam`
    /// - Unused argument skipping (`!reads_zero(body)`)
    /// - Direct bidirectional lambda checking (`check_lambda`) for lambda arguments
    /// - First-use Pi-spine fusion (`cold_pi` + `follow_pis`)
    fn infer_spine(&mut self, mut id: u32, env: EnvId, sub: u32, check: bool) -> FResult<ValId> {
        let mut n = self.node(id);
        let fn_id = n.a;
        let arg0 = n.b;
        let fn_n = self.node(fn_id);
        if fn_n.tag != TermTag::App || fn_n.uses >= 2 {
            if check && fn_n.tag == TermTag::Lam {
                return self.infer_redex(fn_id, fn_n, env, sub, arg0);
            }
            let t = self.infer_with_node(fn_id, fn_n, env, sub, check)?;
            let (p, r) = self.expect_pi_rec(t)?;
            let body = self.node(r.a);
            let x = self.spine_arg(arg0, env, sub, check, r.b, body)?;
            if !r.is_typed() && body.tag == TermTag::Bound {
                return if body.a == 0 {
                    Ok(x)
                } else {
                    self.env_get(r.c, body.a - 1)
                };
            }
            return self.enter_binder(p, x);
        }
        let base = self.expr_stack.len();
        self.expr_stack.push(arg0);
        n = fn_n;
        loop {
            self.expr_stack.push(n.b);
            id = n.a;
            n = self.node(id);
            if n.tag != TermTag::App || n.uses >= 2 {
                break;
            }
        }
        let mut i = self.expr_stack.len();
        let mut t = if check && n.tag == TermTag::Lam {
            i -= 1;
            let arg_id = unsafe { *self.expr_stack.get_unchecked(i) };
            self.infer_redex(id, n, env, sub, arg_id)?
        } else {
            self.infer_with_node(id, n, env, sub, check)?
        };
        while i > base {
            let (p, r) = self.expect_pi_rec(t)?;
            let body = self.node(r.a);
            i -= 1;
            let arg_id = unsafe { *self.expr_stack.get_unchecked(i) };
            let x = self.spine_arg(arg_id, env, sub, check, r.b, body)?;
            if !r.is_typed() && body.tag == TermTag::Bound {
                t = if body.a == 0 {
                    x
                } else {
                    self.env_get(r.c, body.a - 1)?
                };
            } else if i > base
                && body.tag == TermTag::Pi
                && !r.is_typed()
                && self.probe_fuel < 0
                && !self.alpha_on
            {
                if let Some(next_t) = self.enter_or_mark_cold_pi(p, x)? {
                    t = next_t;
                } else {
                    let (next_t, next_i) = self.follow_pis(r, body, x, i, base, env, sub, check)?;
                    t = next_t;
                    i = next_i;
                }
            } else {
                t = self.enter_binder(p, x)?;
            }
        }
        self.expr_stack.truncate(base);
        Ok(t)
    }

    #[cold]
    #[inline(never)]
    fn is_infer_unary_const_chain_start(&self, id: u32) -> bool {
        let n = self.node(id);
        n.tag == TermTag::App
            && self.node(n.a).tag == TermTag::Const
            && self.node(n.b).tag == TermTag::App
    }

    #[cold]
    #[inline(never)]
    fn infer_unary_const_chain(&mut self, id: u32, env: EnvId, sub: u32) -> FResult<ValId> {
        let ebase = self.expr_stack.len();
        let res = (|| -> FResult<ValId> {
            let mut cur_id = id;
            let mut cur_n = self.node(cur_id);
            let mut cached_ty = VAL_NONE;
            while cur_n.tag == TermTag::App && self.node(cur_n.a).tag == TermTag::Const {
                if cur_id != id {
                    let s = self.infer_sub(cur_n, sub, true);
                    if cur_n.is_closed() {
                        let k0 = pack_u64(cur_id, s);
                        let h = mix_key96(k0, ENV_EMPTY);
                        let known = self.tables.checked.get(k0, ENV_EMPTY, h);
                        if known != VAL_NONE {
                            cached_ty = known;
                            break;
                        }
                    } else {
                        let key = pack_u64(cur_id, s | (1u32 << 31));
                        let h = mix_key(key);
                        let last = self.tables.infer_agrees.get(key, h);
                        if last != 0 {
                            let prev = (last >> 32) as EnvId;
                            let ok = prev == env
                                || if cur_n.support_sat <= 64 {
                                    self.agree(prev, env, self.fact_mask(cur_id))
                                } else {
                                    self.deep_agree(prev, env, cur_id)
                                };
                            if ok {
                                cached_ty = last as ValId;
                                break;
                            }
                        }
                    }
                }
                self.expr_stack.push(cur_id);
                cur_id = cur_n.b;
                cur_n = self.node(cur_id);
            }
            let mut arg_ty = if cached_ty != VAL_NONE {
                cached_ty
            } else {
                let bottom_id = self.expr_stack.pop().unwrap();
                let bn = self.node(bottom_id);
                let bfn_id = bn.a;
                let bfn_n = self.node(bfn_id);
                let t = self.infer_with_node(bfn_id, bfn_n, env, sub, true)?;
                let (p, r) = self.expect_pi_rec(t)?;
                let body = self.node(r.a);
                let x = self.spine_arg(bn.b, env, sub, true, r.b, body)?;
                let ty = if !r.is_typed() && body.tag == TermTag::Bound {
                    if body.a == 0 {
                        x
                    } else {
                        self.env_get(r.c, body.a - 1)?
                    }
                } else {
                    self.enter_binder(p, x)?
                };
                if bottom_id != id {
                    let s = self.infer_sub(bn, sub, true);
                    if bn.is_closed() {
                        let k0 = pack_u64(bottom_id, s);
                        let h = mix_key96(k0, ENV_EMPTY);
                        self.tables.checked.put(k0, ENV_EMPTY, h, ty);
                    } else {
                        let key = pack_u64(bottom_id, s | (1u32 << 31));
                        let h = mix_key(key);
                        self.tables.infer_agrees.put(key, h, pack_u64(env, ty));
                    }
                }
                ty
            };
            while self.expr_stack.len() > ebase {
                let app_id = self.expr_stack.pop().unwrap();
                let app_n = self.node(app_id);
                let fn_id = app_n.a;
                let fn_n = self.node(fn_id);
                let arg_id = app_n.b;
                self.tick()?;
                let t = self.infer_with_node(fn_id, fn_n, env, sub, true)?;
                let (p, r) = self.expect_pi_rec(t)?;
                let body = self.node(r.a);
                if unlikely(!self.def_eq(arg_ty, r.b)?) {
                    return Err(self.reject("application argument type mismatch"));
                }
                let x = if body.reads_zero() {
                    self.eval(arg_id, env, sub)?
                } else {
                    VAL_UNUSED
                };
                arg_ty = if !r.is_typed() && body.tag == TermTag::Bound {
                    if body.a == 0 {
                        x
                    } else {
                        self.env_get(r.c, body.a - 1)?
                    }
                } else {
                    self.enter_binder(p, x)?
                };
                if app_id != id {
                    let s = self.infer_sub(app_n, sub, true);
                    if app_n.is_closed() {
                        let k0 = pack_u64(app_id, s);
                        let h = mix_key96(k0, ENV_EMPTY);
                        self.tables.checked.put(k0, ENV_EMPTY, h, arg_ty);
                    } else {
                        let key = pack_u64(app_id, s | (1u32 << 31));
                        let h = mix_key(key);
                        self.tables.infer_agrees.put(key, h, pack_u64(env, arg_ty));
                    }
                }
            }
            Ok(arg_ty)
        })();
        if res.is_err() {
            self.expr_stack.truncate(ebase);
        }
        res
    }

    /// Single fused probe into `tables.insts`: returns `Ok(None)` on first visit (marking the
    /// entry cold so `infer_spine` runs `follow_pis`), or `Ok(Some(val))` on warm hit / miss.
    #[inline(always)]
    fn enter_or_mark_cold_pi(&mut self, p: ValId, x: ValId) -> FResult<Option<ValId>> {
        let key = pack_u64(p, x);
        let h = mix_key(key);
        let raw = self.tables.insts.get(key, h);
        if raw == 0 {
            self.tables.insts.put(key, h, 1u64 << 32);
            return Ok(None);
        }
        let known = raw as ValId;
        if known != VAL_NONE {
            return Ok(Some(known));
        }
        Ok(Some(self.enter_binder_miss(p, x, key, h)?))
    }

    fn infer_redex(
        &mut self,
        id: u32,
        n: Node,
        env: EnvId,
        sub: u32,
        arg_id: u32,
    ) -> FResult<ValId> {
        self.tick()?;
        self.sort_of(n.a, env, sub, true)?;
        let dom = self.eval(n.a, env, sub)?;
        let reads = self.node(n.b).reads_zero();
        let saved_depth = self.depth;
        let local_var = if reads {
            self.enter_binder_local(dom)
        } else {
            self.enter_unused_binder();
            VAL_UNUSED
        };
        let next_env = self.push_env(env, local_var);
        let body_ty_res = self.infer(n.b, next_env, sub, true);
        self.restore_depth(saved_depth);
        let body_ty = body_ty_res?;
        self.check_arg_type(self.node(arg_id), arg_id, env, sub, dom)?;
        if !self.val_is_open(body_ty) {
            return Ok(body_ty);
        }
        if body_ty == local_var {
            return self.eval(arg_id, env, sub);
        }
        let trimmed = if self.node(n.b).support_sat <= 1 {
            ENV_EMPTY
        } else {
            self.trim_env(env, id)?
        };
        let p = self.mk_binder(true, true, n.b, dom, trimmed, sub)?;
        let arg_val = if reads {
            self.eval(arg_id, env, sub)?
        } else {
            VAL_UNUSED
        };
        self.enter_binder(p, arg_val)
    }

    #[inline(always)]
    fn check_arg_type(
        &mut self,
        mut an: Node,
        mut arg_id: u32,
        env: EnvId,
        sub: u32,
        want: ValId,
    ) -> FResult<()> {
        while an.tag == TermTag::Annot {
            arg_id = an.a;
            an = self.node(arg_id);
        }
        if an.tag == TermTag::Lam {
            let wr = self.rec(want);
            if wr.kind() == ValKind::Binder && wr.is_pi() {
                if unlikely(!self.check_lambda(arg_id, env, sub, want)?) {
                    return Err(self.reject("application argument type mismatch"));
                }
                return Ok(());
            }
        }
        let actual = self.infer_with_node(arg_id, an, env, sub, true)?;
        if unlikely(!self.def_eq(actual, want)?) {
            return Err(self.reject("application argument type mismatch"));
        }
        Ok(())
    }

    /// Bidirectional checking of a lambda expression against an expected Pi type `want`.
    /// Fuses cold Pi telescopes and skips redundant `sort_of` when domain is `Bound` or monomorphic `Const` equal to `wr.b`.
    pub fn check_lambda(
        &mut self,
        mut id: u32,
        mut env: EnvId,
        sub: u32,
        mut want: ValId,
    ) -> FResult<bool> {
        self.check_stack()?;
        let saved_depth = self.depth;
        let res = (|| -> FResult<bool> {
            let mut n = self.node(id);
            loop {
                while n.tag == TermTag::Annot {
                    id = n.a;
                    n = self.node(id);
                }
                let wr = self.rec(want);
                if n.tag != TermTag::Lam || wr.kind() != ValKind::Binder || !wr.is_pi() {
                    break;
                }
                self.tick()?;
                let wd = wr.b;
                let na = self.node(n.a);
                let dom = if na.tag == TermTag::Bound && env != ENV_EMPTY {
                    let v = self.env_get(env, na.a)?;
                    if v != VAL_UNUSED && v == wd {
                        wd
                    } else {
                        self.sort_of(n.a, env, sub, true)?;
                        if v != wd && !self.def_eq(v, wd)? {
                            return Ok(false);
                        }
                        v
                    }
                } else if na.tag == TermTag::Const && na.b == 0 {
                    let wdr = self.rec(wd);
                    if wdr.kind() == ValKind::Const
                        && wdr.a == na.a
                        && wdr.b == 0
                        && self.get_decl(na.a).is_some_and(|d| d.params_id == 0)
                    {
                        wd
                    } else {
                        self.sort_of(n.a, env, sub, true)?;
                        let dom = self.eval_with_node(n.a, na, env, sub)?;
                        if dom != wd && !self.def_eq(dom, wd)? {
                            return Ok(false);
                        }
                        dom
                    }
                } else {
                    self.sort_of(n.a, env, sub, true)?;
                    let dom = self.eval_with_node(n.a, na, env, sub)?;
                    if dom != wd && !self.def_eq(dom, wd)? {
                        return Ok(false);
                    }
                    dom
                };
                let next_lam = self.node(n.b);
                let lam_reads = next_lam.reads_zero();
                let pi_body = self.node(wr.a);
                let pi_reads = pi_body.reads_zero();
                let x = if lam_reads || pi_reads {
                    self.enter_binder_local(dom)
                } else {
                    self.enter_unused_binder();
                    VAL_UNUSED
                };
                env = self.push_env(env, if lam_reads { x } else { VAL_UNUSED });
                let pi_arg = if pi_reads { x } else { VAL_UNUSED };
                if next_lam.tag == TermTag::Lam
                    && pi_body.tag == TermTag::Pi
                    && !wr.is_typed()
                    && self.probe_fuel < 0
                    && !self.alpha_on
                {
                    if let Some(next_want) = self.enter_or_mark_cold_pi(want, pi_arg)? {
                        want = next_want;
                        id = n.b;
                        n = next_lam;
                    } else {
                        let Some((next_id, next_env, next_want)) =
                            self.check_lambda_cold_pis(wr, pi_body, pi_arg, next_lam, env, sub)?
                        else {
                            return Ok(false);
                        };
                        id = next_id;
                        env = next_env;
                        want = next_want;
                        n = self.node(id);
                    }
                } else {
                    want = self.enter_binder(want, pi_arg)?;
                    id = n.b;
                    n = next_lam;
                }
            }
            let actual = self.infer_with_node(id, n, env, sub, true)?;
            self.def_eq(actual, want)
        })();
        self.restore_depth(saved_depth);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn check_lambda_cold_pis(
        &mut self,
        wr: crate::value::ValRec,
        mut body: Node,
        first_pi_arg: ValId,
        mut n: Node,
        mut env: EnvId,
        sub: u32,
    ) -> FResult<Option<(u32, EnvId, ValId)>> {
        let mut capture = if body.is_closed() {
            ENV_EMPTY
        } else {
            self.push_env(wr.c, first_pi_arg)
        };
        let pi_sub = wr.d();
        loop {
            self.tick()?;
            let wd = self.eval(body.a, capture, pi_sub)?;
            let na = self.node(n.a);
            let dom = if na.tag == TermTag::Bound && env != ENV_EMPTY {
                let v = self.env_get(env, na.a)?;
                if v != VAL_UNUSED && v == wd {
                    wd
                } else {
                    self.sort_of(n.a, env, sub, true)?;
                    if v != wd && !self.def_eq(v, wd)? {
                        return Ok(None);
                    }
                    v
                }
            } else if na.tag == TermTag::Const && na.b == 0 {
                let wdr = self.rec(wd);
                if wdr.kind() == ValKind::Const
                    && wdr.a == na.a
                    && wdr.b == 0
                    && self.get_decl(na.a).is_some_and(|d| d.params_id == 0)
                {
                    wd
                } else {
                    self.sort_of(n.a, env, sub, true)?;
                    let dom = self.eval_with_node(n.a, na, env, sub)?;
                    if dom != wd && !self.def_eq(dom, wd)? {
                        return Ok(None);
                    }
                    dom
                }
            } else {
                self.sort_of(n.a, env, sub, true)?;
                let dom = self.eval_with_node(n.a, na, env, sub)?;
                if dom != wd && !self.def_eq(dom, wd)? {
                    return Ok(None);
                }
                dom
            };
            let next_id = n.b;
            let next_lam = self.node(next_id);
            let next_body_id = body.b;
            let next_body = self.node(next_body_id);
            let lam_reads = next_lam.reads_zero();
            let pi_reads = next_body.reads_zero();
            let x = if lam_reads || pi_reads {
                self.enter_binder_local(dom)
            } else {
                self.enter_unused_binder();
                VAL_UNUSED
            };
            env = self.push_env(env, if lam_reads { x } else { VAL_UNUSED });
            let pi_arg = if pi_reads { x } else { VAL_UNUSED };
            if next_lam.tag != TermTag::Lam || next_body.tag != TermTag::Pi {
                let final_want = if next_body.tag == TermTag::Bound {
                    if next_body.a == 0 {
                        pi_arg
                    } else {
                        self.env_get(capture, next_body.a - 1)?
                    }
                } else if next_body.is_closed() {
                    self.eval_with_node(next_body_id, next_body, ENV_EMPTY, pi_sub)?
                } else {
                    let next_cap = self.push_env(capture, pi_arg);
                    self.eval_with_node(next_body_id, next_body, next_cap, pi_sub)?
                };
                return Ok(Some((next_id, env, final_want)));
            }
            capture = if next_body.is_closed() {
                ENV_EMPTY
            } else {
                self.push_env(capture, pi_arg)
            };
            n = next_lam;
            body = next_body;
        }
    }

    #[inline(always)]
    fn spine_arg(
        &mut self,
        arg_id: u32,
        env: EnvId,
        sub: u32,
        check: bool,
        dom: ValId,
        body: Node,
    ) -> FResult<ValId> {
        let an = self.node(arg_id);
        if an.tag == TermTag::Bound {
            let v = self.env_get(env, an.a)?;
            if check {
                let actual = self.bound_type(v)?;
                if unlikely(!self.def_eq(actual, dom)?) {
                    return Err(self.reject("application argument type mismatch"));
                }
            }
            return Ok(if body.reads_zero() { v } else { VAL_UNUSED });
        }
        if check {
            self.check_arg_type(an, arg_id, env, sub, dom)?;
        }
        if body.reads_zero() {
            self.eval_with_node(arg_id, an, env, sub)
        } else {
            Ok(VAL_UNUSED)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn follow_pis(
        &mut self,
        r: crate::value::ValRec,
        mut cur_node: Node,
        mut x: ValId,
        mut i: usize,
        base: usize,
        env: EnvId,
        sub: u32,
        check: bool,
    ) -> FResult<(ValId, usize)> {
        let mut capture = r.c;
        let pi_sub = r.d();
        loop {
            self.tick()?;
            capture = if cur_node.is_closed() {
                ENV_EMPTY
            } else {
                self.push_env(capture, x)
            };
            let dom = self.eval(cur_node.a, capture, pi_sub)?;
            let body_id = cur_node.b;
            let body = self.node(body_id);
            i -= 1;
            let arg_id = unsafe { *self.expr_stack.get_unchecked(i) };
            x = self.spine_arg(arg_id, env, sub, check, dom, body)?;
            if i == base || body.tag != TermTag::Pi {
                let res = if body.tag == TermTag::Bound {
                    if body.a == 0 {
                        x
                    } else {
                        self.env_get(capture, body.a - 1)?
                    }
                } else if body.is_closed() {
                    self.eval_with_node(body_id, body, ENV_EMPTY, pi_sub)?
                } else {
                    let next_cap = self.push_env(capture, x);
                    self.eval_with_node(body_id, body, next_cap, pi_sub)?
                };
                return Ok((res, i));
            }
            cur_node = body;
        }
    }

    /// Infer the sort level of type expression `id`.
    pub fn sort_of(&mut self, id: u32, env: EnvId, sub: u32, check: bool) -> FResult<u32> {
        let ty = self.infer(id, env, sub, check)?;
        self.ensure_sort_level(ty)
    }

    #[inline(always)]
    pub fn ensure_sort_level(&mut self, ty: ValId) -> FResult<u32> {
        let r = self.rec(ty);
        if r.kind() == ValKind::Sort {
            return Ok(r.a);
        }
        let w = self.whnf(ty)?;
        let wr = self.rec(w);
        if wr.kind() == ValKind::Sort {
            Ok(wr.a)
        } else {
            Err(self.reject("expected a Sort (Type/Prop)"))
        }
    }

    /// Infer the type of a semantic `Value` (memoized in `store.ty[v]`).
    pub fn value_type(&mut self, v: ValId) -> FResult<ValId> {
        let v = self.force(v)?;
        let r = self.rec(v);
        if r.kind() == ValKind::Var {
            return Ok(r.b);
        }
        if !self.nomemo {
            let known = self.store.get_ty(v);
            if known != VAL_NONE {
                return Ok(known);
            }
        }
        let ty = self.value_type_miss(v, r)?;
        if !self.nomemo {
            self.store.set_ty(v, ty);
        }
        Ok(ty)
    }

    #[inline(never)]
    fn value_type_miss(&mut self, _v: ValId, r: crate::value::ValRec) -> FResult<ValId> {
        self.tick()?;
        match r.kind() {
            ValKind::Sort => {
                let s = self.levels.mk_succ(r.a);
                Ok(self.mk_sort(s))
            }
            ValKind::Nat | ValKind::BigNat => {
                if unlikely(self.nat_ty == 0 || self.nat_seq >= self.cur_seq) {
                    return Err(self.reject("Nat value without Nat declaration"));
                }
                Ok(self.mk_const(self.nat_ty, 0))
            }
            ValKind::Str => {
                let sid = if self.export_version >= (3, 2) {
                    match self.ensure_string_type_320() {
                        Ok(id) => id,
                        Err(v) => return Err(self.fail(v)),
                    }
                } else {
                    match self.ensure_string_ops() {
                        Ok(ops) => ops[0],
                        Err(v) => return Err(self.fail(v)),
                    }
                };
                Ok(self.mk_const(sid, 0))
            }
            ValKind::ByteArray => {
                let bid = match self.ensure_byte_array_type() {
                    Ok(id) => id,
                    Err(v) => return Err(self.fail(v)),
                };
                Ok(self.mk_const(bid, 0))
            }
            ValKind::Const => {
                let Some(d) = self.get_decl(r.a) else {
                    return Err(self.reject("undeclared constant in value_type"));
                };
                if unlikely(
                    self.levels.list_slice(d.params_id).len() != self.levels.list_slice(r.b).len(),
                ) {
                    return Err(self.reject("constant universe parameter count mismatch"));
                }
                let sub = self.levels.intern_sub(d.params_id, r.b);
                self.eval(d.ty, ENV_EMPTY, sub)
            }
            ValKind::Var => Ok(r.b),
            ValKind::Proj => {
                let src_ty = self.value_type(r.b)?;
                self.proj_type(r.a, r.d(), r.b, src_ty)
            }
            ValKind::App => {
                let mut t = self.value_type(r.a)?;
                let start = r.b as usize;
                let len = r.d() as usize;
                let mut i = 0usize;
                while i < len {
                    let pi = self.expect_pi(t)?;
                    let pr = self.rec(pi);
                    let mut body_id = pr.a;
                    let mut bn = self.node(body_id);
                    // Uncurried Pi-telescope fusion (Boespflug PADL 2010 §3.1):
                    // consume consecutive AST Pi binders without building intermediate closures.
                    if !pr.is_typed() && i + 1 < len && bn.tag == TermTag::Pi {
                        let arg0 = unsafe { *self.store.args.get_unchecked(start + i) };
                        i += 1;
                        let mut cap = if bn.is_closed() {
                            ENV_EMPTY
                        } else {
                            let a0 = if bn.reads_zero() { arg0 } else { VAL_UNUSED };
                            self.push_env(pr.c, a0)
                        };
                        let pi_sub = pr.d();
                        while i < len && bn.tag == TermTag::Pi {
                            self.tick()?;
                            let arg = unsafe { *self.store.args.get_unchecked(start + i) };
                            i += 1;
                            body_id = bn.b;
                            bn = self.node(body_id);
                            if bn.is_closed() {
                                cap = ENV_EMPTY;
                            } else {
                                let a = if bn.reads_zero() { arg } else { VAL_UNUSED };
                                cap = self.push_env(cap, a);
                            }
                        }
                        t = if bn.tag == TermTag::Bound {
                            self.env_get(cap, bn.a)?
                        } else if bn.is_closed() {
                            self.eval_with_node(body_id, bn, ENV_EMPTY, pi_sub)?
                        } else {
                            self.eval_with_node(body_id, bn, cap, pi_sub)?
                        };
                    } else {
                        let arg = if !pr.is_typed() && !bn.reads_zero() {
                            VAL_UNUSED
                        } else {
                            unsafe { *self.store.args.get_unchecked(start + i) }
                        };
                        i += 1;
                        t = self.enter_binder(pi, arg)?;
                    }
                }
                Ok(t)
            }
            ValKind::Binder => {
                let dom = self.force(r.b)?;
                if r.is_pi() {
                    let u1 = self.value_sort_level(dom)?;
                    let saved_depth = self.depth;
                    let x = self.enter_binder_local(dom);
                    let body_val = self.enter_binder(_v, x);
                    let u2_res = body_val.and_then(|bv| self.value_sort_level(bv));
                    self.restore_depth(saved_depth);
                    let u2 = u2_res?;
                    let imax = self.levels.mk_imax(u1, u2);
                    Ok(self.mk_sort(imax))
                } else {
                    // Type of Lam is Pi(dom, typed_closure(body, env, sub))
                    self.mk_binder(true, true, r.a, dom, r.c, r.d())
                }
            }
            ValKind::Delayed => {
                let f = self.force(_v)?;
                self.value_type(f)
            }
            ValKind::Unused => Err(self.reject("type of UNUSED value")),
        }
    }

    pub fn value_sort_level(&mut self, v: ValId) -> FResult<u32> {
        let ty = self.value_type(v)?;
        self.ensure_sort_level(ty)
    }

    /// Whether `ty` is a proposition (i.e. `value_type(ty) == Sort(0)`).
    pub fn is_prop(&mut self, ty: ValId) -> FResult<bool> {
        if !self.has_forward_const {
            let r = self.rec(ty);
            match r.kind() {
                ValKind::Sort => return Ok(false),
                ValKind::Const => {
                    let sc = self.sort_class(r.a);
                    if sc == crate::env::SC_SORT_PROP {
                        return Ok(true);
                    }
                    if sc == crate::env::SC_SORT_NONPROP {
                        return Ok(false);
                    }
                }
                ValKind::App => {
                    let hr = self.rec(r.a);
                    if hr.kind() == ValKind::Const {
                        let sc = self.sort_class(hr.a);
                        let kind = sc & 0xC0;
                        if (kind == crate::env::SC_SORT_PROP || kind == crate::env::SC_SORT_NONPROP)
                            && (sc & 0x3F) as u32 == r.d()
                        {
                            return Ok(kind == crate::env::SC_SORT_PROP);
                        }
                    }
                }
                _ => {}
            }
        }
        let lev = self.value_sort_level(ty)?;
        Ok(self.levels.ueq(lev, LEVEL_ZERO))
    }
}
