//! Weak-head normal form (`whnf` / `whnf_core`), iota/quotient/projection reduction, and certified `Nat` arithmetic.
//!
//! Combines `Lean.jl`-inspired `whnf_core` separation and bounded structure-major probes (`whnf_major`)
//! with `hyperlean`'s 1-byte `head_class` O(1) dispatch, skip-checkpointed `reduce_succ`, and fused
//! shift-bitfield extraction. See `ACKNOWLEDGMENTS.md`.

use crate::ast::Declaration;
use crate::bignat::BigNat;
use crate::env::{
    pack_u64, Kernel, NatOp, HC_DEF, HC_INERT, HC_NAT_OP, HC_NAT_SUCC, HC_NAT_ZERO, HC_REC,
    PROBE_BUDGET,
};
use crate::error::FResult;
use crate::level::LEVEL_ZERO;
use crate::tables::mix_key96;
use crate::value::{ValId, ValKind, ENV_EMPTY, UNFOLD_NO, UNFOLD_NONE, VAL_NONE};

/// Maximum shift/exponent bit size allowed for Nat arithmetic to prevent OOM (e.g. nat-shift-huge).
const MAX_NAT_BITS: u64 = 1 << 24;

impl Kernel {
    /// Extract field `field_idx` of structure `type_name` if `src` is a constructor application.
    #[inline]
    pub fn ctor_field(&self, type_name: u32, field_idx: u32, src: ValId) -> Option<ValId> {
        let r = self.rec(src);
        if r.kind() != ValKind::App {
            return None;
        }
        let hr = self.rec(r.a);
        if hr.kind() != ValKind::Const {
            return None;
        }
        let st = self.structures.get(type_name)?;
        if hr.a != st.ctor {
            return None;
        }
        let total = (st.nparams + st.nfields) as usize;
        let idx = (st.nparams + field_idx) as usize;
        if r.d() as usize != total || idx >= total {
            return None;
        }
        Some(self.store.app_arg(src, idx))
    }

    /// Weak head reduction without delta unfolding (iota, projection, quotient, let-var).
    #[inline(always)]
    pub fn whnf_core(&mut self, v: ValId) -> FResult<ValId> {
        let k = self.val_kind(v);
        match k {
            ValKind::App => self.app_core(v),
            ValKind::Proj => self.proj_core(v),
            ValKind::Delayed => {
                let f = self.force(v)?;
                self.whnf_core(f)
            }
            ValKind::Var => {
                let r = self.rec(v);
                if r.has_let_val() {
                    self.whnf_core(r.c)
                } else {
                    Ok(v)
                }
            }
            _ => Ok(v),
        }
    }

    fn app_core(&mut self, v: ValId) -> FResult<ValId> {
        let r = self.rec(v);
        let head = r.a;
        let hr = self.rec(head);
        let hk = hr.kind();
        match hk {
            ValKind::Const => {
                if self.head_class(hr.a) != HC_REC {
                    return Ok(v);
                }
            }
            ValKind::Proj => {}
            ValKind::Var => {
                if !hr.has_let_val() {
                    return Ok(v);
                }
            }
            _ => return Ok(v),
        }
        if !self.nomemo {
            let known = self.store.get_core(v);
            if known != VAL_NONE {
                return Ok(known);
            }
        }
        let step = match hk {
            ValKind::Const => self.reduce_rec(head, v)?,
            ValKind::Proj => {
                let f = self.proj_core(head)?;
                if f == head {
                    VAL_NONE
                } else {
                    let vbase = self.val_stack.len();
                    let start = r.b as usize;
                    let len = r.d() as usize;
                    self.val_stack
                        .extend_from_slice(&self.store.args[start..start + len]);
                    let res = self.apply_from_stack(f, vbase);
                    self.val_stack.truncate(vbase);
                    res?
                }
            }
            ValKind::Var => {
                let vbase = self.val_stack.len();
                let start = r.b as usize;
                let len = r.d() as usize;
                self.val_stack
                    .extend_from_slice(&self.store.args[start..start + len]);
                let res = self.apply_from_stack(hr.c, vbase);
                self.val_stack.truncate(vbase);
                res?
            }
            _ => VAL_NONE,
        };
        let res = if step == VAL_NONE {
            v
        } else {
            self.whnf_core(step)?
        };
        if !self.nomemo {
            self.store.set_core(v, res);
            if res != v {
                self.store.uf_union_into(v, res);
            }
        }
        Ok(res)
    }

    fn proj_core(&mut self, v: ValId) -> FResult<ValId> {
        if !self.nomemo {
            let known = self.store.get_core(v);
            if known != VAL_NONE {
                return Ok(known);
            }
        }
        let r = self.rec(v);
        let field = self.reduce_proj(r.a, r.d(), r.b)?;
        let res = if field == VAL_NONE {
            v
        } else {
            self.whnf_core(field)?
        };
        if !self.nomemo {
            self.store.set_core(v, res);
            if res != v {
                self.store.uf_union_into(v, res);
            }
        }
        Ok(res)
    }

    fn reduce_proj(&mut self, type_name: u32, idx: u32, src: ValId) -> FResult<ValId> {
        let mut s = self.whnf(src)?;
        if self.val_kind(s) == ValKind::Str {
            let expanded = self.expand_string(self.rec(s).a)?;
            s = self.whnf(expanded)?;
        }
        if let Some(f) = self.ctor_field(type_name, idx, s) {
            return Ok(f);
        }
        Ok(VAL_NONE)
    }

    #[inline(never)]
    fn reduce_rec(&mut self, head_const: ValId, v: ValId) -> FResult<ValId> {
        let name = self.rec(head_const).a;
        if name == self.quot_lift && name != 0 {
            return self.reduce_quot(v, 6);
        }
        if name == self.quot_ind && name != 0 {
            return self.reduce_quot(v, 5);
        }
        if !self.recursors.contains(name) {
            return Ok(VAL_NONE);
        }
        self.reduce_iota(head_const, name, v)
    }

    fn reduce_quot(&mut self, v: ValId, pos: usize) -> FResult<ValId> {
        let n = self.app_nargs(v);
        if n < pos {
            return Ok(VAL_NONE);
        }
        let major = self.store.app_arg(v, pos - 1);
        let mk = self.whnf(major)?;
        let mr = self.rec(mk);
        if mr.kind() != ValKind::App || mr.d() != 3 {
            return Ok(VAL_NONE);
        }
        let mh = self.rec(mr.a);
        if mh.kind() != ValKind::Const || mh.a != self.quot_mk {
            return Ok(VAL_NONE);
        }
        let f_arg = self.store.app_arg(v, 3);
        let a_arg = self.store.app_arg(mk, 2);
        let res = self.apply1(f_arg, a_arg)?;
        if n == pos {
            Ok(res)
        } else {
            let vbase = self.val_stack.len();
            let start = self.rec(v).b as usize;
            self.val_stack
                .extend_from_slice(&self.store.args[start + pos..start + n]);
            let out = self.apply_from_stack(res, vbase);
            self.val_stack.truncate(vbase);
            out
        }
    }

    fn reduce_iota(&mut self, head_const: ValId, rec_name: u32, v: ValId) -> FResult<ValId> {
        let (prefix, major_idx, is_k, nrules, only_ctor) = {
            let r = self.recursors.get(rec_name).unwrap();
            let prefix = (r.nparams + r.nmotives + r.nminors) as usize;
            let major = prefix + r.nindices as usize;
            let only = if r.rules.len() == 1 {
                r.rules[0].ctor_id
            } else {
                0
            };
            (prefix, major, r.k, r.rules.len(), only)
        };
        let n = self.app_nargs(v);
        if n <= major_idx {
            return Ok(VAL_NONE);
        }
        let mut m = self.store.app_arg(v, major_idx);
        if is_k && !(self.deriving && self.val_is_open(m)) {
            m = self.ctor_when_k(only_ctor, m)?;
        }
        let mw = self.whnf_major(nrules, only_ctor, m)?;
        let mv = self.major_view(nrules, only_ctor, mw)?;
        let ctor_head = self.head_val(mv);
        let chr = self.rec(ctor_head);
        if chr.kind() != ValKind::Const {
            return Ok(VAL_NONE);
        }
        let ctor_name = chr.a;
        let (ctor_params, nfields, rhs_node, minor_idx, direct_rec) = {
            let r = self.recursors.get(rec_name).unwrap();
            let Some(rule) = r.find_rule(ctor_name) else {
                return Ok(VAL_NONE);
            };
            let direct_rec = rule.direct_rec_fields.as_ref().map(|recs| {
                let mut stack = [(0u32, 0u32); 8];
                let mut heap = Vec::new();
                let len = recs.len();
                if len <= stack.len() {
                    stack[..len].copy_from_slice(recs);
                } else {
                    heap = recs.clone();
                }
                (len, stack, heap)
            });
            (
                rule.ctor_params as usize,
                rule.nfields as usize,
                rule.rhs,
                rule.minor as usize,
                direct_rec,
            )
        };
        if self.app_nargs(mv) != ctor_params + nfields {
            return Ok(VAL_NONE);
        }
        // Fast path: direct minor application for non-recursive & direct recursive/mutual constructors!
        if let Some((rec_len, rec_stack, rec_heap)) = direct_rec {
            let rec_entries: &[(u32, u32)] = if rec_len <= rec_stack.len() {
                &rec_stack[..rec_len]
            } else {
                &rec_heap
            };
            let minor_val = self.store.app_arg(v, minor_idx);
            let mut ih_stack = [0u32; 8];
            let mut ih_heap = Vec::new();
            let ihs: &mut [ValId] = if rec_len <= ih_stack.len() {
                &mut ih_stack[..rec_len]
            } else {
                ih_heap.resize(rec_len, 0);
                &mut ih_heap
            };
            if rec_len > 0 {
                let h_levels = self.rec(head_const).b;
                for (k, &(fi, target_rec)) in rec_entries.iter().enumerate() {
                    let rhead = if target_rec == rec_name || target_rec == 0 {
                        head_const
                    } else {
                        self.mk_const(target_rec, h_levels)
                    };
                    let vbase = self.val_stack.len();
                    if prefix > 0 {
                        self.val_stack.reserve(prefix + 1);
                        let vs = self.rec(v).b as usize;
                        self.val_stack
                            .extend_from_slice(&self.store.args[vs..vs + prefix]);
                    }
                    let mv_s = self.rec(mv).b as usize;
                    let field_val = unsafe {
                        *self
                            .store
                            .args
                            .get_unchecked(mv_s + ctor_params + fi as usize)
                    };
                    self.val_stack.push(field_val);
                    let ih = self.mk_app_from_stack(rhead, vbase, vbase + prefix + 1);
                    self.val_stack.truncate(vbase);
                    ihs[k] = ih?;
                }
            }
            let vbase = self.val_stack.len();
            if nfields > 0 {
                let m_args_start = self.rec(mv).b as usize + ctor_params;
                self.val_stack
                    .extend_from_slice(&self.store.args[m_args_start..m_args_start + nfields]);
            }
            if rec_len > 0 {
                self.val_stack.extend_from_slice(ihs);
            }
            if major_idx + 1 < n {
                let v_args_start = self.rec(v).b as usize;
                self.val_stack.extend_from_slice(
                    &self.store.args[v_args_start + major_idx + 1..v_args_start + n],
                );
            }
            let res = self.apply_from_stack(minor_val, vbase);
            self.val_stack.truncate(vbase);
            return res;
        }

        let rhs = self.rule_value(head_const, ctor_name, rhs_node)?;
        if rhs == VAL_NONE {
            return Ok(VAL_NONE);
        }
        let vbase = self.val_stack.len();
        let v_args_start = self.rec(v).b as usize;
        for i in 0..prefix {
            self.val_stack.push(self.store.args[v_args_start + i]);
        }
        if nfields > 0 {
            let m_args_start = self.rec(mv).b as usize + ctor_params;
            for i in 0..nfields {
                self.val_stack.push(self.store.args[m_args_start + i]);
            }
        }
        for i in (major_idx + 1)..n {
            self.val_stack.push(self.store.args[v_args_start + i]);
        }
        let res = self.apply_from_stack(rhs, vbase)?;
        self.val_stack.truncate(vbase);
        Ok(res)
    }

    fn rule_value(&mut self, head_const: ValId, ctor_name: u32, rhs_node: u32) -> FResult<ValId> {
        let cr = self.rec(head_const);
        let rec_name = cr.a;
        let levels = cr.b;
        let k0 = pack_u64(rec_name, ctor_name);
        let h = mix_key96(k0, levels);
        let known = self.tables.rules.get(k0, levels, h);
        if known != VAL_NONE {
            return Ok(known);
        }
        let d = *self.decls.get(rec_name).unwrap();
        let plen = self.levels.list_slice(d.params_id).len();
        let ulen = self.levels.list_slice(levels).len();
        if plen != ulen {
            return Ok(VAL_NONE);
        }
        let sub = self.levels.intern_sub(d.params_id, levels);
        let v = self.eval(rhs_node, ENV_EMPTY, sub)?;
        self.tables.rules.put(k0, levels, h, v);
        Ok(v)
    }

    fn whnf_major(&mut self, nrules: usize, only_ctor: u32, m: ValId) -> FResult<ValId> {
        if self.probe_fuel >= 0 || nrules != 1 || self.deriving {
            return self.whnf(m);
        }
        let is_struct_like = self
            .constructors
            .get(only_ctor)
            .and_then(|c| self.structures.get(c.family))
            .map(|st| !st.recursive && !st.indexed)
            .unwrap_or(false);
        if !is_struct_like {
            return self.whnf(m);
        }
        let w = self.bounded_whnf(m, PROBE_BUDGET)?;
        if w != VAL_NONE {
            return Ok(w);
        }
        let expanded = self.struct_eta(only_ctor, m)?;
        if expanded != m {
            Ok(expanded)
        } else {
            self.whnf(m)
        }
    }

    fn major_view(&mut self, nrules: usize, only_ctor: u32, m: ValId) -> FResult<ValId> {
        if self.is_nat(m) {
            return self.nat_to_ctor(m);
        }
        if self.val_kind(m) == ValKind::Str {
            let exp = self.expand_string(self.rec(m).a)?;
            return self.whnf(exp);
        }
        let h = self.head_val(m);
        if self.val_kind(h) == ValKind::Const && self.constructors.contains(self.rec(h).a) {
            return Ok(m);
        }
        if nrules != 1 || (self.deriving && self.val_is_open(m)) {
            return Ok(m);
        }
        self.struct_eta(only_ctor, m)
    }

    fn nat_to_ctor(&mut self, m: ValId) -> FResult<ValId> {
        let r = self.rec(m);
        if r.kind() == ValKind::Nat {
            let n = r.nat_u64();
            if n == 0 {
                return Ok(self.mk_const(self.nat_zero, 0));
            }
            let succ = self.mk_const(self.nat_succ, 0);
            let pred = self.mk_nat(n - 1);
            return self.apply1(succ, pred);
        }
        let limbs = self.store.bignats.limbs(r.a as usize);
        if limbs.is_empty() {
            return Ok(self.mk_const(self.nat_zero, 0));
        }
        let pred_bn = BigNat::sub_u64_limbs(limbs, 1);
        let succ = self.mk_const(self.nat_succ, 0);
        let pred = self.mk_bignat(pred_bn);
        self.apply1(succ, pred)
    }

    pub fn struct_eta(&mut self, ctor: u32, m: ValId) -> FResult<ValId> {
        let Some(&cm) = self.constructors.get(ctor) else {
            return Ok(m);
        };
        let Some(&st) = self.structures.get(cm.family) else {
            return Ok(m);
        };
        if st.recursive || st.indexed {
            return Ok(m);
        }
        let ty = self.value_type(m)?;
        let ty_w = self.whnf(ty)?;
        let tk = self.val_kind(ty_w);
        if tk != ValKind::App && tk != ValKind::Const {
            return Ok(m);
        }
        let head = self.head_val(ty_w);
        let hr = self.rec(head);
        if hr.kind() != ValKind::Const || hr.a != cm.family {
            return Ok(m);
        }
        if self.is_prop(ty_w)? && !st.proof_eta {
            return Ok(m);
        }
        let np = cm.nparams as usize;
        let nf = cm.nfields as usize;
        if self.app_nargs(ty_w) != np {
            return Ok(m);
        }
        let total = np + nf;
        let mut stack = [0u32; 32];
        let mut heap: Vec<ValId> = Vec::new();
        let buf: &mut [ValId] = if total <= stack.len() {
            &mut stack[..total]
        } else {
            heap.resize(total, 0);
            &mut heap
        };
        if np > 0 {
            buf[..np].copy_from_slice(self.store.app_args(ty_w));
        }
        for i in 0..nf {
            buf[np + i] = self.mk_proj(cm.family, i as u32, m)?;
        }
        let c = self.mk_const(ctor, hr.b);
        self.apply_slice(c, buf)
    }

    fn ctor_when_k(&mut self, ctor: u32, m: ValId) -> FResult<ValId> {
        let Some(&cm) = self.constructors.get(ctor) else {
            return Ok(m);
        };
        let ty = self.value_type(m)?;
        let ty_w = self.whnf(ty)?;
        let head = self.head_val(ty_w);
        let hr = self.rec(head);
        if hr.kind() != ValKind::Const || hr.a != cm.family {
            return Ok(m);
        }
        let np = cm.nparams as usize;
        let nargs = self.app_nargs(ty_w);
        if nargs < np {
            return Ok(m);
        }
        let mut stack = [0u32; 16];
        let mut heap: Vec<ValId> = Vec::new();
        let params: &[ValId] = if np == 0 {
            &[]
        } else if np <= stack.len() {
            stack[..np].copy_from_slice(&self.store.app_args(ty_w)[..np]);
            &stack[..np]
        } else {
            heap.extend_from_slice(&self.store.app_args(ty_w)[..np]);
            &heap
        };
        let c = self.mk_const(ctor, hr.b);
        let candidate = self.apply_slice(c, params)?;
        let cand_ty = self.value_type(candidate)?;
        if self.def_eq(ty_w, cand_ty)? {
            Ok(candidate)
        } else {
            Ok(m)
        }
    }

    /// Run `whnf(v)` with a bounded step budget. Returns `VAL_NONE` if budget exhausted.
    pub fn bounded_whnf(&mut self, v: ValId, limit: i64) -> FResult<ValId> {
        if self.fuel <= 1 {
            return Ok(VAL_NONE);
        }
        let budget = (self.fuel - 1).min(limit);
        let outer_fuel = self.fuel;
        let saved_probe = self.probe_fuel;
        let saved_exhausted = self.probe_exhausted;
        let saved_depth = self.depth;
        let saved_vstack = self.val_stack.len();
        let saved_estack = self.expr_stack.len();
        let saved_sstack = self.succ_stack.len();
        self.fuel = budget;
        self.probe_fuel = if saved_probe >= 0 {
            saved_probe
        } else {
            outer_fuel
        };
        self.probe_exhausted = false;
        let res = self.whnf(v);
        let spent = budget - self.fuel;
        self.fuel = outer_fuel - spent;
        self.probe_fuel = saved_probe;
        self.restore_depth(saved_depth);
        let exhausted = self.probe_exhausted;
        self.probe_exhausted = saved_exhausted;
        match res {
            Ok(w) => Ok(w),
            Err(_) if exhausted => {
                self.val_stack.truncate(saved_vstack);
                self.expr_stack.truncate(saved_estack);
                self.succ_stack.truncate(saved_sstack);
                Ok(VAL_NONE)
            }
            Err(e) => Err(e),
        }
    }

    /// Full weak head normal form (whnf_core + Nat arithmetic + derived rules + delta unfolding).
    #[inline(always)]
    pub fn whnf(&mut self, v: ValId) -> FResult<ValId> {
        let r = self.rec(v);
        match r.kind() {
            ValKind::App => {
                let hr = self.rec(r.a);
                match hr.kind() {
                    ValKind::Const => {
                        let hc = self.head_class(hr.a);
                        if hc == HC_INERT || hc == HC_NAT_ZERO {
                            return Ok(v);
                        }
                    }
                    ValKind::Var => {
                        if !hr.has_let_val() {
                            return Ok(v);
                        }
                    }
                    ValKind::Proj => {}
                    _ => return Ok(v),
                }
            }
            ValKind::Const => {
                let hc = self.head_class(r.a);
                if hc == HC_INERT || hc == HC_REC || hc == HC_NAT_SUCC {
                    return Ok(v);
                }
            }
            ValKind::Proj => {}
            ValKind::Delayed => {
                let f = self.force(v)?;
                return self.whnf(f);
            }
            ValKind::Var => {
                return if r.has_let_val() {
                    self.whnf(r.c)
                } else {
                    Ok(v)
                };
            }
            _ => return Ok(v),
        }
        if !self.nomemo {
            let known = self.store.get_whnf(v);
            if known != VAL_NONE {
                return Ok(known);
            }
        }
        self.whnf_slow(v)
    }

    #[inline(never)]
    fn whnf_slow(&mut self, v: ValId) -> FResult<ValId> {
        let base = self.val_stack.len();
        let res = match self.whnf_loop::<false>(v) {
            Ok(t) => t,
            Err(e) => {
                self.val_stack.truncate(base);
                return Err(e);
            }
        };
        if !self.nomemo {
            for i in base..self.val_stack.len() {
                let x = unsafe { *self.val_stack.get_unchecked(i) };
                self.store.set_whnf(x, res);
                if x != res {
                    self.store.uf_union_into(x, res);
                }
            }
        }
        self.val_stack.truncate(base);
        Ok(res)
    }

    /// Specialized WHNF reduction loop using `head_class` O(1) dispatch.
    /// Pushes visited reducible aliases onto `self.val_stack` for the caller to settle.
    fn whnf_loop<const STOP_SUCC: bool>(&mut self, mut t: ValId) -> FResult<ValId> {
        loop {
            self.tick()?;
            let r = self.rec(t);
            match r.kind() {
                ValKind::App => {
                    let hr = self.rec(r.a);
                    match hr.kind() {
                        ValKind::Const => {
                            let hc = self.head_class(hr.a);
                            if hc == HC_INERT || hc == HC_NAT_ZERO {
                                return Ok(t);
                            }
                            if !self.nomemo {
                                let known = self.store.get_whnf(t);
                                if known != VAL_NONE {
                                    return Ok(known);
                                }
                            }
                            if STOP_SUCC && hc == HC_NAT_SUCC && r.d() == 1 {
                                return Ok(t);
                            }
                            self.val_stack.push(t);
                            match hc {
                                HC_DEF => {
                                    let unfolded = self.unfold_step_whnf(t, hr.a, hr.b)?;
                                    if unfolded == VAL_NONE {
                                        return Ok(t);
                                    }
                                    t = unfolded;
                                }
                                HC_REC => {
                                    let core = self.app_core(t)?;
                                    if core == t {
                                        return Ok(t);
                                    }
                                    t = core;
                                }
                                HC_NAT_SUCC => {
                                    if r.d() == 1 {
                                        if let Some(n) = self.reduce_succ(t)? {
                                            return Ok(n);
                                        }
                                    }
                                    return Ok(t);
                                }
                                HC_NAT_OP => {
                                    if r.d() == 2 {
                                        if let Some(n) = self.reduce_nat_binop(hr.a, t)? {
                                            return Ok(n);
                                        }
                                        if self.deriving && self.val_is_open(t) {
                                            self.val_stack.pop();
                                            return Ok(t);
                                        }
                                    }
                                    let unfolded = self.unfold_step(t)?;
                                    if unfolded == VAL_NONE {
                                        return Ok(t);
                                    }
                                    t = unfolded;
                                }
                                _ => return Ok(t),
                            }
                        }
                        ValKind::Proj => {
                            if !self.nomemo {
                                let known = self.store.get_whnf(t);
                                if known != VAL_NONE {
                                    return Ok(known);
                                }
                            }
                            self.val_stack.push(t);
                            let core = self.app_core(t)?;
                            if core == t {
                                return Ok(t);
                            }
                            t = core;
                        }
                        ValKind::Var => {
                            if !hr.has_let_val() {
                                return Ok(t);
                            }
                            if !self.nomemo {
                                let known = self.store.get_whnf(t);
                                if known != VAL_NONE {
                                    return Ok(known);
                                }
                            }
                            self.val_stack.push(t);
                            let core = self.app_core(t)?;
                            if core == t {
                                return Ok(t);
                            }
                            t = core;
                        }
                        _ => return Ok(t),
                    }
                }
                ValKind::Const => {
                    let hc = self.head_class(r.a);
                    if hc == HC_INERT || hc == HC_REC || hc == HC_NAT_SUCC {
                        return Ok(t);
                    }
                    if !self.nomemo {
                        let known = self.store.get_whnf(t);
                        if known != VAL_NONE {
                            return Ok(known);
                        }
                    }
                    self.val_stack.push(t);
                    if hc == HC_NAT_ZERO {
                        return Ok(self.mk_nat(0));
                    }
                    let unfolded = self.unfold_step(t)?;
                    if unfolded == VAL_NONE {
                        return Ok(t);
                    }
                    t = unfolded;
                }
                ValKind::Proj => {
                    if !self.nomemo {
                        let known = self.store.get_whnf(t);
                        if known != VAL_NONE {
                            return Ok(known);
                        }
                    }
                    self.val_stack.push(t);
                    let core = self.proj_core(t)?;
                    if core == t {
                        return Ok(t);
                    }
                    t = core;
                }
                ValKind::Delayed => {
                    t = self.force(t)?;
                }
                ValKind::Var if r.has_let_val() => {
                    t = r.c;
                }
                _ => return Ok(t),
            }
        }
    }

    #[inline(always)]
    fn is_nat_succ_app(&self, v: ValId) -> bool {
        if self.nat_succ == 0 {
            return false;
        }
        let r = self.rec(v);
        r.kind() == ValKind::App && r.d() == 1 && {
            let hr = self.rec(r.a);
            hr.kind() == ValKind::Const && hr.a == self.nat_succ
        }
    }

    /// Eager WHNF unfolding for applied `HC_DEF` heads: fires all compiled derived rules
    /// (including those reducing directly to a `Rec` head) without polluting `store.unfold`.
    #[inline]
    fn unfold_step_whnf(&mut self, v: ValId, name: u32, levels: u32) -> FResult<ValId> {
        self.unfold_step_resolved::<true>(v, name, levels, true)
    }

    #[inline]
    fn unfold_step_resolved<const ALLOW_REC_JUMP: bool>(
        &mut self,
        v: ValId,
        name: u32,
        levels: u32,
        is_app: bool,
    ) -> FResult<ValId> {
        if !ALLOW_REC_JUMP && !self.nomemo {
            let cached = self.store.get_unfold(v);
            if cached != UNFOLD_NONE {
                return Ok(if cached == UNFOLD_NO {
                    VAL_NONE
                } else {
                    cached
                });
            }
        }
        let Some(&decl) = self.decls.get(name) else {
            return Ok(VAL_NONE);
        };
        if decl.body == 0 {
            if !self.nomemo {
                self.store.set_unfold(v, UNFOLD_NO);
            }
            return Ok(VAL_NONE);
        }
        if is_app && !self.deriving && !self.is_scratch {
            if let Some(fired) = self.try_fire_or_derive(name, levels, v, decl, ALLOW_REC_JUMP)? {
                if ALLOW_REC_JUMP {
                    return Ok(fired);
                }
                let fh = self.rec(self.head_val(fired));
                let is_rec_jump = fh.kind() == ValKind::Const && self.head_class(fh.a) == HC_REC;
                if !is_rec_jump {
                    if !self.nomemo {
                        self.store.set_unfold(v, fired);
                        if fired != v {
                            self.store.uf_union_into(v, fired);
                        }
                    }
                    return Ok(fired);
                }
            }
        }
        if ALLOW_REC_JUMP && !self.nomemo {
            let cached = self.store.get_unfold(v);
            if cached != UNFOLD_NONE {
                return Ok(if cached == UNFOLD_NO {
                    VAL_NONE
                } else {
                    cached
                });
            }
        }
        let res = self.unfold_plain(v, decl, levels)?;
        if !self.nomemo {
            if res == VAL_NONE {
                self.store.set_unfold(v, UNFOLD_NO);
            } else {
                self.store.set_unfold(v, res);
                if res != v {
                    self.store.uf_union_into(v, res);
                }
            }
        }
        Ok(res)
    }

    /// Perform a single delta unfolding step on `v` (used by `conv::def_eq_unfold` and as WHNF
    /// fallback). Fires compiled derived rules EXCEPT when the derived result jumps past an
    /// intermediate definition directly into a recursor (`HC_REC`), which would violate lazy
    /// delta-height ordering and force eager WHNF on open major premises (e.g. `Bool.not` ->
    /// `Bool.rec` in `bv_decide` proofs).
    pub fn unfold_step(&mut self, v: ValId) -> FResult<ValId> {
        let k = self.val_kind(v);
        if k != ValKind::Const && k != ValKind::App {
            return Ok(VAL_NONE);
        }
        let h = self.head_val(v);
        let hr = self.rec(h);
        if hr.kind() != ValKind::Const {
            return Ok(VAL_NONE);
        }
        let name = hr.a;
        let hc = self.head_class(name);
        if hc != HC_DEF && hc != HC_NAT_OP {
            return Ok(VAL_NONE);
        }
        self.unfold_step_resolved::<false>(v, name, hr.b, k == ValKind::App)
    }

    /// Plain delta unfolding without derived rules.
    pub fn unfold_plain(&mut self, v: ValId, decl: Declaration, levels: u32) -> FResult<ValId> {
        let plen = self.levels.list_slice(decl.params_id).len();
        let ulen = self.levels.list_slice(levels).len();
        if plen != ulen {
            return Ok(VAL_NONE);
        }
        let sub = self.levels.intern_sub(decl.params_id, levels);
        if self.val_kind(v) == ValKind::Const {
            return self.eval(decl.body, ENV_EMPTY, sub);
        }
        // Walk-first lambda telescope fusion: peel leading lambdas before touching `tables.envs`.
        // - `Bound` bodies (id/const/projection/coercion wrappers) return the argument in O(1) with ZERO env allocation!
        // - Closed bodies skip `push_env` entirely.
        // - Open bodies with `support_sat <= 64` push only the exact `fact_mask(body)` live suffix,
        //   skipping unused type/proof parameters and maximizing `tables.evals` cache sharing!
        let nargs = self.app_nargs(v);
        let mut body = decl.body;
        let mut bn = self.node(body);
        let mut consumed = 0usize;
        while consumed < nargs && bn.tag == crate::ast::TermTag::Lam {
            consumed += 1;
            body = bn.b;
            bn = self.node(body);
        }
        if consumed > 0 {
            self.fuel -= consumed as i64;
            if crate::error::unlikely(self.fuel <= 0) {
                self.tick()?;
            }
        }
        let arg_start = self.rec(v).b as usize;
        let val = if bn.tag == crate::ast::TermTag::Bound && (bn.a as usize) < consumed {
            unsafe {
                *self
                    .store
                    .args
                    .get_unchecked(arg_start + (consumed - 1 - bn.a as usize))
            }
        } else if bn.is_closed() {
            self.eval_with_node(body, bn, ENV_EMPTY, sub)?
        } else {
            let mut env = ENV_EMPTY;
            let sup = bn.support_sat as usize;
            if sup <= consumed && sup <= 64 {
                let mask = self.fact_mask(body);
                let first = consumed - sup;
                for j in first..consumed {
                    let db = consumed - 1 - j;
                    let a = if (mask & (1u64 << db)) != 0 {
                        unsafe { *self.store.args.get_unchecked(arg_start + j) }
                    } else {
                        crate::value::VAL_UNUSED
                    };
                    env = self.push_env(env, a);
                }
            } else {
                for j in 0..consumed {
                    let arg = unsafe { *self.store.args.get_unchecked(arg_start + j) };
                    env = self.push_env(env, arg);
                }
            }
            self.eval_with_node(body, bn, env, sub)?
        };
        if consumed == nargs {
            Ok(val)
        } else {
            let vbase = self.val_stack.len();
            self.val_stack
                .extend_from_slice(&self.store.args[arg_start + consumed..arg_start + nargs]);
            let res = self.apply_from_stack(val, vbase);
            self.val_stack.truncate(vbase);
            res
        }
    }

    #[inline(always)]
    fn add_nat_u64(&mut self, base: u64, count: u64) -> ValId {
        match base.checked_add(count) {
            Some(s) => self.mk_nat(s),
            None => self.mk_bignat(BigNat::from_u128(base as u128 + count as u128)),
        }
    }

    /// Memoize all stuck intermediate `Nat.succ` nodes so repeated WHNF calls on suffixes are O(1)!
    #[inline]
    fn memo_succ_chain_stuck(&mut self, sbase: usize) {
        if !self.nomemo && !self.deriving {
            for i in sbase..self.succ_stack.len() {
                let u = unsafe { *self.succ_stack.get_unchecked(i) };
                self.store.set_whnf(u, u);
            }
        }
    }

    /// Memoize skip-checkpoints (every 32nd node) on long numeral `Nat.succ^N(base)` chains,
    /// bounding repeated WHNF suffix lookups to <= 31 steps with negligible memory overhead!
    #[inline]
    fn memo_succ_chain_nat(&mut self, sbase: usize, base_n: u64, count: u64) {
        if self.nomemo || self.deriving {
            return;
        }
        let len = self.succ_stack.len() - sbase;
        if len < 32 {
            return;
        }
        // succ_stack[sbase + j] has value `base_n + (count - 1 - j)` = `base_n + (len - j)`
        let mut j = len;
        while j >= 32 {
            j -= 32;
            let u = unsafe { *self.succ_stack.get_unchecked(sbase + j) };
            let delta = (count - 1) - (j as u64);
            if let Some(s) = base_n.checked_add(delta) {
                let nv = self.mk_nat(s);
                self.store.set_whnf(u, nv);
            }
        }
    }

    /// Iteratively reduce `Nat.succ^k(x)` without quadratic re-walking or uncached `whnf_slow` churn.
    fn reduce_succ(&mut self, v: ValId) -> FResult<Option<ValId>> {
        let mut cur = self.store.app_arg(v, 0);
        // Ultra-fast 1-step path for `Nat.succ <Nat>`
        let cr0 = self.rec(cur);
        if cr0.kind() == ValKind::Nat {
            return Ok(Some(self.add_nat_u64(cr0.nat_u64(), 1)));
        }
        let mut count = 1u64;
        let sbase = self.succ_stack.len();
        loop {
            let cr = self.rec(cur);
            match cr.kind() {
                ValKind::Nat => {
                    let base_n = cr.nat_u64();
                    let res = self.add_nat_u64(base_n, count);
                    self.memo_succ_chain_nat(sbase, base_n, count);
                    self.succ_stack.truncate(sbase);
                    return Ok(Some(res));
                }
                ValKind::BigNat => {
                    let bn = BigNat::add_u64_limbs(self.store.bignats.limbs(cr.a as usize), count);
                    self.succ_stack.truncate(sbase);
                    return Ok(Some(self.mk_bignat(bn)));
                }
                ValKind::Const => {
                    let hc = self.head_class(cr.a);
                    if hc == HC_NAT_ZERO {
                        let res = self.mk_nat(count);
                        self.memo_succ_chain_nat(sbase, 0, count);
                        self.succ_stack.truncate(sbase);
                        return Ok(Some(res));
                    }
                    if hc == HC_INERT || hc == HC_REC || hc == HC_NAT_SUCC {
                        self.memo_succ_chain_stuck(sbase);
                        self.succ_stack.truncate(sbase);
                        return Ok(None);
                    }
                    if !self.nomemo {
                        let known = self.store.get_whnf(cur);
                        if known != VAL_NONE {
                            return self.finish_succ_known(known, count, sbase);
                        }
                    }
                }
                ValKind::App => {
                    if !self.nomemo {
                        let known = self.store.get_whnf(cur);
                        if known != VAL_NONE {
                            return self.finish_succ_known(known, count, sbase);
                        }
                    }
                    let hr = self.rec(cr.a);
                    match hr.kind() {
                        ValKind::Const => {
                            let hc = self.head_class(hr.a);
                            if hc == HC_NAT_SUCC && cr.d() == 1 {
                                if (count & 63) == 0 {
                                    self.tick()?;
                                }
                                self.succ_stack.push(cur);
                                count += 1;
                                cur = self.store.app_arg(cur, 0);
                                continue;
                            }
                            if hc == HC_INERT || hc == HC_NAT_ZERO {
                                self.memo_succ_chain_stuck(sbase);
                                self.succ_stack.truncate(sbase);
                                return Ok(None);
                            }
                        }
                        ValKind::Var if !hr.has_let_val() => {
                            self.memo_succ_chain_stuck(sbase);
                            self.succ_stack.truncate(sbase);
                            return Ok(None);
                        }
                        ValKind::Proj | ValKind::Var => {}
                        _ => {
                            self.memo_succ_chain_stuck(sbase);
                            self.succ_stack.truncate(sbase);
                            return Ok(None);
                        }
                    }
                }
                ValKind::Proj => {
                    if !self.nomemo {
                        let known = self.store.get_whnf(cur);
                        if known != VAL_NONE {
                            return self.finish_succ_known(known, count, sbase);
                        }
                    }
                }
                ValKind::Delayed => {
                    cur = self.force(cur)?;
                    continue;
                }
                ValKind::Var => {
                    if cr.has_let_val() {
                        cur = cr.c;
                        continue;
                    }
                    self.memo_succ_chain_stuck(sbase);
                    self.succ_stack.truncate(sbase);
                    return Ok(None);
                }
                _ => {
                    self.memo_succ_chain_stuck(sbase);
                    self.succ_stack.truncate(sbase);
                    return Ok(None);
                }
            }
            // General case: reduce `cur` stopping at `Nat.succ` and settle non-succ aliases!
            let vbase = self.val_stack.len();
            let w = match self.whnf_loop::<true>(cur) {
                Ok(w) => w,
                Err(e) => {
                    self.val_stack.truncate(vbase);
                    self.succ_stack.truncate(sbase);
                    return Err(e);
                }
            };
            if self.is_nat_succ_app(w) {
                self.val_stack.truncate(vbase);
                if !self.nomemo {
                    let known = self.store.get_whnf(w);
                    if known != VAL_NONE {
                        return self.finish_succ_known(known, count, sbase);
                    }
                }
                self.succ_stack.push(w);
                count += 1;
                cur = self.store.app_arg(w, 0);
            } else {
                if !self.nomemo {
                    for i in vbase..self.val_stack.len() {
                        let x = unsafe { *self.val_stack.get_unchecked(i) };
                        self.store.set_whnf(x, w);
                    }
                }
                self.val_stack.truncate(vbase);
                return self.finish_succ_known(w, count, sbase);
            }
        }
    }

    #[inline(always)]
    fn finish_succ_known(&mut self, w: ValId, count: u64, sbase: usize) -> FResult<Option<ValId>> {
        let wr = self.rec(w);
        if wr.kind() == ValKind::Nat {
            let base_n = wr.nat_u64();
            let res = self.add_nat_u64(base_n, count);
            self.memo_succ_chain_nat(sbase, base_n, count);
            self.succ_stack.truncate(sbase);
            Ok(Some(res))
        } else if wr.kind() == ValKind::BigNat {
            let bn = BigNat::add_u64_limbs(self.store.bignats.limbs(wr.a as usize), count);
            self.succ_stack.truncate(sbase);
            Ok(Some(self.mk_bignat(bn)))
        } else if wr.kind() == ValKind::Const && wr.a == self.nat_zero {
            let res = self.mk_nat(count);
            self.memo_succ_chain_nat(sbase, 0, count);
            self.succ_stack.truncate(sbase);
            Ok(Some(res))
        } else {
            self.memo_succ_chain_stuck(sbase);
            self.succ_stack.truncate(sbase);
            Ok(None)
        }
    }

    #[inline]
    fn reduce_nat_binop(&mut self, name: u32, v: ValId) -> FResult<Option<ValId>> {
        let Some(&op) = self.native_nat_ops.get(name) else {
            return Ok(None);
        };
        let a = self.store.app_arg(v, 0);
        let b = self.store.app_arg(v, 1);

        // Fused bitfield extraction: `Nat.land (x >>> k) mask` or `Nat.mod (x >>> k) m`!
        if matches!(op, NatOp::Land | NatOp::Mod) {
            if let Some(fused) = self.try_fused_shift_extract(op, a, b)? {
                return Ok(Some(fused));
            }
        }

        let wa = self.whnf(a)?;
        if !self.is_nat(wa) {
            return Ok(None);
        }
        let wb = self.whnf(b)?;
        if !self.is_nat(wb) {
            return Ok(None);
        }
        self.eval_nat_op(op, wa, wb)
    }

    /// Reduce certified Nat operations and `Nat.zero` / `Nat.succ` constructor forms.
    pub fn reduce_nat(&mut self, v: ValId) -> FResult<Option<ValId>> {
        let r = self.rec(v);
        match r.kind() {
            ValKind::Const => {
                if self.head_class(r.a) == HC_NAT_ZERO {
                    Ok(Some(self.mk_nat(0)))
                } else {
                    Ok(None)
                }
            }
            ValKind::App => {
                let hr = self.rec(r.a);
                if hr.kind() != ValKind::Const {
                    return Ok(None);
                }
                match self.head_class(hr.a) {
                    HC_NAT_SUCC if r.d() == 1 => self.reduce_succ(v),
                    HC_NAT_OP if r.d() == 2 => self.reduce_nat_binop(hr.a, v),
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    #[inline(never)]
    fn try_fused_shift_extract(&mut self, op: NatOp, a: ValId, b: ValId) -> FResult<Option<ValId>> {
        // Check if `a` is unreduced `Nat.shiftRight x k` (with whnf_core)
        let ac = self.whnf_core(a)?;
        let ar = self.rec(ac);
        if ar.kind() != ValKind::App || ar.d() != 2 {
            return Ok(None);
        }
        let ahr = self.rec(ar.a);
        if ahr.kind() != ValKind::Const
            || self.native_nat_ops.get(ahr.a) != Some(&NatOp::ShiftRight)
        {
            return Ok(None);
        }
        let wb = self.whnf(b)?;
        let rb = self.rec(wb);
        if rb.kind() != ValKind::Nat {
            return Ok(None);
        }
        let mask_or_mod = rb.nat_u64();
        let mask = match op {
            NatOp::Land => mask_or_mod,
            NatOp::Mod => {
                if mask_or_mod == 0 || !mask_or_mod.is_power_of_two() {
                    return Ok(None);
                }
                mask_or_mod - 1
            }
            _ => return Ok(None),
        };
        let x_arg = self.store.app_arg(ac, 0);
        let k_arg = self.store.app_arg(ac, 1);
        let wx = self.whnf(x_arg)?;
        if !self.is_nat(wx) {
            return Ok(None);
        }
        let wk = self.whnf(k_arg)?;
        let kr = self.rec(wk);
        if kr.kind() != ValKind::Nat {
            if kr.kind() == ValKind::BigNat {
                return Ok(Some(self.mk_nat(0)));
            }
            return Ok(None);
        }
        let shift = kr.nat_u64();
        let xr = self.rec(wx);
        let low64 = if xr.kind() == ValKind::Nat {
            if shift >= 64 {
                0
            } else {
                xr.nat_u64() >> shift
            }
        } else {
            let limbs = self.store.bignats.limbs(xr.a as usize);
            let w = (shift / 64) as usize;
            if w >= limbs.len() {
                0
            } else {
                let bshift = (shift % 64) as u32;
                if bshift == 0 {
                    limbs[w]
                } else {
                    let lo = limbs[w] >> bshift;
                    let hi = if w + 1 < limbs.len() {
                        limbs[w + 1] << (64 - bshift)
                    } else {
                        0
                    };
                    lo | hi
                }
            }
        };
        Ok(Some(self.mk_nat(low64 & mask)))
    }

    fn eval_nat_op(&mut self, op: NatOp, wa: ValId, wb: ValId) -> FResult<Option<ValId>> {
        let ra = self.rec(wa);
        let rb = self.rec(wb);
        // Fast path: both operands fit in u64!
        if ra.kind() == ValKind::Nat && rb.kind() == ValKind::Nat {
            let x = ra.nat_u64();
            let y = rb.nat_u64();
            match op {
                NatOp::Add => {
                    return Ok(Some(match x.checked_add(y) {
                        Some(s) => self.mk_nat(s),
                        None => self.mk_bignat(BigNat::from_u128(x as u128 + y as u128)),
                    }));
                }
                NatOp::Sub => return Ok(Some(self.mk_nat(x.saturating_sub(y)))),
                NatOp::Mul => {
                    return Ok(Some(match x.checked_mul(y) {
                        Some(p) => self.mk_nat(p),
                        None => self.mk_bignat(BigNat::from_u128(x as u128 * y as u128)),
                    }));
                }
                NatOp::Div => return Ok(Some(self.mk_nat(x.checked_div(y).unwrap_or(0)))),
                NatOp::Mod => return Ok(Some(self.mk_nat(if y == 0 { x } else { x % y }))),
                NatOp::Gcd => {
                    let mut a = x;
                    let mut b = y;
                    while b != 0 {
                        let r = a % b;
                        a = b;
                        b = r;
                    }
                    return Ok(Some(self.mk_nat(a)));
                }
                NatOp::Beq => {
                    let c = if x == y {
                        self.bool_true
                    } else {
                        self.bool_false
                    };
                    return Ok(Some(self.mk_const(c, 0)));
                }
                NatOp::Ble => {
                    let c = if x <= y {
                        self.bool_true
                    } else {
                        self.bool_false
                    };
                    return Ok(Some(self.mk_const(c, 0)));
                }
                NatOp::Land => return Ok(Some(self.mk_nat(x & y))),
                NatOp::Lor => return Ok(Some(self.mk_nat(x | y))),
                NatOp::Xor => return Ok(Some(self.mk_nat(x ^ y))),
                NatOp::ShiftRight => {
                    return Ok(Some(self.mk_nat(if y >= 64 { 0 } else { x >> y })));
                }
                NatOp::ShiftLeft => {
                    if x == 0 || y == 0 {
                        return Ok(Some(self.mk_nat(x)));
                    }
                    let bits = (64 - x.leading_zeros() as u64).saturating_add(y);
                    if bits <= 64 {
                        return Ok(Some(self.mk_nat(x << y)));
                    }
                    if bits > MAX_NAT_BITS {
                        return Ok(None);
                    }
                    return Ok(Some(self.mk_bignat(BigNat::from_u64(x).shl(y as usize))));
                }
                NatOp::Pow => {
                    if y == 0 {
                        return Ok(Some(self.mk_nat(1)));
                    }
                    if x <= 1 {
                        return Ok(Some(self.mk_nat(x)));
                    }
                    let bits = (64 - x.leading_zeros() as u64).saturating_mul(y);
                    if bits > MAX_NAT_BITS {
                        return Ok(None);
                    }
                    if y <= 63 {
                        if let Some(p) = x.checked_pow(y as u32) {
                            return Ok(Some(self.mk_nat(p)));
                        }
                    }
                    return Ok(Some(self.mk_bignat(BigNat::from_u64(x).pow(y))));
                }
            }
        }
        // Fast zero-copy mixed (BigNat, u64) and (u64, BigNat) paths!
        if ra.kind() == ValKind::BigNat && rb.kind() == ValKind::Nat {
            let y = rb.nat_u64();
            let limbs = self.store.bignats.limbs(ra.a as usize);
            match op {
                NatOp::Add => {
                    let r = BigNat::add_u64_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Sub => {
                    let r = BigNat::sub_u64_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Mul => {
                    let r = BigNat::mul_u64_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Div => {
                    let r = BigNat::div_u64_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Land => {
                    let lo = limbs[0];
                    return Ok(Some(self.mk_nat(lo & y)));
                }
                NatOp::Lor => {
                    let r = BigNat::bitor_u64_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Xor => {
                    let r = BigNat::bitxor_u64_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Mod => {
                    if y == 0 {
                        return Ok(Some(wa));
                    }
                    if y.is_power_of_two() {
                        let lo = limbs[0];
                        return Ok(Some(self.mk_nat(lo & (y - 1))));
                    }
                    let dv = y as u128;
                    let mut rem = 0u128;
                    for &l in limbs.iter().rev() {
                        rem = ((rem << 64) | (l as u128)) % dv;
                    }
                    return Ok(Some(self.mk_nat(rem as u64)));
                }
                NatOp::Beq => return Ok(Some(self.mk_const(self.bool_false, 0))),
                NatOp::Ble => return Ok(Some(self.mk_const(self.bool_false, 0))),
                NatOp::ShiftRight => {
                    let r = BigNat::shr_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::ShiftLeft => {
                    if y == 0 {
                        return Ok(Some(wa));
                    }
                    if BigNat::bit_len_limbs(limbs).saturating_add(y) > MAX_NAT_BITS {
                        return Ok(None);
                    }
                    let r = BigNat::shl_limbs(limbs, y as usize);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Pow => {
                    if y == 0 {
                        return Ok(Some(self.mk_nat(1)));
                    }
                    if y == 1 {
                        return Ok(Some(wa));
                    }
                    if BigNat::bit_len_limbs(limbs).saturating_mul(y) > MAX_NAT_BITS {
                        return Ok(None);
                    }
                    let r = BigNat::pow_limbs(limbs, y);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Gcd => {
                    if y == 0 {
                        return Ok(Some(wa));
                    }
                    let dv = y as u128;
                    let mut rem = 0u128;
                    for &l in limbs.iter().rev() {
                        rem = ((rem << 64) | (l as u128)) % dv;
                    }
                    let mut a = y;
                    let mut b = rem as u64;
                    while b != 0 {
                        let t = a % b;
                        a = b;
                        b = t;
                    }
                    return Ok(Some(self.mk_nat(a)));
                }
            }
        } else if ra.kind() == ValKind::Nat && rb.kind() == ValKind::BigNat {
            let x = ra.nat_u64();
            let limbs = self.store.bignats.limbs(rb.a as usize);
            match op {
                NatOp::Add => {
                    let r = BigNat::add_u64_limbs(limbs, x);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Mul => {
                    let r = BigNat::mul_u64_limbs(limbs, x);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Land => {
                    let lo = limbs[0];
                    return Ok(Some(self.mk_nat(x & lo)));
                }
                NatOp::Lor => {
                    let r = BigNat::bitor_u64_limbs(limbs, x);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Xor => {
                    let r = BigNat::bitxor_u64_limbs(limbs, x);
                    return Ok(Some(self.mk_bignat(r)));
                }
                NatOp::Beq => return Ok(Some(self.mk_const(self.bool_false, 0))),
                NatOp::Ble => return Ok(Some(self.mk_const(self.bool_true, 0))),
                NatOp::Mod => return Ok(Some(wa)),
                NatOp::Div => return Ok(Some(self.mk_nat(0))),
                NatOp::Sub => return Ok(Some(self.mk_nat(0))),
                NatOp::ShiftRight => return Ok(Some(self.mk_nat(0))),
                NatOp::ShiftLeft => {
                    if x == 0 {
                        return Ok(Some(self.mk_nat(0)));
                    }
                    return Ok(None);
                }
                NatOp::Pow => {
                    if x <= 1 {
                        return Ok(Some(self.mk_nat(x)));
                    }
                    return Ok(None);
                }
                NatOp::Gcd => {
                    if x == 0 {
                        return Ok(Some(wb));
                    }
                    let dv = x as u128;
                    let mut rem = 0u128;
                    for &l in limbs.iter().rev() {
                        rem = ((rem << 64) | (l as u128)) % dv;
                    }
                    let mut a = x;
                    let mut b = rem as u64;
                    while b != 0 {
                        let t = a % b;
                        a = b;
                        b = t;
                    }
                    return Ok(Some(self.mk_nat(a)));
                }
            }
        }
        // Zero-copy (BigNat, BigNat) path: borrow directly from `self.store.bignats`!
        let xa = ra.a as usize;
        let yb = rb.a as usize;
        let la = self.store.bignats.limbs(xa);
        let lb = self.store.bignats.limbs(yb);
        match op {
            NatOp::Add => {
                let r = BigNat::add_limbs(la, lb);
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Sub => {
                let r = BigNat::sub_sat_limbs(la, lb);
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Mul => {
                let r = BigNat::mul_limbs(la, lb);
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Div => {
                let r = if let Some(shift) = BigNat::is_power_of_two_limbs(lb) {
                    BigNat::shr_limbs(la, shift as u64)
                } else {
                    BigNat::div_rem_limbs(la, lb).0
                };
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Mod => {
                let r = if let Some(shift) = BigNat::is_power_of_two_limbs(lb) {
                    BigNat::mask_low_bits_limbs(la, shift)
                } else {
                    BigNat::div_rem_limbs(la, lb).1
                };
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Gcd => {
                let r = BigNat::gcd_limbs(la, lb);
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Beq => {
                let eq = xa == yb || la == lb;
                let c = if eq { self.bool_true } else { self.bool_false };
                Ok(Some(self.mk_const(c, 0)))
            }
            NatOp::Ble => {
                let le = xa == yb || BigNat::cmp_limbs(la, lb) != std::cmp::Ordering::Greater;
                let c = if le { self.bool_true } else { self.bool_false };
                Ok(Some(self.mk_const(c, 0)))
            }
            NatOp::Land => {
                let r = BigNat::bitand_limbs(la, lb);
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Lor => {
                let r = BigNat::bitor_limbs(la, lb);
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::Xor => {
                let r = BigNat::bitxor_limbs(la, lb);
                Ok(Some(self.mk_bignat(r)))
            }
            NatOp::ShiftRight => Ok(Some(self.mk_nat(0))),
            NatOp::ShiftLeft => Ok(None),
            NatOp::Pow => Ok(None),
        }
    }

    /// Expand a string literal into `String.ofList [Char.ofNat c0, ...]`, validating string primitives first.
    pub fn expand_string(&mut self, lit_idx: u32) -> FResult<ValId> {
        let ops = match self.ensure_string_ops() {
            Ok(ops) => ops,
            Err(v) => return Err(self.fail(v)),
        };
        let [_, chars, nil, cons, ofnat, oflist] = ops;
        let char_val = self.mk_const(chars, 0);
        let us = self.levels.intern_list(&[LEVEL_ZERO]);
        let nil_c = self.mk_const(nil, us);
        let mut xs = self.apply1(nil_c, char_val)?;
        let cons_c = self.mk_const(cons, us);
        let push_char = self.apply1(cons_c, char_val)?;
        let to_char = self.mk_const(ofnat, 0);
        let text_chars: Vec<u32> = self.literals[lit_idx as usize]
            .chars()
            .rev()
            .map(|c| c as u32)
            .collect();
        for cp in text_chars {
            let n = self.mk_nat(cp as u64);
            let ch = self.apply1(to_char, n)?;
            xs = self.apply_slice(push_char, &[ch, xs])?;
        }
        let oflist_c = self.mk_const(oflist, 0);
        self.apply1(oflist_c, xs)
    }
}
