use crate::ast::{Declaration, TermTag, HINT_ABBREV, HINT_OPAQUE};
use crate::env::{ordered_pair, pack_u64, Kernel, CHEAP_PROBE_BUDGET, HC_NAT_OP, PROBE_BUDGET};
use crate::error::FResult;
use crate::tables::mix_key;
use crate::value::{EnvId, ValId, ValKind, ValRec, ENV_EMPTY, VAL_NONE};

const SAME_FUEL: u32 = 512;
const PAST_CAP: usize = 4;
// Negative `def_eq` verdicts store `self.decl_epoch as u64` (`1..=u32::MAX`) so they expire in
// O(1) at every declaration boundary without zeroing the hash table. Positive equalities live in
// `Store::uf_parent` (Union-Find E-classes) for O(α(n)) transitivity and congruence closure.

impl Kernel {
    /// Full definitional equality check (`def_eq`), using Union-Find E-classes for positive
    /// equalities and `tables.verdicts` (keyed on canonical E-class roots) for negative verdicts.
    #[inline(always)]
    pub fn def_eq(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        if t == s {
            return Ok(true);
        }
        if !self.no_proof_irrel {
            let rt = self.store.uf_find(t);
            let rs = self.store.uf_find(s);
            if rt == rs {
                return Ok(true);
            }
            if self.neg_verdict_epoch == self.decl_epoch {
                let key = ordered_pair(rt, rs);
                let h = mix_key(key);
                if self.tables.verdicts.get(key, h) == self.decl_epoch as u64 {
                    return Ok(false);
                }
            }
        }
        self.def_eq_slow(t, s)
    }

    /// Alias used by inductive/quotient validation (rigid equality = def_eq).
    #[inline(always)]
    pub fn rigid(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        self.def_eq(t, s)
    }

    /// Strict definitional equality with proof irrelevance and E-class memoization disabled,
    /// used for validating exported recursor types and computation rule RHSs against
    /// kernel-generated forms (prevents `rec-rule-proof-irrel` / `rec-type-proof-irrel` forgery).
    pub fn rigid_no_proof_irrel(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        let saved_pi = self.no_proof_irrel;
        let saved_nm = self.nomemo;
        self.no_proof_irrel = true;
        self.nomemo = true;
        let r = self.def_eq(t, s);
        self.no_proof_irrel = saved_pi;
        self.nomemo = saved_nm;
        r
    }

    #[inline(never)]
    fn def_eq_slow(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        self.check_stack()?;
        self.tick()?;
        let t = self.force(t)?;
        let s = self.force(s)?;
        if t == s || (!self.no_proof_irrel && self.store.uf_find(t) == self.store.uf_find(s)) {
            return Ok(true);
        }
        // Quick bounded structural equality (reusing E-class congruence on nested Apps)
        if !self.no_proof_irrel {
            self.same_fuel = SAME_FUEL;
            if self.same_conv(t, s) {
                if !self.nomemo {
                    self.store.uf_union_into(t, s);
                }
                return Ok(true);
            }
        }
        let r = self.def_eq_core(t, s)?;
        if !self.nomemo {
            if r {
                self.store.uf_union_into(t, s);
            } else if !self.deriving {
                // Do not cache negative verdicts on lambdas (their domains might not have been checked)
                // and never cache negative verdicts while deriving.
                let rt = self.rec(t);
                let rs = self.rec(s);
                let is_lam = (rt.kind() == ValKind::Binder && !rt.is_pi())
                    || (rs.kind() == ValKind::Binder && !rs.is_pi());
                if !is_lam {
                    let ut = self.store.uf_find(t);
                    let us = self.store.uf_find(s);
                    if ut != us {
                        let key = ordered_pair(ut, us);
                        let h = mix_key(key);
                        self.tables.verdicts.put(key, h, self.decl_epoch as u64);
                        self.neg_verdict_epoch = self.decl_epoch;
                    }
                }
            }
        }
        Ok(r)
    }

    #[inline]
    fn args_uf_congruent(&mut self, a: ValId, b: ValId) -> bool {
        let ra = self.rec(a);
        let rb = self.rec(b);
        if ra.kind() != ValKind::App || rb.kind() != ValKind::App || ra.d() != rb.d() {
            return false;
        }
        let n = ra.d() as usize;
        let sa = ra.b as usize;
        let sb = rb.b as usize;
        for i in (0..n).rev() {
            let x = unsafe { *self.store.args.get_unchecked(sa + i) };
            let y = unsafe { *self.store.args.get_unchecked(sb + i) };
            if x != y && self.store.uf_find(x) != self.store.uf_find(y) {
                return false;
            }
        }
        true
    }

    fn cached_whnf_congruent(&mut self, t: ValId, s: ValId) -> bool {
        let a = self.store.get_whnf(t);
        let b = self.store.get_whnf(s);
        if a == VAL_NONE || b == VAL_NONE {
            return false;
        }
        if a == b || self.store.uf_find(a) == self.store.uf_find(b) {
            return true;
        }
        let ra = self.rec(a);
        let rb = self.rec(b);
        if ra.kind() != ValKind::App
            || rb.kind() != ValKind::App
            || ra.d() != rb.d()
            || ra.a != rb.a
        {
            return false;
        }
        self.args_uf_congruent(a, b)
    }

    fn same_conv(&mut self, a: ValId, b: ValId) -> bool {
        if a == b || self.store.uf_find(a) == self.store.uf_find(b) {
            return true;
        }
        if self.same_fuel == 0 {
            return false;
        }
        let ra = self.rec(a);
        let rb = self.rec(b);
        if ra.kind() != ValKind::App || rb.kind() != ValKind::App {
            return self.same(a, b);
        }
        self.same_fuel -= 1;
        self.same_spine(ra, rb, true)
    }

    fn same_conv_arg(&mut self, a: ValId, b: ValId) -> bool {
        if a == b || self.store.uf_find(a) == self.store.uf_find(b) {
            return true;
        }
        if self.val_kind(a) != ValKind::App || self.val_kind(b) != ValKind::App {
            return self.same(a, b);
        }
        if self.same_fuel == 0 {
            return false;
        }
        self.same_conv(a, b)
    }

    fn same(&mut self, a: ValId, b: ValId) -> bool {
        if a == b || self.store.uf_find(a) == self.store.uf_find(b) {
            return true;
        }
        if self.same_fuel == 0 {
            return false;
        }
        self.same_fuel -= 1;
        let ra = self.rec(a);
        let rb = self.rec(b);
        let ka = ra.kind();
        let kb = rb.kind();
        if ka != kb {
            return self.is_nat(a) && self.is_nat(b) && self.same_nat(a, b);
        }
        match ka {
            ValKind::App => self.same_spine(ra, rb, false),
            ValKind::Const => ra.a == rb.a && self.levels.lists_eq(ra.b, rb.b),
            ValKind::Sort => self.levels.ueq(ra.a, rb.a),
            ValKind::Nat | ValKind::BigNat => self.same_nat(a, b),
            ValKind::Str => self.literals[ra.a as usize] == self.literals[rb.a as usize],
            ValKind::ByteArray => self.byte_array_bytes(ra) == self.byte_array_bytes(rb),
            ValKind::Proj => ra.a == rb.a && ra.d() == rb.d() && self.same(ra.b, rb.b),
            ValKind::Binder => {
                ra.is_pi() == rb.is_pi()
                    && ra.is_typed() == rb.is_typed()
                    && ra.a == rb.a
                    && ra.d() == rb.d()
                    && self.same(ra.b, rb.b)
                    && self.same_env(ra.c, rb.c)
            }
            ValKind::Delayed => ra.a == rb.a && ra.d() == rb.d() && self.same_env(ra.c, rb.c),
            ValKind::Var => {
                ra.a == rb.a && ra.b == rb.b && ra.has_let_val() == rb.has_let_val() && ra.c == rb.c
            }
            ValKind::Unused => true,
        }
    }

    fn same_spine(&mut self, ra: ValRec, rb: ValRec, reuse_verdicts: bool) -> bool {
        let n = ra.d() as usize;
        if n != rb.d() as usize {
            return false;
        }
        if ra.a != rb.a && !self.same(ra.a, rb.a) {
            return false;
        }
        let sa = ra.b as usize;
        let sb = rb.b as usize;
        debug_assert!(sa + n <= self.store.args.len() && sb + n <= self.store.args.len());
        if n >= 4
            && unsafe {
                let pa = self.store.args.as_ptr().add(sa);
                let pb = self.store.args.as_ptr().add(sb);
                crate::eval::eq_val_slices(pa, pb, n)
            }
        {
            return true;
        }
        // Right-to-left argument order (Courant & Leroy POPL 2026 §2; Rocq conv_vec):
        // discriminating payload arguments sit to the right of shared type/instance parameters.
        for i in (0..n).rev() {
            let x = unsafe { *self.store.args.get_unchecked(sa + i) };
            let y = unsafe { *self.store.args.get_unchecked(sb + i) };
            if x == y {
                continue;
            }
            if reuse_verdicts {
                if !self.same_conv_arg(x, y) {
                    return false;
                }
            } else if !self.same(x, y) {
                return false;
            }
        }
        true
    }

    fn same_env(&mut self, mut a: EnvId, mut b: EnvId) -> bool {
        while a != b {
            if a == ENV_EMPTY || b == ENV_EMPTY {
                return false;
            }
            let ra = self.store.env_rec(a);
            let rb = self.store.env_rec(b);
            if ra.head != rb.head && !self.same(ra.head, rb.head) {
                return false;
            }
            a = ra.tail;
            b = rb.tail;
        }
        true
    }

    fn def_eq_core(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        if let Some(q) = self.quick_def_eq(t, s)? {
            return Ok(q);
        }
        // Proof irrelevance check before whnf_core (Lean PR #15103):
        // syntactically rejected in O(1) for obvious non-proofs.
        if !self.no_proof_irrel && !self.definitely_non_proof(t) && !self.definitely_non_proof(s) {
            let tt = self.value_type(t)?;
            if self.is_prop(tt)? {
                let st = self.value_type(s)?;
                return self.def_eq(tt, st);
            }
        }
        let t1 = self.whnf_core(t)?;
        let s1 = self.whnf_core(s)?;
        if t1 == s1 || (!self.no_proof_irrel && self.store.uf_find(t1) == self.store.uf_find(s1)) {
            return Ok(true);
        }
        if t1 != t || s1 != s {
            if let Some(q) = self.quick_def_eq(t1, s1)? {
                return Ok(q);
            }
        }
        self.def_eq_distinct(t1, s1)
    }

    fn quick_def_eq(&mut self, t: ValId, s: ValId) -> FResult<Option<bool>> {
        if t == s {
            return Ok(Some(true));
        }
        let rt = self.rec(t);
        let rs = self.rec(s);
        let kt = rt.kind();
        let ks = rs.kind();
        if kt == ValKind::Sort && ks == ValKind::Sort {
            return Ok(Some(self.levels.ueq(rt.a, rs.a)));
        }
        if matches!(kt, ValKind::Nat | ValKind::BigNat)
            && matches!(ks, ValKind::Nat | ValKind::BigNat)
        {
            return Ok(Some(self.same_nat(t, s)));
        }
        if kt == ValKind::Str && ks == ValKind::Str {
            return Ok(Some(
                self.literals[rt.a as usize] == self.literals[rs.a as usize],
            ));
        }
        if kt == ValKind::ByteArray && ks == ValKind::ByteArray {
            return Ok(Some(self.byte_array_bytes(rt) == self.byte_array_bytes(rs)));
        }
        if kt == ValKind::Binder && ks == ValKind::Binder && rt.is_pi() == rs.is_pi() {
            if rt.is_pi() {
                return Ok(Some(self.def_eq_pi(t, s)?));
            } else {
                return Ok(Some(self.def_eq_lam(t, s)?));
            }
        }
        Ok(None)
    }

    fn def_eq_pi(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        let rt = self.rec(t);
        let rs = self.rec(s);
        if !self.def_eq(rt.b, rs.b)? {
            return Ok(false);
        }
        // Shortcut if bodies & subs & envs match directly
        if rt.a == rs.a && rt.d() == rs.d() && rt.is_typed() == rs.is_typed() && rt.c == rs.c {
            return Ok(true);
        }
        let saved_depth = self.depth;
        let x = self.enter_binder_local(rt.b);
        let bt = self.enter_binder(t, x);
        let bs = bt.and_then(|tv| Ok((tv, self.enter_binder(s, x)?)));
        let res = bs.and_then(|(tv, sv)| self.def_eq(tv, sv));
        self.restore_depth(saved_depth);
        res
    }

    fn def_eq_lam(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        let rt = self.rec(t);
        let rs = self.rec(s);
        if rt.a == rs.a && rt.d() == rs.d() && rt.is_typed() == rs.is_typed() && rt.c == rs.c {
            return Ok(true);
        }
        let dom = self.binder_dom(t)?;
        let saved_depth = self.depth;
        let x = self.enter_binder_local(dom);
        let res = (|| {
            let tv = self.enter_binder(t, x)?;
            let sv = self.enter_binder(s, x)?;
            self.def_eq(tv, sv)
        })();
        self.restore_depth(saved_depth);
        res
    }

    /// Syntactic fast-reject for proof irrelevance: returns `true` when `v` is guaranteed NOT a proof.
    #[inline]
    pub(crate) fn definitely_non_proof(&mut self, v: ValId) -> bool {
        let r = self.rec(v);
        match r.kind() {
            ValKind::Sort | ValKind::Nat | ValKind::BigNat | ValKind::Str | ValKind::ByteArray => {
                true
            }
            ValKind::Var => self.val_kind(r.b) == ValKind::Sort,
            ValKind::Binder => r.is_pi(),
            ValKind::Const => {
                if !self.has_forward_const {
                    let sc = self.sort_class(r.a);
                    if sc != crate::env::SC_UNKNOWN {
                        return true;
                    }
                }
                if let Some(cm) = self.constructors.get(r.a) {
                    if cm.non_prop && cm.nparams + cm.nfields == 0 {
                        return true;
                    }
                }
                self.non_proof_head(r.a, 0)
            }
            ValKind::App => {
                let hr = self.rec(r.a);
                if hr.kind() != ValKind::Const {
                    return false;
                }
                if !self.has_forward_const {
                    let sc = self.sort_class(hr.a);
                    if sc != crate::env::SC_UNKNOWN && r.d() <= (sc & 0x3F) as u32 {
                        return true;
                    }
                }
                if let Some(cm) = self.constructors.get(hr.a) {
                    if cm.non_prop && r.d() == cm.nparams + cm.nfields {
                        return true;
                    }
                }
                self.non_proof_head(hr.a, r.d())
            }
            _ => false,
        }
    }

    fn non_proof_head(&mut self, name: u32, count: u32) -> bool {
        let Some(&d) = self.decls.get(name) else {
            return false;
        };
        let key = pack_u64(name, count);
        let h = mix_key(key);
        let cached = self.typeformers.get(key, h);
        if cached != 0 {
            return cached == 1;
        }
        let res = self.declares_non_proof(d, count);
        self.typeformers.put(key, h, if res { 1 } else { 2 });
        res
    }

    fn declares_non_proof(&self, d: Declaration, count: u32) -> bool {
        let mut id = d.ty;
        let mut binders = 0u32;
        while self.node(id).tag == TermTag::Pi {
            id = self.node(id).b;
            binders += 1;
        }
        if binders < count {
            return false;
        }
        let end = self.node(id);
        if end.tag == TermTag::Sort {
            return true;
        }
        // Check if return type is an application of a constant/binder whose type ends in a positive sort
        let mut k = 0u32;
        let mut cur = end;
        while cur.tag == TermTag::App {
            k += 1;
            cur = self.node(cur.a);
        }
        if cur.tag == TermTag::Const {
            if let Some(&td) = self.decls.get(cur.a) {
                return self.positive_tail(td.ty, k);
            }
        } else if cur.tag == TermTag::Bound && cur.a < binders {
            let skip = binders - 1 - cur.a;
            let mut ty_id = d.ty;
            for _ in 0..skip {
                ty_id = self.node(ty_id).b;
            }
            return self.positive_tail(self.node(ty_id).a, k);
        }
        false
    }

    fn positive_tail(&self, mut ty: u32, k: u32) -> bool {
        for _ in 0..k {
            let n = self.node(ty);
            if n.tag != TermTag::Pi {
                return false;
            }
            ty = n.b;
        }
        let n = self.node(ty);
        n.tag == TermTag::Sort && self.levels.is_definitely_nonzero(n.a)
    }

    #[inline]
    fn delta_height(&self, v: ValId) -> Option<u32> {
        let h = self.head_val(v);
        let hr = self.rec(h);
        if hr.kind() != ValKind::Const {
            return None;
        }
        let d = self.decls.get(hr.a)?;
        if d.body == 0 {
            return None;
        }
        Some(d.height)
    }

    #[inline]
    fn is_nat_op_app(&self, v: ValId) -> bool {
        let r = self.rec(v);
        if r.kind() != ValKind::App || (r.d() != 1 && r.d() != 2) {
            return false;
        }
        let hr = self.rec(r.a);
        hr.kind() == ValKind::Const && self.head_class(hr.a) == HC_NAT_OP
    }

    fn def_eq_distinct(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        // Lazy delta reduction loop with:
        // - same-head bounded argument probe (before unfolding both sides)
        // - past-head meeting (remember up to PAST_CAP unfolded regular applications)
        // - Gruszka-style Nat-op delaying when the other side can still unfold!
        let mut a = t;
        let mut b = s;
        let mut past: [(bool, ValId); PAST_CAP] = [(false, 0); PAST_CAP];
        let mut past_len = 0usize;

        loop {
            self.tick()?;
            if a == b || self.store.uf_find(a) == self.store.uf_find(b) {
                return Ok(true);
            }
            // Check past unfolded heads for a shared head match
            if past_len > 0 && self.check_past_match(&past[..past_len], a, b)? {
                return Ok(true);
            }
            // Fast O(1) arbitrary-precision `Nat.add _ lit` / `Nat.succ` offset cancellation
            // BEFORE delta-unfolding `Nat.add` into `Nat.rec` (fixes `other/nat-lit-offset`).
            if self.is_nat_op_app(a) || self.is_nat_op_app(b) {
                if let Some(eq) = self.def_eq_nat_offset(a, b)? {
                    return Ok(eq);
                }
            }
            let ha = self.delta_height(a);
            let hb = self.delta_height(b);

            match (ha, hb) {
                (None, None) => {
                    // Try Nat reduction on either side before giving up on delta
                    let na = self.reduce_nat(a)?;
                    let nb = self.reduce_nat(b)?;
                    if na.is_some() || nb.is_some() {
                        a = na.unwrap_or(a);
                        b = nb.unwrap_or(b);
                        a = self.whnf_core(a)?;
                        b = self.whnf_core(b)?;
                        continue;
                    }
                    break;
                }
                (Some(la), None) => {
                    // If `a` is a Nat op and `b` is a literal, reduce_nat `a` first!
                    if let Some(na) = self.reduce_nat(a)? {
                        a = self.whnf_core(na)?;
                        continue;
                    }
                    if let Some(nb) = self.reduce_nat(b)? {
                        b = self.whnf_core(nb)?;
                        continue;
                    }
                    if past_len < PAST_CAP
                        && la > HINT_OPAQUE
                        && la < HINT_ABBREV
                        && self.val_kind(a) == ValKind::App
                    {
                        past[past_len] = (false, a);
                        past_len += 1;
                    }
                    let u = self.unfold_step(a)?;
                    if u == VAL_NONE {
                        break;
                    }
                    a = self.whnf_core(u)?;
                }
                (None, Some(lb)) => {
                    if let Some(nb) = self.reduce_nat(b)? {
                        b = self.whnf_core(nb)?;
                        continue;
                    }
                    if let Some(na) = self.reduce_nat(a)? {
                        a = self.whnf_core(na)?;
                        continue;
                    }
                    if past_len < PAST_CAP
                        && lb > HINT_OPAQUE
                        && lb < HINT_ABBREV
                        && self.val_kind(b) == ValKind::App
                    {
                        past[past_len] = (true, b);
                        past_len += 1;
                    }
                    let u = self.unfold_step(b)?;
                    if u == VAL_NONE {
                        break;
                    }
                    b = self.whnf_core(u)?;
                }
                (Some(la), Some(lb)) => {
                    // Gruszka trick: delay expensive closed Nat op if the other side can unfold!
                    if self.is_nat_op_app(a) && !self.is_nat_op_app(b) && !self.val_is_open(a) {
                        let u = self.unfold_step(b)?;
                        if u != VAL_NONE {
                            b = self.whnf_core(u)?;
                            continue;
                        }
                    } else if self.is_nat_op_app(b)
                        && !self.is_nat_op_app(a)
                        && !self.val_is_open(b)
                    {
                        let u = self.unfold_step(a)?;
                        if u != VAL_NONE {
                            a = self.whnf_core(u)?;
                            continue;
                        }
                    }
                    // Same unfoldable head? Try bounded argument congruence probe BEFORE unfolding!
                    if self.same_unfoldable_head(a, b) {
                        if self.probe_same_head(a, b, la)? {
                            return Ok(true);
                        }
                        // Both failed congruence: try native Nat reduction first, else unfold both!
                        let na = self.reduce_nat(a)?;
                        let nb = self.reduce_nat(b)?;
                        if na.is_some() || nb.is_some() {
                            a = self.whnf_core(na.unwrap_or(a))?;
                            b = self.whnf_core(nb.unwrap_or(b))?;
                            continue;
                        }
                        let ua = self.unfold_step(a)?;
                        let ub = self.unfold_step(b)?;
                        if ua == VAL_NONE && ub == VAL_NONE {
                            break;
                        }
                        if ua != VAL_NONE {
                            a = self.whnf_core(ua)?;
                        }
                        if ub != VAL_NONE {
                            b = self.whnf_core(ub)?;
                        }
                        continue;
                    }
                    // Unfold higher-height side first!
                    if la > lb {
                        if let Some(na) = self.reduce_nat(a)? {
                            a = self.whnf_core(na)?;
                            continue;
                        }
                        if past_len < PAST_CAP
                            && la > HINT_OPAQUE
                            && la < HINT_ABBREV
                            && self.val_kind(a) == ValKind::App
                        {
                            past[past_len] = (false, a);
                            past_len += 1;
                        }
                        let ua = self.unfold_step(a)?;
                        if ua != VAL_NONE {
                            a = self.whnf_core(ua)?;
                            continue;
                        }
                        let ub = self.unfold_step(b)?;
                        if ub == VAL_NONE {
                            break;
                        }
                        b = self.whnf_core(ub)?;
                    } else if lb > la {
                        if let Some(nb) = self.reduce_nat(b)? {
                            b = self.whnf_core(nb)?;
                            continue;
                        }
                        if past_len < PAST_CAP
                            && lb > HINT_OPAQUE
                            && lb < HINT_ABBREV
                            && self.val_kind(b) == ValKind::App
                        {
                            past[past_len] = (true, b);
                            past_len += 1;
                        }
                        let ub = self.unfold_step(b)?;
                        if ub != VAL_NONE {
                            b = self.whnf_core(ub)?;
                            continue;
                        }
                        let ua = self.unfold_step(a)?;
                        if ua == VAL_NONE {
                            break;
                        }
                        a = self.whnf_core(ua)?;
                    } else {
                        // Equal heights, different heads: try native Nat reduction then unfold both
                        let na = self.reduce_nat(a)?;
                        let nb = self.reduce_nat(b)?;
                        if na.is_some() || nb.is_some() {
                            a = self.whnf_core(na.unwrap_or(a))?;
                            b = self.whnf_core(nb.unwrap_or(b))?;
                            continue;
                        }
                        if past_len < PAST_CAP
                            && la > HINT_OPAQUE
                            && la < HINT_ABBREV
                            && self.val_kind(a) == ValKind::App
                        {
                            past[past_len] = (false, a);
                            past_len += 1;
                        }
                        let ua = self.unfold_step(a)?;
                        let ub = self.unfold_step(b)?;
                        if ua == VAL_NONE && ub == VAL_NONE {
                            break;
                        }
                        if ua != VAL_NONE {
                            a = self.whnf_core(ua)?;
                        }
                        if ub != VAL_NONE {
                            b = self.whnf_core(ub)?;
                        }
                    }
                }
            }
        }

        // Neither side can delta-unfold further; finish with structural, eta, nat/str conversion!
        self.def_eq_stuck(a, b)
    }

    fn check_past_match(&mut self, past: &[(bool, ValId)], a: ValId, b: ValId) -> FResult<bool> {
        for &(from_right, old) in past {
            let cur = if from_right { a } else { b };
            if self.same_unfoldable_head(old, cur) {
                let h = self.delta_height(old).unwrap_or(0);
                if self.probe_same_head(old, cur, h)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    #[inline]
    fn same_unfoldable_head(&mut self, a: ValId, b: ValId) -> bool {
        let ra = self.rec(a);
        let rb = self.rec(b);
        if ra.kind() != ValKind::App || rb.kind() != ValKind::App || ra.d() != rb.d() {
            return false;
        }
        let ha = self.rec(ra.a);
        let hb = self.rec(rb.a);
        ha.kind() == ValKind::Const
            && hb.kind() == ValKind::Const
            && ha.a == hb.a
            && self.levels.lists_eq(ha.b, hb.b)
    }

    fn probe_same_head(&mut self, a: ValId, b: ValId, height: u32) -> FResult<bool> {
        let key = ordered_pair(a, b);
        let h = mix_key(key);
        if !self.projection_retry
            && self.fail_epoch == self.decl_epoch
            && self.tables.failures.get(key, h) == self.decl_epoch as u64
        {
            return Ok(false);
        }
        if self.has_distinct_canonical_arg(a, b) {
            if !self.nomemo {
                self.tables.failures.put(key, h, self.decl_epoch as u64);
                self.fail_epoch = self.decl_epoch;
            }
            return Ok(false);
        }
        if self.args_uf_congruent(a, b) {
            return Ok(true);
        }
        if self.probe_fuel >= 0 {
            return self.args_eq(a, b);
        }
        if self.cached_whnf_congruent(a, b) {
            return Ok(true);
        }
        let budget = if height > HINT_OPAQUE && height < HINT_ABBREV {
            PROBE_BUDGET
        } else {
            CHEAP_PROBE_BUDGET
        };
        let r = self.bounded_args_probe(a, b, budget)?;
        if r == 0 && !self.nomemo {
            self.tables.failures.put(key, h, self.decl_epoch as u64);
            self.fail_epoch = self.decl_epoch;
        }
        Ok(r == 1)
    }

    /// Returns 1 if equal, 0 if refuted, -1 if probe exhausted budget.
    fn bounded_args_probe(&mut self, a: ValId, b: ValId, limit: i64) -> FResult<i32> {
        if self.fuel <= 1 {
            return Ok(-1);
        }
        let budget = (self.fuel - 1).min(limit);
        let outer_fuel = self.fuel;
        let saved_probe = self.probe_fuel;
        let saved_exh = self.probe_exhausted;
        let saved_depth = self.depth;
        let saved_vstack = self.val_stack.len();
        let saved_estack = self.expr_stack.len();
        let saved_sstack = self.succ_stack.len();
        let saved_nstack = self.nat_stack.len();
        let saved_naliases = self.nat_aliases.len();
        let saved_pstack = self.proj_stack.len();
        let saved_paliases = self.proj_aliases.len();
        self.fuel = budget;
        self.probe_fuel = outer_fuel;
        self.probe_exhausted = false;
        let res = self.args_eq(a, b);
        let spent = budget - self.fuel;
        self.fuel = outer_fuel - spent;
        self.probe_fuel = saved_probe;
        self.restore_depth(saved_depth);
        let exh = self.probe_exhausted;
        self.probe_exhausted = saved_exh;
        match res {
            Ok(true) => Ok(1),
            Ok(false) => Ok(0),
            Err(_) if exh => {
                self.val_stack.truncate(saved_vstack);
                self.expr_stack.truncate(saved_estack);
                self.succ_stack.truncate(saved_sstack);
                self.nat_stack.truncate(saved_nstack);
                self.nat_aliases.truncate(saved_naliases);
                self.proj_stack.truncate(saved_pstack);
                self.proj_aliases.truncate(saved_paliases);
                Ok(-1)
            }
            Err(e) => Err(e),
        }
    }

    /// Sound O(1) zero-reduction check for provably non-convertible canonical non-`Prop` values
    /// (Courant & Leroy POPL 2026 §2 early constructor-mismatch rejection).
    #[inline]
    fn definitely_distinct_canonical(&mut self, x: ValId, y: ValId) -> bool {
        let rx = self.rec(x);
        let ry = self.rec(y);
        let kx = rx.kind();
        let ky = ry.kind();
        match (kx, ky) {
            (ValKind::Nat | ValKind::BigNat, ValKind::Nat | ValKind::BigNat) => {
                !self.same_nat(x, y)
            }
            (ValKind::Str, ValKind::Str) => {
                self.literals[rx.a as usize] != self.literals[ry.a as usize]
            }
            (ValKind::ByteArray, ValKind::ByteArray) => {
                self.byte_array_bytes(rx) != self.byte_array_bytes(ry)
            }
            (ValKind::Sort, ValKind::Sort) => !self.levels.ueq(rx.a, ry.a),
            (ValKind::Const | ValKind::App, ValKind::Const | ValKind::App) => {
                let hx = if kx == ValKind::App {
                    self.rec(rx.a)
                } else {
                    rx
                };
                let hy = if ky == ValKind::App {
                    self.rec(ry.a)
                } else {
                    ry
                };
                if hx.kind() != ValKind::Const || hy.kind() != ValKind::Const || hx.a == hy.a {
                    return false;
                }
                let (Some(c1), Some(c2)) =
                    (self.constructors.get(hx.a), self.constructors.get(hy.a))
                else {
                    return false;
                };
                if !c1.non_prop || !c2.non_prop {
                    return false;
                }
                let nx = if kx == ValKind::App { rx.d() } else { 0 };
                let ny = if ky == ValKind::App { ry.d() } else { 0 };
                nx == c1.nparams + c1.nfields && ny == c2.nparams + c2.nfields
            }
            (ValKind::Nat | ValKind::BigNat, ValKind::Const)
            | (ValKind::Const, ValKind::Nat | ValKind::BigNat) => {
                let (nv, cr) = if matches!(kx, ValKind::Nat | ValKind::BigNat) {
                    (x, ry)
                } else {
                    (y, rx)
                };
                if cr.a == self.nat_zero && self.nat_zero != 0 {
                    let nr = self.rec(nv);
                    if nr.kind() == ValKind::Nat {
                        nr.nat_u64() != 0
                    } else {
                        !self.store.bignats.limbs(nr.a as usize).is_empty()
                    }
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn has_distinct_canonical_arg(&mut self, a: ValId, b: ValId) -> bool {
        let ra = self.rec(a);
        let rb = self.rec(b);
        let n = ra.d() as usize;
        if n < 2 {
            return false;
        }
        let sa = ra.b as usize;
        let sb = rb.b as usize;
        for i in (0..n).rev() {
            let x = self.store.args[sa + i];
            let y = self.store.args[sb + i];
            if x != y && self.definitely_distinct_canonical(x, y) {
                return true;
            }
        }
        false
    }

    fn args_eq(&mut self, a: ValId, b: ValId) -> FResult<bool> {
        let ra = self.rec(a);
        let rb = self.rec(b);
        let n = ra.d() as usize;
        debug_assert_eq!(n, rb.d() as usize);
        let sa = ra.b as usize;
        let sb = rb.b as usize;
        debug_assert!(sa + n <= self.store.args.len() && sb + n <= self.store.args.len());
        // Left-to-right dependent comparison preserves the typing regularity invariant
        // (Carneiro, Lean4Lean TYPES 2025): earlier dependent parameters must be proved equal
        // before def_eq_lam / value_type compares later arguments that depend on them.
        for i in 0..n {
            let x = unsafe { *self.store.args.get_unchecked(sa + i) };
            let y = unsafe { *self.store.args.get_unchecked(sb + i) };
            if x != y && !self.def_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn def_eq_stuck(&mut self, a: ValId, b: ValId) -> FResult<bool> {
        if a == b {
            return Ok(true);
        }
        if let Some(q) = self.quick_def_eq(a, b)? {
            return Ok(q);
        }
        let ra = self.rec(a);
        let rb = self.rec(b);
        let ka = ra.kind();
        let kb = rb.kind();

        // Function eta: Lam vs non-Lam
        if ka == ValKind::Binder && !ra.is_pi() {
            return self.def_eq_eta_lam(a, b);
        }
        if kb == ValKind::Binder && !rb.is_pi() {
            return self.def_eq_eta_lam(b, a);
        }

        // Nat literal vs Nat.zero / Nat.succ
        if self.is_nat(a) || self.is_nat(b) {
            return self.def_eq_nat_mixed(a, b);
        }

        // String literal vs expanded String.ofList (3.1.0 only; in 3.2.0 String uses struct eta)
        if self.export_version < (3, 2) {
            if ka == ValKind::Str {
                let exp = self.expand_string(ra.a)?;
                return self.def_eq(exp, b);
            }
            if kb == ValKind::Str {
                let exp = self.expand_string(rb.a)?;
                return self.def_eq(a, exp);
            }
        }

        // Same rigid neutral forms (Const, Var, Proj, App)
        match (ka, kb) {
            (ValKind::Const, ValKind::Const) => {
                if ra.a == rb.a && self.levels.lists_eq(ra.b, rb.b) {
                    return Ok(true);
                }
            }
            (ValKind::Var, ValKind::Var) => {
                if ra.a == rb.a && ra.b == rb.b && !ra.has_let_val() && !rb.has_let_val() {
                    return Ok(true);
                }
            }
            (ValKind::Proj, ValKind::Proj) => {
                if ra.a == rb.a && ra.d() == rb.d() && self.def_eq(ra.b, rb.b)? {
                    return Ok(true);
                }
            }
            (ValKind::App, ValKind::App) if ra.d() == rb.d() => {
                if ra.d() == 1 && ra.a == rb.a {
                    let arg_a = self.store.app_arg(a, 0);
                    let arg_b = self.store.app_arg(b, 0);
                    let r1 = self.rec(arg_a);
                    let r2 = self.rec(arg_b);
                    if crate::error::unlikely(
                        r1.kind() == ValKind::App
                            && r2.kind() == ValKind::App
                            && r1.d() == 1
                            && r2.d() == 1
                            && r1.a == ra.a
                            && r2.a == ra.a,
                    ) {
                        if let Some(eq) = self.def_eq_peel_unary_ctor(a, b, ra.a)? {
                            return Ok(eq);
                        }
                    }
                }
                if self.def_eq_heads(ra.a, rb.a)? && self.args_eq(a, b)? {
                    return Ok(true);
                }
            }
            _ => {}
        }

        // Extended eta rules (Lean PRs #15372, #15373, #15374, #16896):
        // partial recursor eta, partial/full structure constructor eta, and extended unit-like eta.
        Ok(
            !self.no_proof_irrel
                && !(self.deriving && (self.val_is_open(a) || self.val_is_open(b)))
                && (self.try_eta_recursor(a, b)?
                    || self.try_eta_recursor(b, a)?
                    || self.try_eta_struct_core(a, b)?
                    || self.try_eta_struct_core(b, a)?
                    || self.is_def_eq_unit_like(a, b)?),
        )
    }

    #[cold]
    #[inline(never)]
    fn def_eq_peel_unary_ctor(
        &mut self,
        mut cur_a: ValId,
        mut cur_b: ValId,
        head_val: ValId,
    ) -> FResult<Option<bool>> {
        let hr = self.rec(head_val);
        if hr.kind() != ValKind::Const {
            return Ok(None);
        }
        let Some(cm) = self.constructors.get(hr.a) else {
            return Ok(None);
        };
        if !cm.non_prop || cm.nparams + cm.nfields != 1 || self.structures.contains(cm.family) {
            return Ok(None);
        }
        // Arbitrary-precision `Nat.succ` / `Nat.add _ lit` offset peeling in O(1) (fixes `other/nat-lit-offset`
        // for 2^64, 2^128, and larger literals without peeling one successor at a time).
        if hr.a == self.nat_succ && self.nat_succ != 0 {
            if let Some(eq) = self.def_eq_nat_offset(cur_a, cur_b)? {
                return Ok(Some(eq));
            }
        }
        let mut peeled = 0u32;
        loop {
            let ra = self.rec(cur_a);
            let rb = self.rec(cur_b);
            if ra.kind() != ValKind::App
                || rb.kind() != ValKind::App
                || ra.d() != 1
                || rb.d() != 1
                || ra.a != head_val
                || rb.a != head_val
            {
                break;
            }
            peeled += 1;
            if (peeled & 15) == 0 {
                self.tick()?;
            }
            let na = self.store.app_arg(cur_a, 0);
            let nb = self.store.app_arg(cur_b, 0);
            if na == nb || self.store.uf_find(na) == self.store.uf_find(nb) {
                return Ok(Some(true));
            }
            cur_a = self.force(na)?;
            cur_b = self.force(nb)?;
            if cur_a == cur_b || self.store.uf_find(cur_a) == self.store.uf_find(cur_b) {
                return Ok(Some(true));
            }
            if peeled >= 256 && hr.a == self.nat_succ {
                if let Some(eq) = self.def_eq_nat_offset(cur_a, cur_b)? {
                    return Ok(Some(eq));
                }
            }
        }
        Ok(Some(self.def_eq(cur_a, cur_b)?))
    }

    /// Decompose a `Nat` value into `(base, offset)` by peeling `Nat.succ` and certified
    /// `Nat.add base lit` (for arbitrary-precision `Nat`/`BigNat` literals) without forcing
    /// `Nat.add` one successor at a time.
    fn decompose_nat_offset(&mut self, mut v: ValId) -> FResult<(ValId, crate::bignat::BigNat)> {
        use crate::bignat::BigNat;
        let mut off = BigNat::zero();
        let mut steps = 0u32;
        loop {
            steps += 1;
            if steps > 1024 {
                break;
            }
            let r = self.rec(v);
            if r.kind() == ValKind::App && r.d() == 1 {
                let hr = self.rec(r.a);
                if hr.kind() == ValKind::Const && hr.a == self.nat_succ {
                    off = BigNat::add_u64_limbs(&off.limbs, 1);
                    v = self.store.app_arg(v, 0);
                    continue;
                }
            }
            if r.kind() == ValKind::App && r.d() == 2 {
                let hr = self.rec(r.a);
                if hr.kind() == ValKind::Const
                    && self.native_nat_ops.get(hr.a) == Some(&crate::env::NatOp::Add)
                {
                    let rhs_raw = self.store.app_arg(v, 1);
                    let rhs = self.whnf(rhs_raw)?;
                    let rr = self.rec(rhs);
                    if rr.kind() == ValKind::Nat {
                        let k = rr.nat_u64();
                        if k > 0 {
                            off = BigNat::add_u64_limbs(&off.limbs, k);
                        }
                        v = self.store.app_arg(v, 0);
                        continue;
                    } else if rr.kind() == ValKind::BigNat {
                        let limbs = self.store.bignats.limbs(rr.a as usize);
                        off = BigNat::add_limbs(&off.limbs, limbs);
                        v = self.store.app_arg(v, 0);
                        continue;
                    }
                }
            }
            // If `v` is a Delayed/App thunk whose unforced head is `Nat.succ` or `Nat.add`, force once
            if r.kind() == ValKind::Delayed {
                let fv = self.force(v)?;
                if fv != v {
                    v = fv;
                    continue;
                }
            }
            break;
        }
        Ok((v, off))
    }

    fn def_eq_nat_offset(&mut self, a: ValId, b: ValId) -> FResult<Option<bool>> {
        use crate::bignat::BigNat;
        let (ba, oa) = self.decompose_nat_offset(a)?;
        let (bb, ob) = self.decompose_nat_offset(b)?;
        if oa.is_zero() || ob.is_zero() {
            return Ok(None);
        }
        match BigNat::cmp_limbs(&oa.limbs, &ob.limbs) {
            std::cmp::Ordering::Equal => Ok(Some(self.def_eq(ba, bb)?)),
            std::cmp::Ordering::Greater => {
                if ba == bb || self.store.uf_find(ba) == self.store.uf_find(bb) {
                    return Ok(Some(false));
                }
                let diff = BigNat::sub_sat_limbs(&oa.limbs, &ob.limbs);
                let rebuilt = self.rebuild_nat_plus(ba, diff)?;
                Ok(Some(self.def_eq(rebuilt, bb)?))
            }
            std::cmp::Ordering::Less => {
                if ba == bb || self.store.uf_find(ba) == self.store.uf_find(bb) {
                    return Ok(Some(false));
                }
                let diff = BigNat::sub_sat_limbs(&ob.limbs, &oa.limbs);
                let rebuilt = self.rebuild_nat_plus(bb, diff)?;
                Ok(Some(self.def_eq(ba, rebuilt)?))
            }
        }
    }

    fn rebuild_nat_plus(&mut self, base: ValId, diff: crate::bignat::BigNat) -> FResult<ValId> {
        if diff.is_zero() {
            return Ok(base);
        }
        if diff.limbs.len() == 1 && diff.limbs[0] == 1 {
            let succ = self.mk_const(self.nat_succ, 0);
            return self.apply1(succ, base);
        }
        if let Some(add_id) = self.names.lookup_str(self.nat_ty, b"add") {
            if self.native_nat_ops.get(add_id) == Some(&crate::env::NatOp::Add) {
                let lit = self.mk_bignat(diff);
                let add_c = self.mk_const(add_id, 0);
                return self.apply_slice(add_c, &[base, lit]);
            }
        }
        // Fallback: small succ chain
        let succ = self.mk_const(self.nat_succ, 0);
        let mut cur = base;
        let k = diff.to_u64().unwrap_or(1).min(64);
        for _ in 0..k {
            cur = self.apply1(succ, cur)?;
        }
        Ok(cur)
    }

    fn def_eq_heads(&mut self, ha: ValId, hb: ValId) -> FResult<bool> {
        if ha == hb {
            return Ok(true);
        }
        let ra = self.rec(ha);
        let rb = self.rec(hb);
        match (ra.kind(), rb.kind()) {
            (ValKind::Const, ValKind::Const) => {
                Ok(ra.a == rb.a && self.levels.lists_eq(ra.b, rb.b))
            }
            (ValKind::Var, ValKind::Var) => Ok(ra.a == rb.a
                && ra.b == rb.b
                && ra.has_let_val() == rb.has_let_val()
                && ra.c == rb.c),
            (ValKind::Proj, ValKind::Proj) => {
                Ok(ra.a == rb.a && ra.d() == rb.d() && self.def_eq(ra.b, rb.b)?)
            }
            _ => self.def_eq(ha, hb),
        }
    }

    fn def_eq_eta_lam(&mut self, lam: ValId, other: ValId) -> FResult<bool> {
        let dom = self.binder_dom(lam)?;
        let saved_depth = self.depth;
        let x = self.enter_binder_local(dom);
        let res = (|| {
            let lv = self.enter_binder(lam, x)?;
            let ov = self.apply1(other, x)?;
            self.def_eq(lv, ov)
        })();
        self.restore_depth(saved_depth);
        res
    }

    fn def_eq_nat_mixed(&mut self, a: ValId, b: ValId) -> FResult<bool> {
        let (nat_v, other) = if self.is_nat(a) { (a, b) } else { (b, a) };
        if self.is_nat(other) {
            return Ok(self.same_nat(nat_v, other));
        }
        let nr = self.rec(nat_v);
        let is_zero = if nr.kind() == ValKind::Nat {
            nr.nat_u64() == 0
        } else {
            self.store.bignats.limbs(nr.a as usize).is_empty()
        };
        if is_zero {
            let or = self.rec(other);
            return Ok(or.kind() == ValKind::Const && or.a == self.nat_zero);
        }
        let or = self.rec(other);
        if or.kind() == ValKind::App && or.d() == 1 {
            let hr = self.rec(or.a);
            if hr.kind() == ValKind::Const && hr.a == self.nat_succ {
                let pred = if nr.kind() == ValKind::Nat {
                    self.mk_nat(nr.nat_u64() - 1)
                } else {
                    let bn = crate::bignat::BigNat::sub_u64_limbs(
                        self.store.bignats.limbs(nr.a as usize),
                        1,
                    );
                    self.mk_bignat(bn)
                };
                return self.def_eq(pred, self.store.app_arg(other, 0));
            }
        }
        Ok(false)
    }

    /// Partial recursor eta-expansion (Lean PR #15374):
    /// if `s` is a partial application of a recursor missing its major premise, and the recursor
    /// has rule K or its major inductive has `has_eta`, eta-expand `s` up to the major premise,
    /// iota-reduce it, and compare with `t` applied to the same fresh locals.
    fn try_eta_recursor(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        let head = self.head_val(s);
        let hr = self.rec(head);
        if hr.kind() != ValKind::Const {
            return Ok(false);
        }
        let rec_name = hr.a;
        let (major_idx, can_eta) = {
            let Some(r) = self.recursors.get(rec_name) else {
                return Ok(false);
            };
            if !r.has_large_elim || r.rules.is_empty() {
                return Ok(false);
            }
            let major_idx = (r.nparams + r.nmotives + r.nminors + r.nindices) as usize;
            let eta_ok = r.k
                || (r.major_family != 0
                    && self
                        .structures
                        .get(r.major_family)
                        .is_some_and(|st| st.has_eta));
            (major_idx, eta_ok)
        };
        if !can_eta {
            return Ok(false);
        }
        let nargs = self.app_nargs(s);
        if nargs > major_idx {
            return Ok(false);
        }
        let n_exps = major_idx + 1 - nargs;
        let saved_depth = self.depth;
        let s_ty0 = self.value_type(s)?;
        let mut s_ty = self.whnf(s_ty0)?;
        let t_ty0 = self.value_type(t)?;
        let mut t_ty = self.whnf(t_ty0)?;
        let mut fvars = Vec::with_capacity(n_exps);
        let res = (|| -> FResult<bool> {
            for _ in 0..n_exps {
                let sr = self.rec(s_ty);
                let tr = self.rec(t_ty);
                if sr.kind() != ValKind::Binder
                    || !sr.is_pi()
                    || tr.kind() != ValKind::Binder
                    || !tr.is_pi()
                {
                    return Ok(false);
                }
                let x = self.enter_binder_local(sr.b);
                fvars.push(x);
                let s_next = self.enter_binder(s_ty, x)?;
                s_ty = self.whnf(s_next)?;
                let t_next = self.enter_binder(t_ty, x)?;
                t_ty = self.whnf(t_next)?;
            }
            let s_app = self.apply_slice(s, &fvars)?;
            let reduced = self.reduce_iota(head, rec_name, s_app)?;
            if reduced == VAL_NONE {
                return Ok(false);
            }
            let t_app = self.apply_slice(t, &fvars)?;
            self.def_eq(t_app, reduced)
        })();
        self.restore_depth(saved_depth);
        res
    }

    /// Structure constructor eta (full and partial applications, Lean PR #15373):
    /// checks whether `s` is a constructor application `C p_1 ... p_k f_1 ... f_m` (possibly
    /// missing trailing fields) of a structure with `has_eta`, and compares each field with `t.i`.
    fn try_eta_struct_core(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        let head = self.head_val(s);
        let hr = self.rec(head);
        if hr.kind() != ValKind::Const {
            return Ok(false);
        }
        let Some(&cm) = self.constructors.get(hr.a) else {
            return Ok(false);
        };
        let Some(&st) = self.structures.get(cm.family) else {
            return Ok(false);
        };
        if !st.has_eta {
            return Ok(false);
        }
        let num_ctor_args = (cm.nparams + cm.nfields) as usize;
        let s_nargs = self.app_nargs(s);
        if s_nargs > num_ctor_args {
            return Ok(false);
        }
        let t_ty = self.value_type(t)?;
        let mut s_ty = self.value_type(s)?;
        if !self.def_eq(t_ty, s_ty)? {
            return Ok(false);
        }
        let saved_depth = self.depth;
        let res = (|| -> FResult<bool> {
            let mut cur_t = t;
            let mut cur_s = s;
            if s_nargs < num_ctor_args {
                let mut fvars = Vec::with_capacity(num_ctor_args - s_nargs);
                loop {
                    s_ty = self.whnf(s_ty)?;
                    let sr = self.rec(s_ty);
                    if sr.kind() != ValKind::Binder || !sr.is_pi() {
                        break;
                    }
                    let x = self.enter_binder_local(sr.b);
                    fvars.push(x);
                    s_ty = self.enter_binder(s_ty, x)?;
                }
                if fvars.len() + s_nargs != num_ctor_args {
                    return Ok(false);
                }
                cur_t = self.apply_slice(cur_t, &fvars)?;
                cur_s = self.apply_slice(cur_s, &fvars)?;
            }
            if !st.flagged && self.is_prop(s_ty)? && !st.proof_eta {
                return Ok(false);
            }
            let np = cm.nparams as usize;
            let nf = cm.nfields as usize;
            if self.app_nargs(cur_s) != np + nf {
                return Ok(false);
            }
            for i in 0..nf {
                let proj = self.mk_proj(cm.family, i as u32, cur_t)?;
                let arg = self.store.app_arg(cur_s, np + i);
                if !self.def_eq(proj, arg)? {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        self.restore_depth(saved_depth);
        res
    }

    /// Memoized check for whether `ty` is unit-like (Lean PRs #15372 & #16896):
    /// a (possibly Pi-wrapped) structure with `has_eta` whose instantiated fields are all
    /// `Prop` or recursively unit-like.
    fn is_unit_like(&mut self, ty: ValId) -> FResult<bool> {
        let key = ty as u64;
        let h = mix_key(key);
        let cached = self.tables.unit_like_cache.get(key, h);
        if cached != 0 {
            return Ok(cached == 2);
        }
        self.check_stack()?;
        self.tick()?;
        let r = self.is_unit_like_core(ty)?;
        if !self.nomemo {
            self.tables.unit_like_cache.put(key, h, if r { 2 } else { 1 });
        }
        Ok(r)
    }

    fn is_unit_like_core(&mut self, ty: ValId) -> FResult<bool> {
        let saved_depth = self.depth;
        let res = (|| -> FResult<bool> {
            let mut cur = self.whnf(ty)?;
            while self.val_kind(cur) == ValKind::Binder && self.rec(cur).is_pi() {
                let dom = self.rec(cur).b;
                let x = self.enter_binder_local(dom);
                let next = self.enter_binder(cur, x)?;
                cur = self.whnf(next)?;
            }
            let head = self.head_val(cur);
            let hr = self.rec(head);
            if hr.kind() != ValKind::Const {
                return Ok(false);
            }
            let Some(&st) = self.structures.get(hr.a) else {
                return Ok(false);
            };
            if !st.has_eta {
                return Ok(false);
            }
            if !st.flagged && self.is_prop(cur)? && !st.proof_eta {
                return Ok(false);
            }
            let np = st.nparams as usize;
            if self.app_nargs(cur) != np {
                return Ok(false);
            }
            if st.nfields == 0 {
                return Ok(true);
            }
            let Some(&ctor_decl) = self.decls.get(st.ctor) else {
                return Ok(false);
            };
            let plen = self.levels.list_slice(ctor_decl.params_id).len();
            let ulen = self.levels.list_slice(hr.b).len();
            if plen != ulen {
                return Ok(false);
            }
            let sub = self.levels.intern_sub(ctor_decl.params_id, hr.b);
            let mut ctor_ty = self.eval(ctor_decl.ty, ENV_EMPTY, sub)?;
            for i in 0..np {
                let p = self.store.app_arg(cur, i);
                let pi = self.expect_pi(ctor_ty)?;
                ctor_ty = self.enter_binder(pi, p)?;
            }
            ctor_ty = self.whnf(ctor_ty)?;
            while self.val_kind(ctor_ty) == ValKind::Binder && self.rec(ctor_ty).is_pi() {
                let dom = self.rec(ctor_ty).b;
                if !self.is_prop(dom)? && !self.is_unit_like(dom)? {
                    return Ok(false);
                }
                let x = self.enter_binder_local(dom);
                let next = self.enter_binder(ctor_ty, x)?;
                ctor_ty = self.whnf(next)?;
            }
            Ok(true)
        })();
        self.restore_depth(saved_depth);
        res
    }

    fn is_def_eq_unit_like(&mut self, a: ValId, b: ValId) -> FResult<bool> {
        let ta0 = self.value_type(a)?;
        let ta = self.whnf(ta0)?;
        if !self.is_unit_like(ta)? {
            return Ok(false);
        }
        let tb = self.value_type(b)?;
        self.def_eq(ta, tb)
    }
}
