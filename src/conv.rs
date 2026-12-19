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
        self.def_eq_slow(t, s)
    }

    /// Alias used by inductive/quotient validation (rigid equality = def_eq).
    #[inline(always)]
    pub fn rigid(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        self.def_eq(t, s)
    }

    #[inline(never)]
    fn def_eq_slow(&mut self, t: ValId, s: ValId) -> FResult<bool> {
        self.check_stack()?;
        self.tick()?;
        let t = self.force(t)?;
        let s = self.force(s)?;
        if t == s || self.store.uf_find(t) == self.store.uf_find(s) {
            return Ok(true);
        }
        // Quick bounded structural equality (reusing E-class congruence on nested Apps)
        self.same_fuel = SAME_FUEL;
        if self.same_conv(t, s) {
            if !self.nomemo {
                self.store.uf_union_into(t, s);
            }
            return Ok(true);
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
        let t1 = self.whnf_core(t)?;
        let s1 = self.whnf_core(s)?;
        if t1 == s1 || self.store.uf_find(t1) == self.store.uf_find(s1) {
            return Ok(true);
        }
        if t1 != t || s1 != s {
            if let Some(q) = self.quick_def_eq(t1, s1)? {
                return Ok(q);
            }
        }
        // Proof irrelevance check (syntactically rejected fast for obvious non-proofs!)
        if !self.definitely_non_proof(t1) && !self.definitely_non_proof(s1) {
            let tt = self.value_type(t1)?;
            if self.is_prop(tt)? {
                let st = self.value_type(s1)?;
                return self.def_eq(tt, st);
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
    fn definitely_non_proof(&mut self, v: ValId) -> bool {
        let r = self.rec(v);
        match r.kind() {
            ValKind::Sort | ValKind::Nat | ValKind::BigNat | ValKind::Str => true,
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
        if r.kind() != ValKind::App || r.d() != 2 {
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
                    if self.is_nat_op_app(a) && !self.is_nat_op_app(b) {
                        let u = self.unfold_step(b)?;
                        if u != VAL_NONE {
                            b = self.whnf_core(u)?;
                            continue;
                        }
                    } else if self.is_nat_op_app(b) && !self.is_nat_op_app(a) {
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

        // String literal vs expanded String.ofList
        if ka == ValKind::Str {
            let exp = self.expand_string(ra.a)?;
            return self.def_eq(exp, b);
        }
        if kb == ValKind::Str {
            let exp = self.expand_string(rb.a)?;
            return self.def_eq(a, exp);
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
            (ValKind::App, ValKind::App)
                if ra.d() == rb.d() && self.def_eq_heads(ra.a, rb.a)? && self.args_eq(a, b)? =>
            {
                return Ok(true);
            }
            _ => {}
        }

        // Structure eta (when one side is a structure constructor application and the other isn't,
        // or unit-like structure eta).
        Ok(
            !(self.deriving && (self.val_is_open(a) || self.val_is_open(b)))
                && self.try_struct_eta_eq(a, b)?,
        )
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

    fn try_struct_eta_eq(&mut self, a: ValId, b: ValId) -> FResult<bool> {
        // Case 1: `a` is constructor of a non-recursive, unindexed structure
        if let Some(ctor) = self.struct_ctor_of_val(a) {
            let expanded_b = self.struct_eta(ctor, b)?;
            if expanded_b != b {
                return self.def_eq(a, expanded_b);
            }
        }
        // Case 2: `b` is constructor of a non-recursive, unindexed structure
        if let Some(ctor) = self.struct_ctor_of_val(b) {
            let expanded_a = self.struct_eta(ctor, a)?;
            if expanded_a != a {
                return self.def_eq(expanded_a, b);
            }
        }
        // Case 3: unit-like (0-field) non-recursive unindexed structure!
        let ta = self.value_type(a)?;
        let ta_w = self.whnf(ta)?;
        let th = self.head_val(ta_w);
        let thr = self.rec(th);
        if thr.kind() == ValKind::Const {
            if let Some(&st) = self.structures.get(thr.a) {
                if !st.recursive && !st.indexed && st.nfields == 0 {
                    let tb = self.value_type(b)?;
                    let tb_w = self.whnf(tb)?;
                    if self.def_eq(ta_w, tb_w)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn struct_ctor_of_val(&self, v: ValId) -> Option<u32> {
        let h = self.head_val(v);
        let hr = self.rec(h);
        if hr.kind() != ValKind::Const {
            return None;
        }
        let cm = self.constructors.get(hr.a)?;
        let st = self.structures.get(cm.family)?;
        if !st.recursive && !st.indexed && self.app_nargs(v) == (cm.nparams + cm.nfields) as usize {
            Some(hr.a)
        } else {
            None
        }
    }
}
