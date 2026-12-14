//! Sound symbolic partial evaluation / hot-rule derivation for frequently unfolded definitions.
//!
//! Inspired by symbolic rule specialization concepts in `nano-lean` and `alien`. See `ACKNOWLEDGMENTS.md`.

use crate::ast::{Declaration, TermTag};
use crate::env::{
    pack_u64, DeriveBranch, DeriveNode, DeriveRule, Kernel, HOT_NEVER, HOT_RULE_BASE,
};
use crate::error::KResult;
use crate::tables::mix_key;
use crate::value::{EnvId, ValId, ValKind, VAL_NONE};

const HOT_THRESHOLD: u64 = 32;
const MAX_DERIVATIONS: u32 = 256;
const DERIVE_BUDGET: i64 = 1 << 15;
const MAX_ARITY: usize = 16;
const MAX_SPLITS: u32 = 3;
const MAX_NODES: usize = 64;
const TEMPLATE_NODES: usize = 256;
const MAX_CTORS: usize = 8;

#[derive(Clone)]
struct DSlot {
    local: ValId,
    head: ValId, // 0 if unsplit
    first_child: usize,
    nchildren: usize,
}

impl Kernel {
    /// Check if `(name, levels)` has a derived rule or just hit `HOT_THRESHOLD` to derive one.
    /// Zero SipHash: 1 Memo64 lookup on the hot path!
    #[inline(always)]
    pub fn try_fire_or_derive(
        &mut self,
        name: u32,
        levels: u32,
        v: ValId,
        decl: Declaration,
    ) -> KResult<Option<ValId>> {
        let key = pack_u64(name, levels);
        let h = mix_key(key);
        let st = self.derive.hot.get(key, h);
        if st == HOT_NEVER {
            return Ok(None);
        }
        if st >= HOT_RULE_BASE {
            return self.fire_rule((st - HOT_RULE_BASE) as u32, v);
        }
        self.hot_step_slow(name, levels, v, decl, key, h, st)
    }

    #[inline(never)]
    fn hot_step_slow(
        &mut self,
        name: u32,
        levels: u32,
        v: ValId,
        decl: Declaration,
        key: u64,
        h: u64,
        st: u64,
    ) -> KResult<Option<ValId>> {
        if st == 0 {
            if self.native_nat_ops.contains(name) || self.node(decl.body).tag != TermTag::Lam {
                self.derive.hot.put(key, h, HOT_NEVER);
                return Ok(None);
            }
            self.derive.hot.put(key, h, 2); // count = 1
            return Ok(None);
        }
        let next_count = st; // current count is st - 1, next is st
        if next_count < HOT_THRESHOLD {
            self.derive.hot.put(key, h, st + 1);
            return Ok(None);
        }
        if self.derive.num_derived >= MAX_DERIVATIONS {
            self.derive.hot.put(key, h, HOT_NEVER);
            return Ok(None);
        }
        let new_st = self.derive_rule(name, levels, decl)?;
        self.derive.hot.put(key, h, new_st);
        if new_st >= HOT_RULE_BASE {
            self.fire_rule((new_st - HOT_RULE_BASE) as u32, v)
        } else {
            Ok(None)
        }
    }

    fn fire_rule(&mut self, rule_idx: u32, v: ValId) -> KResult<Option<ValId>> {
        let rule = unsafe { *self.derive.rules.get_unchecked(rule_idx as usize) };
        let arity = rule.arity as usize;
        let nargs = self.app_nargs(v);
        if nargs < arity {
            return Ok(None);
        }
        let mut env_slots = [0u32; 64];
        let mut slot_len = arity;
        let arg_start = self.rec(v).b as usize;
        for i in 0..arity {
            env_slots[i] = self.store.args[arg_start + i];
        }
        let mut node_idx = rule.root;
        let template = loop {
            match unsafe { *self.derive.nodes.get_unchecked(node_idx as usize) } {
                DeriveNode::Leaf(val) => break val,
                DeriveNode::Split {
                    slot,
                    branch_start,
                    branch_len,
                } => {
                    let raw_val = env_slots[slot as usize];
                    let w = self.whnf(raw_val)?;
                    let mut matched = None;
                    let wk = self.val_kind(w);
                    let b_start = branch_start as usize;
                    let b_end = b_start + branch_len as usize;
                    if wk == ValKind::Nat || wk == ValKind::BigNat {
                        let is_zero = if wk == ValKind::Nat {
                            self.rec(w).nat_u64() == 0
                        } else {
                            self.store.bignats.limbs(self.rec(w).a as usize).is_empty()
                        };
                        let want_ctor = if is_zero { self.nat_zero } else { self.nat_succ };
                        for bi in b_start..b_end {
                            let br = unsafe { *self.derive.branches.get_unchecked(bi) };
                            if br.ctor == want_ctor {
                                if !is_zero {
                                    if slot_len >= env_slots.len() {
                                        return Ok(None);
                                    }
                                    let pred = if wk == ValKind::Nat {
                                        self.mk_nat(self.rec(w).nat_u64() - 1)
                                    } else {
                                        let bn = crate::bignat::BigNat::sub_u64_limbs(
                                            self.store.bignats.limbs(self.rec(w).a as usize),
                                            1,
                                        );
                                        self.mk_bignat(bn)
                                    };
                                    env_slots[slot_len] = pred;
                                    slot_len += 1;
                                }
                                matched = Some(br.node);
                                break;
                            }
                        }
                    } else {
                        let head = self.head_val(w);
                        let hr = self.rec(head);
                        if hr.kind() == ValKind::Const {
                            let wn = self.app_nargs(w);
                            for bi in b_start..b_end {
                                let br = unsafe { *self.derive.branches.get_unchecked(bi) };
                                if br.ctor == hr.a
                                    && br.nargs as usize == wn
                                    && self.levels.lists_eq(br.levels, hr.b)
                                {
                                    if slot_len + wn > env_slots.len() {
                                        return Ok(None);
                                    }
                                    if wn > 0 {
                                        let ws = self.rec(w).b as usize;
                                        for j in 0..wn {
                                            env_slots[slot_len + j] = self.store.args[ws + j];
                                        }
                                        slot_len += wn;
                                    }
                                    matched = Some(br.node);
                                    break;
                                }
                            }
                        }
                    }
                    match matched {
                        Some(next) => node_idx = next,
                        None => return Ok(None),
                    }
                }
            }
        };
        if template == VAL_NONE {
            return Ok(None);
        }
        self.derive.fires += 1;
        // Fast tiny direct-mapped memo on stack (no heap HashMap allocation!)
        let mut memo = [(0u32, 0u32); 64];
        let inst = self.subst_derived_locals(
            template,
            rule.base_depth,
            &env_slots[..slot_len],
            &mut memo,
        )?;
        if nargs == arity {
            Ok(Some(inst))
        } else {
            let extra = self.store.args[arg_start + arity..arg_start + nargs].to_vec();
            Ok(Some(self.apply_slice(inst, &extra)?))
        }
    }

    fn subst_derived_locals(
        &mut self,
        v: ValId,
        base_depth: u32,
        slots: &[ValId],
        memo: &mut [(u32, u32); 64],
    ) -> KResult<ValId> {
        if !self.val_is_open(v) {
            return Ok(v);
        }
        let mslot = ((v.wrapping_mul(0x9e37_79b9)) >> 26) as usize;
        if memo[mslot].0 == v {
            return Ok(memo[mslot].1);
        }
        let r = self.rec(v);
        let res = match r.kind() {
            ValKind::Var => {
                if !r.has_let_val() && r.a >= base_depth {
                    let idx = (r.a - base_depth) as usize;
                    if idx < slots.len() {
                        slots[idx]
                    } else {
                        v
                    }
                } else {
                    v
                }
            }
            ValKind::App => {
                let h = self.subst_derived_locals(r.a, base_depth, slots, memo)?;
                let start = r.b as usize;
                let len = r.d() as usize;
                let mut changed = h != r.a;
                if len <= 16 {
                    let mut tmp = [0u32; 16];
                    for i in 0..len {
                        let a = self.store.args[start + i];
                        let na = self.subst_derived_locals(a, base_depth, slots, memo)?;
                        changed |= na != a;
                        tmp[i] = na;
                    }
                    if !changed {
                        v
                    } else {
                        self.apply_slice(h, &tmp[..len])?
                    }
                } else {
                    let mut new_args = Vec::with_capacity(len);
                    for i in 0..len {
                        let a = self.store.args[start + i];
                        let na = self.subst_derived_locals(a, base_depth, slots, memo)?;
                        changed |= na != a;
                        new_args.push(na);
                    }
                    if !changed {
                        v
                    } else {
                        self.apply_slice(h, &new_args)?
                    }
                }
            }
            ValKind::Proj => {
                let s = self.subst_derived_locals(r.b, base_depth, slots, memo)?;
                if s == r.b {
                    v
                } else {
                    self.mk_proj(r.a, r.d(), s)?
                }
            }
            ValKind::Binder => {
                let dom = self.subst_derived_locals(r.b, base_depth, slots, memo)?;
                let env = self.subst_derived_env(r.c, base_depth, slots, memo)?;
                if dom == r.b && env == r.c {
                    v
                } else {
                    self.mk_binder(r.is_pi(), r.is_typed(), r.a, dom, env, r.d())?
                }
            }
            ValKind::Delayed => {
                let env = self.subst_derived_env(r.c, base_depth, slots, memo)?;
                if env == r.c {
                    v
                } else {
                    self.mk_delayed(r.a, env, r.d())?
                }
            }
            _ => v,
        };
        memo[mslot] = (v, res);
        Ok(res)
    }

    fn subst_derived_env(
        &mut self,
        env: EnvId,
        base_depth: u32,
        slots: &[ValId],
        memo: &mut [(u32, u32); 64],
    ) -> KResult<EnvId> {
        if !self.env_is_open(env) {
            return Ok(env);
        }
        let er = self.store.env_rec(env);
        let tail = self.subst_derived_env(er.tail, base_depth, slots, memo)?;
        let head = self.subst_derived_locals(er.head, base_depth, slots, memo)?;
        if tail == er.tail && head == er.head {
            Ok(env)
        } else {
            Ok(self.push_env(tail, head))
        }
    }

    fn derive_rule(&mut self, name: u32, levels: u32, decl: Declaration) -> KResult<u64> {
        let mut arity = 0usize;
        let mut cur = decl.body;
        while arity < MAX_ARITY && self.node(cur).tag == TermTag::Lam {
            arity += 1;
            cur = self.node(cur).b;
        }
        if arity == 0 {
            return Ok(HOT_NEVER);
        }
        let plen = self.levels.list_slice(decl.params_id).len();
        let ulen = self.levels.list_slice(levels).len();
        if plen != ulen {
            return Ok(HOT_NEVER);
        }

        let base_depth = (1u32 << 28) + self.derive.num_derived * 128;
        let dummy_ty = self.mk_sort(crate::level::LEVEL_ZERO);
        let mut slots = Vec::with_capacity(arity + 16);
        for i in 0..arity {
            let loc = self.mk_var(base_depth + i as u32, dummy_ty);
            slots.push(DSlot {
                local: loc,
                head: 0,
                first_child: 0,
                nchildren: 0,
            });
        }
        let f_val = self.mk_const(name, levels);
        let nodes_before = self.derive.nodes.len();
        let branches_before = self.derive.branches.len();

        let saved_deriving = self.deriving;
        let saved_nomemo = self.nomemo;
        let outer_fuel = self.fuel;
        let saved_probe = self.probe_fuel;
        let saved_exh = self.probe_exhausted;
        let saved_vstack = self.val_stack.len();
        let saved_estack = self.expr_stack.len();
        let saved_sstack = self.succ_stack.len();
        let budget = (outer_fuel - 1).min(DERIVE_BUDGET);
        if budget <= 16 {
            return Ok(HOT_NEVER);
        }
        self.deriving = true;
        self.nomemo = true;
        self.fuel = budget;
        self.probe_fuel = outer_fuel;
        self.probe_exhausted = false;

        let res =
            self.explore_derive(f_val, arity, base_depth, dummy_ty, &mut slots, 0, nodes_before);

        let spent = budget - self.fuel;
        self.fuel = outer_fuel - spent;
        self.probe_fuel = saved_probe;
        self.probe_exhausted = saved_exh;
        self.deriving = saved_deriving;
        self.nomemo = saved_nomemo;
        self.val_stack.truncate(saved_vstack);
        self.expr_stack.truncate(saved_estack);
        self.succ_stack.truncate(saved_sstack);

        match res {
            Ok(Some(root)) => {
                let keep = matches!(self.derive.nodes[root as usize], DeriveNode::Split { .. });
                if !keep {
                    self.derive.nodes.truncate(nodes_before);
                    self.derive.branches.truncate(branches_before);
                    return Ok(HOT_NEVER);
                }
                let rule_idx = self.derive.rules.len() as u32;
                self.derive.rules.push(DeriveRule {
                    arity: arity as u16,
                    base_depth,
                    root,
                });
                self.derive.num_derived += 1;
                Ok(HOT_RULE_BASE + rule_idx as u64)
            }
            _ => {
                self.derive.nodes.truncate(nodes_before);
                self.derive.branches.truncate(branches_before);
                Ok(HOT_NEVER)
            }
        }
    }

    fn resolve_slot(&mut self, slots: &[DSlot], idx: usize) -> KResult<ValId> {
        let s = &slots[idx];
        if s.head == 0 {
            return Ok(s.local);
        }
        let head = s.head;
        let fc = s.first_child;
        let nc = s.nchildren;
        let mut args = Vec::with_capacity(nc);
        for j in 0..nc {
            args.push(self.resolve_slot(slots, fc + j)?);
        }
        self.apply_slice(head, &args)
    }

    fn template_size(&self, v: ValId, count: &mut usize) {
        if !self.val_is_open(v) || *count > TEMPLATE_NODES {
            return;
        }
        *count += 1;
        let r = self.rec(v);
        match r.kind() {
            ValKind::App => {
                self.template_size(r.a, count);
                let start = r.b as usize;
                let len = r.d() as usize;
                for i in 0..len {
                    self.template_size(self.store.args[start + i], count);
                    if *count > TEMPLATE_NODES {
                        return;
                    }
                }
            }
            ValKind::Proj => self.template_size(r.b, count),
            ValKind::Binder => {
                self.template_size(r.b, count);
                *count += self.env_size(r.c) as usize;
            }
            ValKind::Delayed => {
                *count += self.env_size(r.c) as usize;
            }
            _ => {}
        }
    }

    fn find_blocker(&self, mut v: ValId, base_depth: u32, nslots: usize) -> Option<(usize, u32, u32)> {
        for _ in 0..8 {
            let r = self.rec(v);
            match r.kind() {
                ValKind::Proj => {
                    v = r.b;
                }
                ValKind::App => {
                    let head = r.a;
                    let hr = self.rec(head);
                    if hr.kind() == ValKind::Const {
                        if let Some(ri) = self.recursors.get(hr.a) {
                            let major_idx =
                                (ri.nparams + ri.nmotives + ri.nminors + ri.nindices) as usize;
                            if (r.d() as usize) > major_idx {
                                let major = self.store.app_arg(v, major_idx);
                                let mr = self.rec(major);
                                if mr.kind() == ValKind::Var
                                    && !mr.has_let_val()
                                    && mr.a >= base_depth
                                {
                                    let slot_idx = (mr.a - base_depth) as usize;
                                    if slot_idx < nslots {
                                        return Some((slot_idx, hr.a, hr.b));
                                    }
                                }
                                v = major;
                                continue;
                            }
                        }
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    fn explore_derive(
        &mut self,
        f_val: ValId,
        arity: usize,
        base_depth: u32,
        dummy_ty: ValId,
        slots: &mut Vec<DSlot>,
        depth: u32,
        nodes_base: usize,
    ) -> KResult<Option<u32>> {
        if self.derive.nodes.len() - nodes_base >= MAX_NODES {
            return Ok(None);
        }
        let mut args = Vec::with_capacity(arity);
        for i in 0..arity {
            args.push(self.resolve_slot(slots, i)?);
        }
        let app = self.apply_slice(f_val, &args)?;
        let r = self.whnf(app)?;
        let split = if depth < MAX_SPLITS {
            self.find_blocker(r, base_depth, slots.len())
        } else {
            None
        };
        let mut sz = 0usize;
        self.template_size(r, &mut sz);
        let leaf_node = DeriveNode::Leaf(if sz <= TEMPLATE_NODES { r } else { VAL_NONE });
        let Some((slot_idx, rec_name, rec_levels)) = split else {
            let idx = self.derive.nodes.len() as u32;
            self.derive.nodes.push(leaf_node);
            return Ok(Some(idx));
        };
        let family_name = {
            let Some(ri) = self.recursors.get(rec_name) else {
                let idx = self.derive.nodes.len() as u32;
                self.derive.nodes.push(leaf_node);
                return Ok(Some(idx));
            };
            if ri.rules.is_empty() || ri.rules.len() > MAX_CTORS {
                let idx = self.derive.nodes.len() as u32;
                self.derive.nodes.push(leaf_node);
                return Ok(Some(idx));
            }
            let first_ctor = ri.rules[0].ctor_id;
            match self.constructors.get(first_ctor) {
                Some(cm) => cm.family,
                None => {
                    let idx = self.derive.nodes.len() as u32;
                    self.derive.nodes.push(leaf_node);
                    return Ok(Some(idx));
                }
            }
        };
        let (ctors, ind_nlevels) = {
            let Some(fm) = self.families.get(family_name) else {
                let idx = self.derive.nodes.len() as u32;
                self.derive.nodes.push(leaf_node);
                return Ok(Some(idx));
            };
            let Some(ind_decl) = self.decls.get(family_name) else {
                let idx = self.derive.nodes.len() as u32;
                self.derive.nodes.push(leaf_node);
                return Ok(Some(idx));
            };
            (
                fm.ctors.clone(),
                self.levels.list_slice(ind_decl.params_id).len(),
            )
        };
        if ctors.is_empty() || ctors.len() > MAX_CTORS {
            let idx = self.derive.nodes.len() as u32;
            self.derive.nodes.push(leaf_node);
            return Ok(Some(idx));
        }
        let rec_ls = self.levels.list_slice(rec_levels).to_vec();
        let ctor_levels = if rec_ls.len() == ind_nlevels {
            rec_levels
        } else if rec_ls.len() == ind_nlevels + 1 {
            self.levels.intern_list(&rec_ls[1..])
        } else {
            let idx = self.derive.nodes.len() as u32;
            self.derive.nodes.push(leaf_node);
            return Ok(Some(idx));
        };

        let mut local_branches = Vec::with_capacity(ctors.len());
        for &cid in &ctors {
            let Some(&cm) = self.constructors.get(cid) else {
                let idx = self.derive.nodes.len() as u32;
                self.derive.nodes.push(leaf_node);
                return Ok(Some(idx));
            };
            let nargs = (cm.nparams + cm.nfields) as usize;
            let k = slots.len();
            if k + nargs > 60 {
                return Ok(None);
            }
            for j in 0..nargs {
                let loc = self.mk_var(base_depth + (k + j) as u32, dummy_ty);
                slots.push(DSlot {
                    local: loc,
                    head: 0,
                    first_child: 0,
                    nchildren: 0,
                });
            }
            let ctor_head = self.mk_const(cid, ctor_levels);
            slots[slot_idx].head = ctor_head;
            slots[slot_idx].first_child = k;
            slots[slot_idx].nchildren = nargs;

            let child_node = self.explore_derive(
                f_val,
                arity,
                base_depth,
                dummy_ty,
                slots,
                depth + 1,
                nodes_base,
            )?;

            slots[slot_idx].head = 0;
            slots[slot_idx].first_child = 0;
            slots[slot_idx].nchildren = 0;
            slots.truncate(k);

            let Some(cn) = child_node else {
                return Ok(None);
            };
            local_branches.push(DeriveBranch {
                ctor: cid,
                levels: ctor_levels,
                nargs: nargs as u16,
                node: cn,
            });
        }

        let branch_start = self.derive.branches.len() as u32;
        let branch_len = local_branches.len() as u16;
        self.derive.branches.extend_from_slice(&local_branches);
        let idx = self.derive.nodes.len() as u32;
        self.derive.nodes.push(DeriveNode::Split {
            slot: slot_idx as u16,
            branch_start,
            branch_len,
        });
        Ok(Some(idx))
    }
}
