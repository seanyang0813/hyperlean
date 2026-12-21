//! Sound symbolic partial evaluation and compiled flat-bytecode decision trees for hot definitions.
//!
//! Inspired by symbolic rule specialization in `nano-lean` and `alien`, compiled strong-reduction
//! bytecode in Grégoire & Leroy (ICFP 2002), uncurried algebraic pattern matching in Boespflug
//! (PADL 2010), and decision-tree compilation in Maranget (2008). See `ACKNOWLEDGMENTS.md`.

use crate::ast::{Declaration, TermTag};
use crate::env::{
    pack_u64, DeriveBranch, DeriveNode, DeriveRule, Kernel, TemplateOp, HOT_NEVER, HOT_RULE_BASE,
};
use crate::error::FResult;
use crate::tables::mix_key;
use crate::value::{EnvId, ValId, ValKind, VAL_NONE};
use std::collections::HashMap;

const HOT_THRESHOLD: u64 = 32;
const MAX_DERIVATIONS: u32 = 8192;
const DERIVE_BUDGET: i64 = 1 << 15;
const MAX_ARITY: usize = 16;
const MAX_SPLITS: u32 = 4;
const MAX_NODES: usize = 64;
const TEMPLATE_NODES: usize = 256;
const MAX_CTORS: usize = 8;
const MAX_VREGS: usize = 255;
const MAX_EREGS: usize = 128;
/// Wildcard constructor universe list for parametric `Proj`-only polymorphic structure splits.
const WILDCARD_LEVELS: u32 = u32::MAX;
/// Uninhabited sentinel universe parameter name used to prove parametricity of polymorphic `Struct` splits.
/// Must fit within `LevelStore::intern_node`'s 29-bit field (`a < (1 << 29)`).
const SENTINEL_PARAM: u32 = (1 << 29) - 1;

#[derive(Clone, Copy)]
enum DeriveBlocker {
    Rec { rec_name: u32, rec_levels: u32 },
    Struct { family_name: u32 },
}

#[derive(Clone)]
struct DSlot {
    local: ValId,
    head: ValId, // 0 if unsplit
    first_child: usize,
    nchildren: usize,
}

struct CompileCtx {
    base_depth: u32,
    nslots: usize,
    val_map: HashMap<ValId, u8>,
    env_map: HashMap<EnvId, u8>,
    nvregs: u16,
    neregs: u16,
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
        allow_leaf_only: bool,
    ) -> FResult<Option<ValId>> {
        let key = pack_u64(name, levels);
        let h = mix_key(key);
        let st = self.derive.hot.get(key, h);
        if st == HOT_NEVER {
            return Ok(None);
        }
        if st >= HOT_RULE_BASE {
            return self.fire_rule((st - HOT_RULE_BASE) as u32, v, allow_leaf_only);
        }
        self.hot_step_slow(name, levels, v, decl, key, h, st, allow_leaf_only)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn hot_step_slow(
        &mut self,
        name: u32,
        levels: u32,
        v: ValId,
        decl: Declaration,
        key: u64,
        h: u64,
        st: u64,
        allow_leaf_only: bool,
    ) -> FResult<Option<ValId>> {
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
            self.fire_rule((new_st - HOT_RULE_BASE) as u32, v, allow_leaf_only)
        } else {
            Ok(None)
        }
    }

    fn fire_rule(
        &mut self,
        rule_idx: u32,
        v: ValId,
        allow_leaf_only: bool,
    ) -> FResult<Option<ValId>> {
        let rule = unsafe { *self.derive.rules.get_unchecked(rule_idx as usize) };
        if !allow_leaf_only
            && matches!(
                unsafe { *self.derive.nodes.get_unchecked(rule.root as usize) },
                DeriveNode::Leaf { .. }
            )
        {
            return Ok(None);
        }
        let arity = rule.arity as usize;
        let nargs = self.app_nargs(v);
        if nargs < arity {
            return Ok(None);
        }
        let mut env_slots_buf = [std::mem::MaybeUninit::<u32>::uninit(); 64];
        let env_slots: &mut [u32; 64] =
            unsafe { &mut *(env_slots_buf.as_mut_ptr() as *mut [u32; 64]) };
        let mut slot_len = arity;
        let arg_start = self.rec(v).b as usize;
        env_slots[..arity].copy_from_slice(&self.store.args[arg_start..arg_start + arity]);
        let mut node_idx = rule.root;
        let mut did_tco = false;
        let inst = 'tco: loop {
            let (direct, ops_start, ops_len, out_reg, nvregs, neregs) = loop {
                match unsafe { *self.derive.nodes.get_unchecked(node_idx as usize) } {
                    DeriveNode::Leaf {
                        direct,
                        ops_start,
                        ops_len,
                        out_reg,
                        nvregs,
                        neregs,
                    } => break (direct, ops_start, ops_len, out_reg, nvregs, neregs),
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
                            let want_ctor = if is_zero {
                                self.nat_zero
                            } else {
                                self.nat_succ
                            };
                            for bi in b_start..b_end {
                                let br = unsafe { *self.derive.branches.get_unchecked(bi) };
                                if br.ctor == want_ctor {
                                    if !is_zero {
                                        if slot_len >= env_slots.len() {
                                            if !did_tco {
                                                return Ok(None);
                                            }
                                            let vbase = self.val_stack.len();
                                            self.val_stack.extend_from_slice(&env_slots[..arity]);
                                            let cur = self.mk_app_from_stack(
                                                rule.self_head,
                                                vbase,
                                                vbase + arity,
                                            );
                                            self.val_stack.truncate(vbase);
                                            break 'tco cur?;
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
                                        && (br.levels == WILDCARD_LEVELS
                                            || self.levels.lists_eq(br.levels, hr.b))
                                    {
                                        if slot_len + wn > env_slots.len() {
                                            if !did_tco {
                                                return Ok(None);
                                            }
                                            let vbase = self.val_stack.len();
                                            self.val_stack.extend_from_slice(&env_slots[..arity]);
                                            let cur = self.mk_app_from_stack(
                                                rule.self_head,
                                                vbase,
                                                vbase + arity,
                                            );
                                            self.val_stack.truncate(vbase);
                                            break 'tco cur?;
                                        }
                                        if wn > 0 {
                                            let ws = self.rec(w).b as usize;
                                            env_slots[slot_len..slot_len + wn]
                                                .copy_from_slice(&self.store.args[ws..ws + wn]);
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
                            None => {
                                if !did_tco {
                                    return Ok(None);
                                }
                                let vbase = self.val_stack.len();
                                self.val_stack.extend_from_slice(&env_slots[..arity]);
                                let cur =
                                    self.mk_app_from_stack(rule.self_head, vbase, vbase + arity);
                                self.val_stack.truncate(vbase);
                                break 'tco cur?;
                            }
                        }
                    }
                }
            };
            if ops_len == 0 {
                if direct != VAL_NONE {
                    break 'tco direct;
                } else if (out_reg & 0x8000) != 0 {
                    break 'tco env_slots[(out_reg & 0x7fff) as usize];
                } else if !did_tco {
                    return Ok(None);
                } else {
                    let vbase = self.val_stack.len();
                    self.val_stack.extend_from_slice(&env_slots[..arity]);
                    let cur = self.mk_app_from_stack(rule.self_head, vbase, vbase + arity);
                    self.val_stack.truncate(vbase);
                    break 'tco cur?;
                }
            }
            let ops_s = ops_start as usize;
            let ops_l = ops_len as usize;
            if let TemplateOp::ConstApp {
                dst,
                head,
                args_start,
                args_len,
            } = unsafe { *self.derive.ops.get_unchecked(ops_s + ops_l - 1) }
            {
                if (dst as usize) == (out_reg as usize)
                    && head == rule.self_head
                    && (args_len as usize) == arity
                {
                    let mut next_slots_buf = [std::mem::MaybeUninit::<u32>::uninit(); MAX_ARITY];
                    let next_slots: &mut [u32; MAX_ARITY] =
                        unsafe { &mut *(next_slots_buf.as_mut_ptr() as *mut [u32; MAX_ARITY]) };
                    if nvregs <= 64 && neregs <= 32 {
                        let mut vregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); 64];
                        let mut eregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); 32];
                        let vregs: &mut [u32; 64] =
                            unsafe { &mut *(vregs_buf.as_mut_ptr() as *mut [u32; 64]) };
                        let eregs: &mut [u32; 32] =
                            unsafe { &mut *(eregs_buf.as_mut_ptr() as *mut [u32; 32]) };
                        self.exec_template_prefix(
                            ops_s,
                            ops_l - 1,
                            &env_slots[..slot_len],
                            vregs,
                            eregs,
                        )?;
                        let astart = args_start as usize;
                        for (j, slot_dst) in next_slots[..arity].iter_mut().enumerate() {
                            let r =
                                unsafe { *self.derive.op_args.get_unchecked(astart + j) } as usize;
                            *slot_dst = unsafe { *vregs.get_unchecked(r) };
                        }
                    } else {
                        let mut vregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); MAX_VREGS];
                        let mut eregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); MAX_EREGS];
                        let vregs: &mut [u32; MAX_VREGS] =
                            unsafe { &mut *(vregs_buf.as_mut_ptr() as *mut [u32; MAX_VREGS]) };
                        let eregs: &mut [u32; MAX_EREGS] =
                            unsafe { &mut *(eregs_buf.as_mut_ptr() as *mut [u32; MAX_EREGS]) };
                        self.exec_template_prefix(
                            ops_s,
                            ops_l - 1,
                            &env_slots[..slot_len],
                            vregs,
                            eregs,
                        )?;
                        let astart = args_start as usize;
                        for (j, slot_dst) in next_slots[..arity].iter_mut().enumerate() {
                            let r =
                                unsafe { *self.derive.op_args.get_unchecked(astart + j) } as usize;
                            *slot_dst = unsafe { *vregs.get_unchecked(r) };
                        }
                    }
                    env_slots[..arity].copy_from_slice(&next_slots[..arity]);
                    slot_len = arity;
                    node_idx = rule.root;
                    did_tco = true;
                    self.derive.fires += 1;
                    self.tick()?;
                    continue 'tco;
                }
            }
            if nvregs <= 64 && neregs <= 32 {
                let mut vregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); 64];
                let mut eregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); 32];
                let vregs: &mut [u32; 64] =
                    unsafe { &mut *(vregs_buf.as_mut_ptr() as *mut [u32; 64]) };
                let eregs: &mut [u32; 32] =
                    unsafe { &mut *(eregs_buf.as_mut_ptr() as *mut [u32; 32]) };
                self.exec_template_prefix(ops_s, ops_l, &env_slots[..slot_len], vregs, eregs)?;
                break 'tco unsafe { *vregs.get_unchecked(out_reg as usize) };
            } else {
                let mut vregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); MAX_VREGS];
                let mut eregs_buf = [std::mem::MaybeUninit::<u32>::uninit(); MAX_EREGS];
                let vregs: &mut [u32; MAX_VREGS] =
                    unsafe { &mut *(vregs_buf.as_mut_ptr() as *mut [u32; MAX_VREGS]) };
                let eregs: &mut [u32; MAX_EREGS] =
                    unsafe { &mut *(eregs_buf.as_mut_ptr() as *mut [u32; MAX_EREGS]) };
                self.exec_template_prefix(ops_s, ops_l, &env_slots[..slot_len], vregs, eregs)?;
                break 'tco unsafe { *vregs.get_unchecked(out_reg as usize) };
            }
        };
        self.derive.fires += 1;
        if nargs == arity {
            Ok(Some(inst))
        } else {
            let vbase = self.val_stack.len();
            let v_arg_start = self.rec(v).b as usize;
            self.val_stack
                .extend_from_slice(&self.store.args[v_arg_start + arity..v_arg_start + nargs]);
            let out = self.apply_from_stack(inst, vbase);
            self.val_stack.truncate(vbase);
            Ok(Some(out?))
        }
    }

    /// Execute a compiled post-order DAG template prefix sequentially with zero recursion,
    /// zero memo hashing, and zero redundant environment traversals.
    #[inline(always)]
    fn exec_template_prefix(
        &mut self,
        ops_start: usize,
        ops_len: usize,
        slots: &[ValId],
        vregs: &mut [ValId],
        eregs: &mut [EnvId],
    ) -> FResult<()> {
        let ops_end = ops_start + ops_len;
        for oi in ops_start..ops_end {
            let op = unsafe { *self.derive.ops.get_unchecked(oi) };
            match op {
                TemplateOp::Const { dst, val } => unsafe {
                    *vregs.get_unchecked_mut(dst as usize) = val;
                },
                TemplateOp::Slot { dst, slot } => unsafe {
                    *vregs.get_unchecked_mut(dst as usize) = *slots.get_unchecked(slot as usize);
                },
                TemplateOp::ConstApp {
                    dst,
                    args_len,
                    head,
                    args_start,
                } => {
                    let len = args_len as usize;
                    let astart = args_start as usize;
                    let res = if len == 1 {
                        let r0 = unsafe { *self.derive.op_args.get_unchecked(astart) } as usize;
                        let a0 = unsafe { *vregs.get_unchecked(r0) };
                        self.mk_app1(head, a0, false)?
                    } else if len == 2 {
                        let r0 = unsafe { *self.derive.op_args.get_unchecked(astart) } as usize;
                        let r1 = unsafe { *self.derive.op_args.get_unchecked(astart + 1) } as usize;
                        let a0 = unsafe { *vregs.get_unchecked(r0) };
                        let a1 = unsafe { *vregs.get_unchecked(r1) };
                        self.mk_app2(head, a0, a1, false)?
                    } else {
                        let vbase = self.val_stack.len();
                        self.val_stack.reserve(len);
                        unsafe {
                            let dst_ptr = self.val_stack.as_mut_ptr().add(vbase);
                            let reg_ptr = self.derive.op_args.as_ptr().add(astart);
                            let mut j = 0usize;
                            while j < len {
                                let r = *reg_ptr.add(j) as usize;
                                *dst_ptr.add(j) = *vregs.get_unchecked(r);
                                j += 1;
                            }
                            self.val_stack.set_len(vbase + len);
                        }
                        let r = self.mk_app_from_stack(head, vbase, vbase + len);
                        self.val_stack.truncate(vbase);
                        r?
                    };
                    unsafe {
                        *vregs.get_unchecked_mut(dst as usize) = res;
                    }
                }
                TemplateOp::Apply {
                    dst,
                    head_reg,
                    args_len,
                    args_start,
                } => {
                    let len = args_len as usize;
                    let astart = args_start as usize;
                    let hval = unsafe { *vregs.get_unchecked(head_reg as usize) };
                    let res = if len == 1 {
                        let r0 = unsafe { *self.derive.op_args.get_unchecked(astart) } as usize;
                        let a0 = unsafe { *vregs.get_unchecked(r0) };
                        self.apply1(hval, a0)?
                    } else {
                        let vbase = self.val_stack.len();
                        self.val_stack.reserve(len);
                        unsafe {
                            let dst_ptr = self.val_stack.as_mut_ptr().add(vbase);
                            let reg_ptr = self.derive.op_args.as_ptr().add(astart);
                            let mut j = 0usize;
                            while j < len {
                                let r = *reg_ptr.add(j) as usize;
                                *dst_ptr.add(j) = *vregs.get_unchecked(r);
                                j += 1;
                            }
                            self.val_stack.set_len(vbase + len);
                        }
                        let r = self.apply_from_stack(hval, vbase);
                        self.val_stack.truncate(vbase);
                        r?
                    };
                    unsafe {
                        *vregs.get_unchecked_mut(dst as usize) = res;
                    }
                }
                TemplateOp::Proj {
                    dst,
                    src_reg,
                    type_name,
                    field_idx,
                } => {
                    let src = unsafe { *vregs.get_unchecked(src_reg as usize) };
                    let res = self.mk_proj(type_name, field_idx, src)?;
                    unsafe {
                        *vregs.get_unchecked_mut(dst as usize) = res;
                    }
                }
                TemplateOp::Binder {
                    dst,
                    flags,
                    dom_reg,
                    env_reg,
                    body,
                    sub,
                } => {
                    let dom = unsafe { *vregs.get_unchecked(dom_reg as usize) };
                    let env = unsafe { *eregs.get_unchecked(env_reg as usize) };
                    let res =
                        self.mk_binder((flags & 1) != 0, (flags & 2) != 0, body, dom, env, sub)?;
                    unsafe {
                        *vregs.get_unchecked_mut(dst as usize) = res;
                    }
                }
                TemplateOp::Delayed {
                    dst,
                    env_reg,
                    expr,
                    sub,
                } => {
                    let env = unsafe { *eregs.get_unchecked(env_reg as usize) };
                    let res = self.mk_delayed(expr, env, sub)?;
                    unsafe {
                        *vregs.get_unchecked_mut(dst as usize) = res;
                    }
                }
                TemplateOp::ConstEnv { dst, env } => unsafe {
                    *eregs.get_unchecked_mut(dst as usize) = env;
                },
                TemplateOp::PushEnv {
                    dst,
                    tail_reg,
                    head_reg,
                } => {
                    let tail = unsafe { *eregs.get_unchecked(tail_reg as usize) };
                    let head = unsafe { *vregs.get_unchecked(head_reg as usize) };
                    let res = self.push_env(tail, head);
                    unsafe {
                        *eregs.get_unchecked_mut(dst as usize) = res;
                    }
                }
            }
        }
        Ok(())
    }

    fn compile_leaf(&mut self, root: ValId, base_depth: u32, nslots: usize) -> DeriveNode {
        let unusable = DeriveNode::Leaf {
            direct: VAL_NONE,
            ops_start: 0,
            ops_len: 0,
            out_reg: 0,
            nvregs: 0,
            neregs: 0,
        };
        if !self.val_is_open(root) {
            return DeriveNode::Leaf {
                direct: root,
                ops_start: 0,
                ops_len: 0,
                out_reg: 0,
                nvregs: 0,
                neregs: 0,
            };
        }
        let rr = self.rec(root);
        if rr.kind() == ValKind::Var && !rr.has_let_val() && rr.a >= base_depth {
            let idx = (rr.a - base_depth) as usize;
            if idx < nslots {
                return DeriveNode::Leaf {
                    direct: VAL_NONE,
                    ops_start: 0,
                    ops_len: 0,
                    out_reg: 0x8000 | (idx as u16),
                    nvregs: 0,
                    neregs: 0,
                };
            }
        }
        let ops_start = self.derive.ops.len();
        let args_start = self.derive.op_args.len();
        let mut ctx = CompileCtx {
            base_depth,
            nslots,
            val_map: HashMap::new(),
            env_map: HashMap::new(),
            nvregs: 0,
            neregs: 0,
        };
        match self.compile_val(root, &mut ctx) {
            Some(out_reg) => {
                let ops_len = self.derive.ops.len() - ops_start;
                if ops_len > u16::MAX as usize {
                    self.derive.ops.truncate(ops_start);
                    self.derive.op_args.truncate(args_start);
                    return unusable;
                }
                DeriveNode::Leaf {
                    direct: VAL_NONE,
                    ops_start: ops_start as u32,
                    ops_len: ops_len as u16,
                    out_reg: out_reg as u16,
                    nvregs: ctx.nvregs,
                    neregs: ctx.neregs,
                }
            }
            None => {
                self.derive.ops.truncate(ops_start);
                self.derive.op_args.truncate(args_start);
                unusable
            }
        }
    }

    fn compile_val(&mut self, v: ValId, ctx: &mut CompileCtx) -> Option<u8> {
        if let Some(&reg) = ctx.val_map.get(&v) {
            return Some(reg);
        }
        if !self.val_is_open(v) {
            if (ctx.nvregs as usize) >= MAX_VREGS {
                return None;
            }
            let dst = ctx.nvregs as u8;
            ctx.nvregs += 1;
            self.derive.ops.push(TemplateOp::Const { dst, val: v });
            ctx.val_map.insert(v, dst);
            return Some(dst);
        }
        let r = self.rec(v);
        let op = match r.kind() {
            ValKind::Var => {
                if !r.has_let_val() && r.a >= ctx.base_depth {
                    let idx = (r.a - ctx.base_depth) as usize;
                    if idx < ctx.nslots {
                        if (ctx.nvregs as usize) >= MAX_VREGS {
                            return None;
                        }
                        let dst = ctx.nvregs as u8;
                        ctx.nvregs += 1;
                        let op = TemplateOp::Slot {
                            dst,
                            slot: idx as u8,
                        };
                        self.derive.ops.push(op);
                        ctx.val_map.insert(v, dst);
                        return Some(dst);
                    }
                }
                if (ctx.nvregs as usize) >= MAX_VREGS {
                    return None;
                }
                let dst = ctx.nvregs as u8;
                ctx.nvregs += 1;
                self.derive.ops.push(TemplateOp::Const { dst, val: v });
                ctx.val_map.insert(v, dst);
                return Some(dst);
            }
            ValKind::App => {
                let start = r.b as usize;
                let len = r.d() as usize;
                if len > u16::MAX as usize {
                    return None;
                }
                let is_const_head =
                    !self.val_is_open(r.a) && self.rec(r.a).kind() == ValKind::Const;
                let head_reg = if is_const_head {
                    0
                } else {
                    self.compile_val(r.a, ctx)?
                };
                // Collect arg regs locally before appending to `op_args` so nested compiles
                // do not interleave their argument lists!
                let mut arg_regs = Vec::with_capacity(len);
                for i in 0..len {
                    let a = self.store.args[start + i];
                    arg_regs.push(self.compile_val(a, ctx)?);
                }
                if (ctx.nvregs as usize) >= MAX_VREGS {
                    return None;
                }
                let dst = ctx.nvregs as u8;
                ctx.nvregs += 1;
                let args_start = self.derive.op_args.len() as u32;
                self.derive.op_args.extend_from_slice(&arg_regs);
                if is_const_head {
                    TemplateOp::ConstApp {
                        dst,
                        args_len: len as u16,
                        head: r.a,
                        args_start,
                    }
                } else {
                    TemplateOp::Apply {
                        dst,
                        head_reg,
                        args_len: len as u16,
                        args_start,
                    }
                }
            }
            ValKind::Proj => {
                let src_reg = self.compile_val(r.b, ctx)?;
                if (ctx.nvregs as usize) >= MAX_VREGS {
                    return None;
                }
                let dst = ctx.nvregs as u8;
                ctx.nvregs += 1;
                TemplateOp::Proj {
                    dst,
                    src_reg,
                    type_name: r.a,
                    field_idx: r.d(),
                }
            }
            ValKind::Binder => {
                let dom_reg = self.compile_val(r.b, ctx)?;
                let env_reg = self.compile_env(r.c, ctx)?;
                if (ctx.nvregs as usize) >= MAX_VREGS {
                    return None;
                }
                let dst = ctx.nvregs as u8;
                ctx.nvregs += 1;
                let flags = (r.is_pi() as u8) | ((r.is_typed() as u8) << 1);
                TemplateOp::Binder {
                    dst,
                    flags,
                    dom_reg,
                    env_reg,
                    body: r.a,
                    sub: r.d(),
                }
            }
            ValKind::Delayed => {
                let env_reg = self.compile_env(r.c, ctx)?;
                if (ctx.nvregs as usize) >= MAX_VREGS {
                    return None;
                }
                let dst = ctx.nvregs as u8;
                ctx.nvregs += 1;
                TemplateOp::Delayed {
                    dst,
                    env_reg,
                    expr: r.a,
                    sub: r.d(),
                }
            }
            _ => {
                if (ctx.nvregs as usize) >= MAX_VREGS {
                    return None;
                }
                let dst = ctx.nvregs as u8;
                ctx.nvregs += 1;
                TemplateOp::Const { dst, val: v }
            }
        };
        let dst = match op {
            TemplateOp::Const { dst, .. }
            | TemplateOp::Slot { dst, .. }
            | TemplateOp::ConstApp { dst, .. }
            | TemplateOp::Apply { dst, .. }
            | TemplateOp::Proj { dst, .. }
            | TemplateOp::Binder { dst, .. }
            | TemplateOp::Delayed { dst, .. } => dst,
            _ => unreachable!(),
        };
        self.derive.ops.push(op);
        ctx.val_map.insert(v, dst);
        Some(dst)
    }

    fn compile_env(&mut self, env: EnvId, ctx: &mut CompileCtx) -> Option<u8> {
        if let Some(&reg) = ctx.env_map.get(&env) {
            return Some(reg);
        }
        if !self.env_is_open(env) {
            if (ctx.neregs as usize) >= MAX_EREGS {
                return None;
            }
            let dst = ctx.neregs as u8;
            ctx.neregs += 1;
            self.derive.ops.push(TemplateOp::ConstEnv { dst, env });
            ctx.env_map.insert(env, dst);
            return Some(dst);
        }
        let er = self.store.env_rec(env);
        let tail_reg = self.compile_env(er.tail, ctx)?;
        let head_reg = self.compile_val(er.head, ctx)?;
        if (ctx.neregs as usize) >= MAX_EREGS {
            return None;
        }
        let dst = ctx.neregs as u8;
        ctx.neregs += 1;
        self.derive.ops.push(TemplateOp::PushEnv {
            dst,
            tail_reg,
            head_reg,
        });
        ctx.env_map.insert(env, dst);
        Some(dst)
    }

    fn derive_rule(&mut self, name: u32, levels: u32, decl: Declaration) -> FResult<u64> {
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
        let ops_before = self.derive.ops.len();
        let op_args_before = self.derive.op_args.len();

        let saved_deriving = self.deriving;
        let saved_nomemo = self.nomemo;
        let saved_ite = self.ite_active;
        let outer_fuel = self.fuel;
        let saved_probe = self.probe_fuel;
        let saved_exh = self.probe_exhausted;
        let saved_vstack = self.val_stack.len();
        let saved_estack = self.expr_stack.len();
        let saved_sstack = self.succ_stack.len();
        let saved_nstack = self.nat_stack.len();
        let saved_naliases = self.nat_aliases.len();
        let saved_pstack = self.proj_stack.len();
        let saved_paliases = self.proj_aliases.len();
        let budget = (outer_fuel - 1).min(DERIVE_BUDGET);
        if budget <= 16 {
            return Ok(HOT_NEVER);
        }
        self.deriving = true;
        self.nomemo = true;
        self.ite_active = 0;
        self.fuel = budget;
        self.probe_fuel = outer_fuel;
        self.probe_exhausted = false;

        let res = self.explore_derive(
            f_val,
            arity,
            base_depth,
            dummy_ty,
            &mut slots,
            0,
            nodes_before,
            false,
        );

        let spent = budget - self.fuel;
        self.fuel = outer_fuel - spent;
        self.probe_fuel = saved_probe;
        self.probe_exhausted = saved_exh;
        self.deriving = saved_deriving;
        self.nomemo = saved_nomemo;
        self.ite_active = saved_ite;
        self.val_stack.truncate(saved_vstack);
        self.expr_stack.truncate(saved_estack);
        self.succ_stack.truncate(saved_sstack);
        self.nat_stack.truncate(saved_nstack);
        self.nat_aliases.truncate(saved_naliases);
        self.proj_stack.truncate(saved_pstack);
        self.proj_aliases.truncate(saved_paliases);

        match res {
            Ok(Some(root)) => {
                let keep = match self.derive.nodes[root as usize] {
                    DeriveNode::Split { .. } => true,
                    DeriveNode::Leaf {
                        direct,
                        ops_start,
                        ops_len,
                        out_reg,
                        neregs,
                        ..
                    } => {
                        // Only keep pure non-branching supercombinators (`neregs == 0`, no untrimmed
                        // Binder/Delayed env construction) that make progress without self-TCO.
                        let usable = neregs == 0
                            && (ops_len > 0 || direct != VAL_NONE || (out_reg & 0x8000) != 0);
                        let self_tco = ops_len > 0
                            && matches!(
                                self.derive.ops[ops_start as usize + ops_len as usize - 1],
                                TemplateOp::ConstApp {
                                    dst,
                                    head,
                                    args_len,
                                    ..
                                } if (dst as u16) == out_reg
                                    && head == f_val
                                    && (args_len as usize) == arity
                            );
                        usable && !self_tco
                    }
                };
                if !keep {
                    self.derive.nodes.truncate(nodes_before);
                    self.derive.branches.truncate(branches_before);
                    self.derive.ops.truncate(ops_before);
                    self.derive.op_args.truncate(op_args_before);
                    return Ok(HOT_NEVER);
                }
                let rule_idx = self.derive.rules.len() as u32;
                self.derive.rules.push(DeriveRule {
                    self_head: f_val,
                    arity: arity as u16,
                    root,
                });
                self.derive.num_derived += 1;
                Ok(HOT_RULE_BASE + rule_idx as u64)
            }
            _ => {
                self.derive.nodes.truncate(nodes_before);
                self.derive.branches.truncate(branches_before);
                self.derive.ops.truncate(ops_before);
                self.derive.op_args.truncate(op_args_before);
                Ok(HOT_NEVER)
            }
        }
    }

    /// Soundly verify that a compiled leaf value `v` does NOT mention `SENTINEL_PARAM`
    /// anywhere (in any Sort, Const level list, Binder/Delayed sub, or captured Env).
    /// Returns `true` if the sentinel might be mentioned (conservative on budget exhaustion).
    fn val_mentions_sentinel(&self, v: ValId, budget: &mut usize) -> bool {
        if *budget == 0 {
            return true;
        }
        *budget -= 1;
        let r = self.rec(v);
        match r.kind() {
            ValKind::Sort => self.levels.level_mentions_param(r.a, SENTINEL_PARAM),
            ValKind::Const => self.levels.list_mentions_param(r.b, SENTINEL_PARAM),
            ValKind::App => {
                if self.val_mentions_sentinel(r.a, budget) {
                    return true;
                }
                let start = r.b as usize;
                let len = r.d() as usize;
                for i in 0..len {
                    if self.val_mentions_sentinel(self.store.args[start + i], budget) {
                        return true;
                    }
                }
                false
            }
            ValKind::Proj => self.val_mentions_sentinel(r.b, budget),
            ValKind::Binder => {
                self.levels.sub_mentions_param(r.d(), SENTINEL_PARAM)
                    || self.val_mentions_sentinel(r.b, budget)
                    || self.env_mentions_sentinel(r.c, budget)
            }
            ValKind::Delayed => {
                self.levels.sub_mentions_param(r.d(), SENTINEL_PARAM)
                    || self.env_mentions_sentinel(r.c, budget)
            }
            ValKind::Var => {
                self.val_mentions_sentinel(r.b, budget)
                    || (r.has_let_val() && self.val_mentions_sentinel(r.c, budget))
            }
            _ => false,
        }
    }

    fn env_mentions_sentinel(&self, mut env: EnvId, budget: &mut usize) -> bool {
        while env != crate::value::ENV_EMPTY {
            if *budget == 0 {
                return true;
            }
            *budget -= 1;
            let er = self.store.env_rec(env);
            if self.val_mentions_sentinel(er.head, budget) {
                return true;
            }
            env = er.tail;
        }
        false
    }

    fn resolve_slot(&mut self, slots: &[DSlot], idx: usize) -> FResult<ValId> {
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

    fn find_blocker(
        &self,
        mut v: ValId,
        base_depth: u32,
        nslots: usize,
    ) -> Option<(usize, DeriveBlocker)> {
        for _ in 0..8 {
            let r = self.rec(v);
            match r.kind() {
                ValKind::Proj => {
                    let sr = self.rec(r.b);
                    if sr.kind() == ValKind::Var && !sr.has_let_val() && sr.a >= base_depth {
                        let slot_idx = (sr.a - base_depth) as usize;
                        if slot_idx < nslots {
                            if let Some(st) = self.structures.get(r.a) {
                                if !st.recursive && !st.indexed {
                                    return Some((
                                        slot_idx,
                                        DeriveBlocker::Struct { family_name: r.a },
                                    ));
                                }
                            }
                        }
                    }
                    v = r.b;
                }
                ValKind::App => {
                    let head = r.a;
                    let hr = self.rec(head);
                    if hr.kind() == ValKind::Proj {
                        v = head;
                        continue;
                    }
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
                                        return Some((
                                            slot_idx,
                                            DeriveBlocker::Rec {
                                                rec_name: hr.a,
                                                rec_levels: hr.b,
                                            },
                                        ));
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

    #[allow(clippy::too_many_arguments)]
    fn explore_derive(
        &mut self,
        f_val: ValId,
        arity: usize,
        base_depth: u32,
        dummy_ty: ValId,
        slots: &mut Vec<DSlot>,
        depth: u32,
        nodes_base: usize,
        sentinel_active: bool,
    ) -> FResult<Option<u32>> {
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
        let cur_nslots = slots.len();
        let make_leaf = |k: &mut Kernel| -> DeriveNode {
            let unusable = DeriveNode::Leaf {
                direct: VAL_NONE,
                ops_start: 0,
                ops_len: 0,
                out_reg: 0,
                nvregs: 0,
                neregs: 0,
            };
            if depth == 0 && r == app {
                return unusable;
            }
            if sentinel_active {
                let mut check_budget = TEMPLATE_NODES * 4;
                if k.val_mentions_sentinel(r, &mut check_budget) {
                    return unusable;
                }
            }
            let mut sz = 0usize;
            k.template_size(r, &mut sz);
            if sz <= TEMPLATE_NODES {
                k.compile_leaf(r, base_depth, cur_nslots)
            } else {
                unusable
            }
        };
        let Some((slot_idx, blocker)) = split else {
            let leaf_node = make_leaf(self);
            let idx = self.derive.nodes.len() as u32;
            self.derive.nodes.push(leaf_node);
            return Ok(Some(idx));
        };
        let (family_name, rec_levels_opt) = match blocker {
            DeriveBlocker::Rec {
                rec_name,
                rec_levels,
            } => {
                if sentinel_active && self.levels.list_mentions_param(rec_levels, SENTINEL_PARAM) {
                    let leaf_node = make_leaf(self);
                    let idx = self.derive.nodes.len() as u32;
                    self.derive.nodes.push(leaf_node);
                    return Ok(Some(idx));
                }
                let Some(ri) = self.recursors.get(rec_name) else {
                    let leaf_node = make_leaf(self);
                    let idx = self.derive.nodes.len() as u32;
                    self.derive.nodes.push(leaf_node);
                    return Ok(Some(idx));
                };
                if ri.rules.is_empty() || ri.rules.len() > MAX_CTORS {
                    let leaf_node = make_leaf(self);
                    let idx = self.derive.nodes.len() as u32;
                    self.derive.nodes.push(leaf_node);
                    return Ok(Some(idx));
                }
                let first_ctor = ri.rules[0].ctor_id;
                match self.constructors.get(first_ctor) {
                    Some(cm) => (cm.family, Some(rec_levels)),
                    None => {
                        let leaf_node = make_leaf(self);
                        let idx = self.derive.nodes.len() as u32;
                        self.derive.nodes.push(leaf_node);
                        return Ok(Some(idx));
                    }
                }
            }
            DeriveBlocker::Struct { family_name } => (family_name, None),
        };
        let (ctors, ind_nlevels) = {
            let Some(fm) = self.families.get(family_name) else {
                let leaf_node = make_leaf(self);
                let idx = self.derive.nodes.len() as u32;
                self.derive.nodes.push(leaf_node);
                return Ok(Some(idx));
            };
            let Some(ind_decl) = self.decls.get(family_name) else {
                let leaf_node = make_leaf(self);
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
            let leaf_node = make_leaf(self);
            let idx = self.derive.nodes.len() as u32;
            self.derive.nodes.push(leaf_node);
            return Ok(Some(idx));
        }
        let (ctor_levels, branch_levels, child_sentinel) = match rec_levels_opt {
            Some(rec_levels) => {
                let rec_ls = self.levels.list_slice(rec_levels).to_vec();
                if rec_ls.len() == ind_nlevels {
                    (rec_levels, rec_levels, sentinel_active)
                } else if rec_ls.len() == ind_nlevels + 1 {
                    let cl = self.levels.intern_list(&rec_ls[1..]);
                    (cl, cl, sentinel_active)
                } else {
                    let leaf_node = make_leaf(self);
                    let idx = self.derive.nodes.len() as u32;
                    self.derive.nodes.push(leaf_node);
                    return Ok(Some(idx));
                }
            }
            None => {
                // Proj does not inspect constructor universe levels: split monomorphic structures
                // directly, and split universe-polymorphic structures (typeclasses, Prod, Subtype,
                // etc.) using an uninhabited sentinel universe param verified absent from all leaves!
                if ind_nlevels == 0 {
                    (0, 0, sentinel_active)
                } else if ind_nlevels <= 16 {
                    let sp = self.levels.mk_param(SENTINEL_PARAM);
                    let buf = [sp; 16];
                    let cl = self.levels.intern_list(&buf[..ind_nlevels]);
                    (cl, WILDCARD_LEVELS, true)
                } else {
                    let leaf_node = make_leaf(self);
                    let idx = self.derive.nodes.len() as u32;
                    self.derive.nodes.push(leaf_node);
                    return Ok(Some(idx));
                }
            }
        };

        let mut local_branches = Vec::with_capacity(ctors.len());
        for &cid in &ctors {
            let Some(&cm) = self.constructors.get(cid) else {
                let leaf_node = make_leaf(self);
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
                child_sentinel,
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
                levels: branch_levels,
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
