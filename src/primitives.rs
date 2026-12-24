use crate::env::{Kernel, NatOp};
use crate::error::{FResult, KResult, Verdict};
use crate::level::LEVEL_ZERO;
use crate::value::{ValId, ValKind, ENV_EMPTY};

impl Kernel {
    /// Validate and cache the 6 string-literal expansion constants:
    /// `[String, Char, List.nil, List.cons, Char.ofNat, String.ofList]`.
    pub fn ensure_string_ops(&mut self) -> KResult<[u32; 6]> {
        if let Some(ops) = self.string_ops {
            return Ok(ops);
        }
        if self.nat_ty == 0 || self.nat_seq >= self.cur_seq {
            return Err(Verdict::reject("string literal without validated Nat"));
        }
        if self.string_ty == 0 || self.string_seq >= self.cur_seq {
            return Err(Verdict::reject(
                "string literal without validated String inductive",
            ));
        }
        let get = |k: &Kernel, path: &[&[u8]]| -> KResult<u32> {
            let id = k
                .names
                .lookup_path(path)
                .ok_or_else(|| Verdict::reject("missing string literal primitive"))?;
            if k.get_decl(id).is_none() {
                return Err(Verdict::reject("undeclared string literal primitive"));
            }
            Ok(id)
        };
        let string = get(self, &[b"String"])?;
        let chars = get(self, &[b"Char"])?;
        let list = get(self, &[b"List"])?;
        let nil = get(self, &[b"List", b"nil"])?;
        let cons = get(self, &[b"List", b"cons"])?;
        let ofnat = get(self, &[b"Char", b"ofNat"])?;
        let oflist = get(self, &[b"String", b"ofList"])?;

        let saved_nomemo = self.nomemo;
        self.nomemo = true;
        let r = self.check_string_types(string, chars, list, nil, cons, ofnat, oflist);
        let res = self.finish_fast(r);
        self.nomemo = saved_nomemo;
        res?;

        let ops = [string, chars, nil, cons, ofnat, oflist];
        self.string_ops = Some(ops);
        Ok(ops)
    }

    fn prim_type(&mut self, id: u32, us: &[u32]) -> FResult<ValId> {
        let Some(&d) = self.decls.get(id) else {
            return Err(self.reject("missing primitive declaration"));
        };
        if self.levels.list_slice(d.params_id).len() != us.len() {
            return Err(self.reject("incorrect primitive universe arity"));
        }
        let ls = self.levels.intern_list(us);
        let sub = self.levels.intern_sub(d.params_id, ls);
        self.eval(d.ty, ENV_EMPTY, sub)
    }

    fn check_pi_dom_and_enter(
        &mut self,
        pi: ValId,
        arg: ValId,
        expected_dom: ValId,
    ) -> FResult<ValId> {
        let pi = self.expect_pi(pi)?;
        let dom = self.rec(pi).b;
        if !self.rigid(dom, expected_dom)? {
            return Err(self.reject("incorrect primitive domain type"));
        }
        self.enter_binder(pi, arg)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_string_types(
        &mut self,
        string: u32,
        chars: u32,
        list: u32,
        nil: u32,
        cons: u32,
        ofnat: u32,
        oflist: u32,
    ) -> FResult<()> {
        let one = self.levels.mk_succ(LEVEL_ZERO);
        let star = self.mk_sort(one);
        let st = self.prim_type(string, &[])?;
        if !self.rigid(st, star)? {
            return Err(self.reject("incorrect String type"));
        }
        let ct = self.prim_type(chars, &[])?;
        if !self.rigid(ct, star)? {
            return Err(self.reject("incorrect Char type"));
        }
        let char_v = self.mk_const(chars, 0);
        let u0 = self.levels.intern_list(&[LEVEL_ZERO]);
        let list_c = self.mk_const(list, u0);
        let list_char = self.apply1(list_c, char_v)?;

        let lt = self.prim_type(list, &[LEVEL_ZERO])?;
        let lt_res = self.check_pi_dom_and_enter(lt, char_v, star)?;
        if !self.rigid(lt_res, star)? {
            return Err(self.reject("incorrect List type"));
        }
        let nt = self.prim_type(nil, &[LEVEL_ZERO])?;
        let nt_res = self.check_pi_dom_and_enter(nt, char_v, star)?;
        if !self.rigid(nt_res, list_char)? {
            return Err(self.reject("incorrect List.nil type"));
        }
        let const_t = self.prim_type(cons, &[LEVEL_ZERO])?;
        let const_c = self.check_pi_dom_and_enter(const_t, char_v, star)?;
        let x_char = self.mk_var(1 << 29, char_v);
        let const_c2 = self.check_pi_dom_and_enter(const_c, x_char, char_v)?;
        let x_list = self.mk_var((1 << 29) + 1, list_char);
        let const_res = self.check_pi_dom_and_enter(const_c2, x_list, list_char)?;
        if !self.rigid(const_res, list_char)? {
            return Err(self.reject("incorrect List.cons type"));
        }

        let nat_v = self.mk_const(self.nat_ty, 0);
        let x_nat = self.mk_var((1 << 29) + 2, nat_v);
        let on_t = self.prim_type(ofnat, &[])?;
        let on_res = self.check_pi_dom_and_enter(on_t, x_nat, nat_v)?;
        if !self.rigid(on_res, char_v)? {
            return Err(self.reject("incorrect Char.ofNat type"));
        }
        let ol_t = self.prim_type(oflist, &[])?;
        let ol_res = self.check_pi_dom_and_enter(ol_t, x_list, list_char)?;
        let str_v = self.mk_const(string, 0);
        if !self.rigid(ol_res, str_v)? {
            return Err(self.reject("incorrect String.ofList type"));
        }
        Ok(())
    }

    /// Validate `String` for export format `3.2.0` string literals.
    /// Requires a structurally verified `String` inductive (`String.ofByteArray : ByteArray → ... → String`).
    pub fn ensure_string_type_320(&mut self) -> KResult<u32> {
        if self.string_ty != 0 && self.string_seq < self.cur_seq {
            return Ok(self.string_ty);
        }
        Err(Verdict::reject(
            "String literal without validated String inductive",
        ))
    }

    /// Validate `ByteArray` for export format `3.2.0` byte array literals.
    /// Requires a structurally verified `ByteArray` inductive (`ByteArray.mk : Array UInt8 → ByteArray`).
    pub fn ensure_byte_array_type(&mut self) -> KResult<u32> {
        if self.byte_array_ty != 0 && self.byte_array_seq < self.cur_seq {
            return Ok(self.byte_array_ty);
        }
        Err(Verdict::reject(
            "ByteArray literal without validated ByteArray inductive",
        ))
    }

    /// Validate and cache `[UInt8, List.nil, List.cons, Array.mk, UInt8.ofNat]` for
    /// `ByteArray.data` literal projection (`Proj(ByteArray, 0, ByteArrayLit)`).
    pub fn ensure_byte_array_data_ops(&mut self) -> KResult<[u32; 5]> {
        if let Some(ops) = self.byte_array_data_ops {
            return Ok(ops);
        }
        if self.nat_ty == 0 || self.nat_seq >= self.cur_seq {
            return Err(Verdict::reject("ByteArray literal projection without Nat"));
        }
        let get = |k: &Kernel, path: &[&[u8]]| -> KResult<u32> {
            let id = k
                .names
                .lookup_path(path)
                .ok_or_else(|| Verdict::reject("missing ByteArray projection primitive"))?;
            if k.get_decl(id).is_none() {
                return Err(Verdict::reject("undeclared ByteArray projection primitive"));
            }
            Ok(id)
        };
        let uint8 = get(self, &[b"UInt8"])?;
        let list = get(self, &[b"List"])?;
        let nil = get(self, &[b"List", b"nil"])?;
        let cons = get(self, &[b"List", b"cons"])?;
        let array = get(self, &[b"Array"])?;
        let array_mk = get(self, &[b"Array", b"mk"])?;
        let uint8_of_nat = get(self, &[b"UInt8", b"ofNat"])?;

        let saved_nomemo = self.nomemo;
        self.nomemo = true;
        let r =
            self.check_byte_array_data_types(uint8, list, nil, cons, array, array_mk, uint8_of_nat);
        let res = self.finish_fast(r);
        self.nomemo = saved_nomemo;
        res?;

        let ops = [uint8, nil, cons, array_mk, uint8_of_nat];
        self.byte_array_data_ops = Some(ops);
        Ok(ops)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_byte_array_data_types(
        &mut self,
        uint8: u32,
        list: u32,
        nil: u32,
        cons: u32,
        array: u32,
        array_mk: u32,
        uint8_of_nat: u32,
    ) -> FResult<()> {
        let one = self.levels.mk_succ(LEVEL_ZERO);
        let star = self.mk_sort(one);
        let ut = self.prim_type(uint8, &[])?;
        if !self.rigid(ut, star)? {
            return Err(self.reject("incorrect UInt8 type"));
        }
        let u8_v = self.mk_const(uint8, 0);
        let u0 = self.levels.intern_list(&[LEVEL_ZERO]);
        let list_c = self.mk_const(list, u0);
        let list_u8 = self.apply1(list_c, u8_v)?;
        let arr_c = self.mk_const(array, u0);
        let arr_u8 = self.apply1(arr_c, u8_v)?;

        let lt = self.prim_type(list, &[LEVEL_ZERO])?;
        let lt_res = self.check_pi_dom_and_enter(lt, u8_v, star)?;
        if !self.rigid(lt_res, star)? {
            return Err(self.reject("incorrect List type"));
        }
        let nt = self.prim_type(nil, &[LEVEL_ZERO])?;
        let nt_res = self.check_pi_dom_and_enter(nt, u8_v, star)?;
        if !self.rigid(nt_res, list_u8)? {
            return Err(self.reject("incorrect List.nil type"));
        }
        let ct = self.prim_type(cons, &[LEVEL_ZERO])?;
        let c1 = self.check_pi_dom_and_enter(ct, u8_v, star)?;
        let x_u8 = self.mk_var(1 << 29, u8_v);
        let c2 = self.check_pi_dom_and_enter(c1, x_u8, u8_v)?;
        let x_list = self.mk_var((1 << 29) + 1, list_u8);
        let c_res = self.check_pi_dom_and_enter(c2, x_list, list_u8)?;
        if !self.rigid(c_res, list_u8)? {
            return Err(self.reject("incorrect List.cons type"));
        }
        let amkt = self.prim_type(array_mk, &[LEVEL_ZERO])?;
        let amk1 = self.check_pi_dom_and_enter(amkt, u8_v, star)?;
        let amk_res = self.check_pi_dom_and_enter(amk1, x_list, list_u8)?;
        if !self.rigid(amk_res, arr_u8)? {
            return Err(self.reject("incorrect Array.mk type"));
        }
        let nat_v = self.mk_const(self.nat_ty, 0);
        let x_nat = self.mk_var((1 << 29) + 2, nat_v);
        let ont = self.prim_type(uint8_of_nat, &[])?;
        let on_res = self.check_pi_dom_and_enter(ont, x_nat, nat_v)?;
        if !self.rigid(on_res, u8_v)? {
            return Err(self.reject("incorrect UInt8.ofNat type"));
        }
        Ok(())
    }

    /// Fast O(1) filter for definitions that could possibly be certified (`Nat.<op>`, `ByteArray.<op>`, or `ite`).
    #[inline(always)]
    pub fn is_certifiable_def_name(&self, name: u32) -> bool {
        if self.nat_ty == 0 {
            return false;
        }
        let parent = self.names.parent(name);
        if parent == self.nat_ty {
            return self.names.is_str(name);
        }
        if self.byte_array_ty != 0 && parent == self.byte_array_ty {
            return self.names.is_str(name);
        }
        parent == 0 && self.names.is_str(name) && self.names.str_bytes(name) == b"ite"
    }

    /// Certify newly defined Nat/ByteArray operations by verifying their actual defining equations!
    /// Soundness guarantee: a forged `Nat.add`, `Nat.log2`, or `ByteArray.size` will NOT be certified as native!
    pub fn try_certify_def(&mut self, name: u32, seq: u32) -> KResult<()> {
        if self.nat_ty == 0 {
            return Ok(());
        }
        // Check if `name` is `Nat.<op>`, `ByteArray.<op>`, or `ite`
        let parent = self.names.parent(name);
        if parent == self.nat_ty && self.names.is_str(name) {
            let op = match self.names.str_bytes(name) {
                b"add" => Some(NatOp::Add),
                b"sub" => Some(NatOp::Sub),
                b"mul" => Some(NatOp::Mul),
                b"pow" => Some(NatOp::Pow),
                b"div" => Some(NatOp::Div),
                b"mod" => Some(NatOp::Mod),
                b"gcd" => Some(NatOp::Gcd),
                b"beq" => Some(NatOp::Beq),
                b"ble" => Some(NatOp::Ble),
                b"land" => Some(NatOp::Land),
                b"lor" => Some(NatOp::Lor),
                b"xor" => Some(NatOp::Xor),
                b"shiftLeft" => Some(NatOp::ShiftLeft),
                b"shiftRight" => Some(NatOp::ShiftRight),
                _ => None,
            };
            if let Some(op) = op {
                if self.certify_nat_op(name, op) {
                    self.shared_mut().native_nat_ops.insert(name, op);
                    self.set_head_class(name, crate::env::HC_NAT_OP);
                }
            }
        } else if self.byte_array_ty != 0 && parent == self.byte_array_ty && self.names.is_str(name)
        {
            let op = match self.names.str_bytes(name) {
                b"size" => Some(NatOp::ByteArraySize),
                b"getAsNat!" => Some(NatOp::ByteArrayGetAsNat),
                _ => None,
            };
            if let Some(op) = op {
                if self.certify_byte_array_op(name, op) {
                    self.shared_mut().native_nat_ops.insert(name, op);
                    self.set_head_class(name, crate::env::HC_NAT_OP);
                }
            }
        } else if parent == 0 && self.names.is_str(name) && self.names.str_bytes(name) == b"ite" {
            self.try_certify_ite(name, seq);
        }
        Ok(())
    }

    fn certify_byte_array_op(&mut self, name: u32, op: NatOp) -> bool {
        let Some(&d) = self.decls.get(name) else {
            return false;
        };
        if !self.levels.list_slice(d.params_id).is_empty() || d.body == 0 {
            return false;
        }
        let Ok(data_ops) = self.ensure_byte_array_data_ops() else {
            return false;
        };
        let Some(ba_mk) = self.names.lookup_str(self.byte_array_ty, b"mk") else {
            return false;
        };
        if !self.constructors.contains(ba_mk) {
            return false;
        }
        let saved_nomemo = self.nomemo;
        let saved_fuel = self.fuel;
        let saved_probe = self.probe_fuel;
        let saved_exh = self.probe_exhausted;
        self.nomemo = true;
        self.fuel = 100_000;
        self.probe_fuel = 100_000;
        self.probe_exhausted = false;
        let r = self.verify_byte_array_op_inner(name, op, ba_mk, data_ops);
        let ok = self.finish_fast(r).unwrap_or(false);
        self.nomemo = saved_nomemo;
        self.fuel = saved_fuel;
        self.probe_fuel = saved_probe;
        self.probe_exhausted = saved_exh;
        ok
    }

    fn verify_byte_array_op_inner(
        &mut self,
        name: u32,
        op: NatOp,
        ba_mk: u32,
        data_ops: [u32; 5],
    ) -> FResult<bool> {
        let [uint8_id, array_mk, list_nil, list_cons, _uint8_of_nat] = data_ops;
        let nat = self.mk_const(self.nat_ty, 0);
        let ba = self.mk_const(self.byte_array_ty, 0);
        let u8_ty = self.mk_const(uint8_id, 0);
        let Some(list_id) = self.names.lookup_path(&[b"List"]) else {
            return Ok(false);
        };
        let d = *self.decls.get(name).unwrap();
        let ty = self.eval(d.ty, ENV_EMPTY, 0)?;
        let f = self.mk_const(name, 0);
        let x_ba = self.mk_var(1 << 29, ba);
        let us0 = self.levels.intern_list(&[LEVEL_ZERO]);
        let list_c = self.mk_const(list_id, us0);
        let list_u8_ty = self.apply1(list_c, u8_ty)?;
        let nil_c = self.mk_const(list_nil, us0);
        let nil_v = self.apply1(nil_c, u8_ty)?;
        let cons_c = self.mk_const(list_cons, us0);
        let arr_mk_c = self.mk_const(array_mk, us0);
        let ba_mk_c = self.mk_const(ba_mk, 0);

        let x_u8 = self.mk_var((1 << 29) + 2, u8_ty);
        let xs_v = self.mk_var((1 << 29) + 3, list_u8_ty);
        let cons_v = self.apply_slice(cons_c, &[u8_ty, x_u8, xs_v])?;
        let arr_nil = self.apply_slice(arr_mk_c, &[u8_ty, nil_v])?;
        let arr_tail = self.apply_slice(arr_mk_c, &[u8_ty, xs_v])?;
        let arr_cons = self.apply_slice(arr_mk_c, &[u8_ty, cons_v])?;
        let ba_nil = self.apply1(ba_mk_c, arr_nil)?;
        let ba_tail = self.apply1(ba_mk_c, arr_tail)?;
        let ba_cons = self.apply1(ba_mk_c, arr_cons)?;

        match op {
            NatOp::ByteArraySize => {
                let t1 = self.check_pi_dom_and_enter(ty, x_ba, ba)?;
                if !self.rigid(t1, nat)? {
                    return Ok(false);
                }
                let zero = self.mk_const(self.nat_zero, 0);
                let succ = self.mk_const(self.nat_succ, 0);
                let sz_nil = self.apply1(f, ba_nil)?;
                let sz_cons = self.apply1(f, ba_cons)?;
                let sz_tail = self.apply1(f, ba_tail)?;
                let succ_tail = self.apply1(succ, sz_tail)?;
                Ok(self.def_eq(sz_nil, zero)? && self.def_eq(sz_cons, succ_tail)?)
            }
            NatOp::ByteArrayGetAsNat => {
                let x_nat = self.mk_var((1 << 29) + 1, nat);
                let t1 = self.check_pi_dom_and_enter(ty, x_ba, ba)?;
                let t2 = self.check_pi_dom_and_enter(t1, x_nat, nat)?;
                if !self.rigid(t2, nat)? {
                    return Ok(false);
                }
                let Some(u8_to_nat) = self.names.lookup_str(uint8_id, b"toNat") else {
                    return Ok(false);
                };
                if !self.decls.contains(u8_to_nat) {
                    return Ok(false);
                }
                let zero = self.mk_const(self.nat_zero, 0);
                let succ = self.mk_const(self.nat_succ, 0);
                let succ_i = self.apply1(succ, x_nat)?;
                let r_nil = self.apply_slice(f, &[ba_nil, x_nat])?;
                let r_cons0 = self.apply_slice(f, &[ba_cons, zero])?;
                let to_nat_c = self.mk_const(u8_to_nat, 0);
                let exp_0 = self.apply1(to_nat_c, x_u8)?;
                let r_cons_s = self.apply_slice(f, &[ba_cons, succ_i])?;
                let r_tail_i = self.apply_slice(f, &[ba_tail, x_nat])?;
                Ok(self.def_eq(r_nil, zero)?
                    && self.def_eq(r_cons0, exp_0)?
                    && self.def_eq(r_cons_s, r_tail_i)?)
            }
            _ => Ok(false),
        }
    }

    /// Sound verification of Nat primitive definitions against their mathematical specification
    /// on symbolic variables + base cases (so forged definitions like `nat-log2-not-native-bad`
    /// are NEVER accelerated!).
    fn certify_nat_op(&mut self, name: u32, op: NatOp) -> bool {
        let Some(&d) = self.decls.get(name) else {
            return false;
        };
        if !self.levels.list_slice(d.params_id).is_empty() || d.body == 0 {
            return false;
        }
        // Run verification in isolated scratch/nomemo so we don't pollute durable caches
        let saved_nomemo = self.nomemo;
        let saved_fuel = self.fuel;
        let saved_probe = self.probe_fuel;
        let saved_exh = self.probe_exhausted;
        self.nomemo = true;
        self.fuel = 100_000;
        self.probe_fuel = 100_000;
        self.probe_exhausted = false;
        let r = self.verify_nat_op_inner(name, op);
        let ok = self.finish_fast(r).unwrap_or(false);
        self.nomemo = saved_nomemo;
        self.fuel = saved_fuel;
        self.probe_fuel = saved_probe;
        self.probe_exhausted = saved_exh;
        ok
    }

    fn verify_nat_op_inner(&mut self, name: u32, op: NatOp) -> FResult<bool> {
        let nat = self.mk_const(self.nat_ty, 0);
        let bool_ty = if self.bool_ty != 0 {
            self.mk_const(self.bool_ty, 0)
        } else {
            0
        };
        let ret_ty = match op {
            NatOp::Beq | NatOp::Ble => {
                if bool_ty == 0 {
                    return Ok(false);
                }
                bool_ty
            }
            _ => nat,
        };
        // 1. Verify exact type: Nat -> Nat -> ret_ty
        let d = *self.decls.get(name).unwrap();
        let ty = self.eval(d.ty, ENV_EMPTY, 0)?;
        let a = self.mk_var(1 << 29, nat);
        let b = self.mk_var((1 << 29) + 1, nat);
        let t1 = self.check_pi_dom_and_enter(ty, a, nat)?;
        let t2 = self.check_pi_dom_and_enter(t1, b, nat)?;
        if !self.rigid(t2, ret_ty)? {
            return Ok(false);
        }

        let f = self.mk_const(name, 0);
        let zero = self.mk_const(self.nat_zero, 0);
        let succ = self.mk_const(self.nat_succ, 0);
        let sa = self.apply1(succ, a)?;
        let sb = self.apply1(succ, b)?;

        // 2. Verify defining structural equations universally over symbolic `a, b : Nat`!
        match op {
            NatOp::Add => {
                // add a 0 = a  AND  add a (succ b) = succ (add a b)
                let lhs0 = self.apply_slice(f, &[a, zero])?;
                let lhs1 = self.apply_slice(f, &[a, sb])?;
                let inner = self.apply_slice(f, &[a, b])?;
                let rhs1 = self.apply1(succ, inner)?;
                Ok(self.def_eq(lhs0, a)? && self.def_eq(lhs1, rhs1)?)
            }
            NatOp::Sub => {
                // pred 0 = 0, pred (succ a) = a, sub a 0 = a, sub a (succ b) = pred (sub a b)
                let Some(pred_id) = self.names.lookup_str(self.nat_ty, b"pred") else {
                    return Ok(false);
                };
                let Some(&pd) = self.decls.get(pred_id) else {
                    return Ok(false);
                };
                if !self.levels.list_slice(pd.params_id).is_empty() {
                    return Ok(false);
                }
                let pty = self.eval(pd.ty, ENV_EMPTY, 0)?;
                let pt1 = self.check_pi_dom_and_enter(pty, a, nat)?;
                if !self.rigid(pt1, nat)? {
                    return Ok(false);
                }
                let pred_f = self.mk_const(pred_id, 0);
                let p0 = self.apply1(pred_f, zero)?;
                let ps = self.apply1(pred_f, sa)?;
                let s0 = self.apply_slice(f, &[a, zero])?;
                let ss = self.apply_slice(f, &[a, sb])?;
                let sab = self.apply_slice(f, &[a, b])?;
                let psab = self.apply1(pred_f, sab)?;
                Ok(self.def_eq(p0, zero)?
                    && self.def_eq(ps, a)?
                    && self.def_eq(s0, a)?
                    && self.def_eq(ss, psab)?)
            }
            NatOp::Mul => {
                // mul a 0 = 0  AND  mul a (succ b) = add (mul a b) a (or add a (mul a b))
                let Some(add_id) = self.names.lookup_str(self.nat_ty, b"add") else {
                    return Ok(false);
                };
                if !self.native_nat_ops.contains(add_id) {
                    return Ok(false);
                }
                let add_f = self.mk_const(add_id, 0);
                let l0 = self.apply_slice(f, &[a, zero])?;
                let l1 = self.apply_slice(f, &[a, sb])?;
                let mab = self.apply_slice(f, &[a, b])?;
                let r1a = self.apply_slice(add_f, &[mab, a])?;
                let r1b = self.apply_slice(add_f, &[a, mab])?;
                Ok(self.def_eq(l0, zero)? && (self.def_eq(l1, r1a)? || self.def_eq(l1, r1b)?))
            }
            NatOp::Pow => {
                // pow a 0 = 1  AND  pow a (succ b) = mul (pow a b) a (or mul a (pow a b))
                let Some(mul_id) = self.names.lookup_str(self.nat_ty, b"mul") else {
                    return Ok(false);
                };
                if !self.native_nat_ops.contains(mul_id) {
                    return Ok(false);
                }
                let mul_f = self.mk_const(mul_id, 0);
                let one = self.apply1(succ, zero)?;
                let l0 = self.apply_slice(f, &[a, zero])?;
                let l1 = self.apply_slice(f, &[a, sb])?;
                let pab = self.apply_slice(f, &[a, b])?;
                let r1a = self.apply_slice(mul_f, &[pab, a])?;
                let r1b = self.apply_slice(mul_f, &[a, pab])?;
                Ok(self.def_eq(l0, one)? && (self.def_eq(l1, r1a)? || self.def_eq(l1, r1b)?))
            }
            NatOp::Beq => {
                let b_true = self.mk_const(self.bool_true, 0);
                let b_false = self.mk_const(self.bool_false, 0);
                let l00 = self.apply_slice(f, &[zero, zero])?;
                let l0s = self.apply_slice(f, &[zero, sb])?;
                let ls0 = self.apply_slice(f, &[sa, zero])?;
                let lss = self.apply_slice(f, &[sa, sb])?;
                let rss = self.apply_slice(f, &[a, b])?;
                Ok(self.def_eq(l00, b_true)?
                    && self.def_eq(l0s, b_false)?
                    && self.def_eq(ls0, b_false)?
                    && self.def_eq(lss, rss)?)
            }
            NatOp::Ble => {
                let b_true = self.mk_const(self.bool_true, 0);
                let b_false = self.mk_const(self.bool_false, 0);
                let l0b = self.apply_slice(f, &[zero, b])?;
                let ls0 = self.apply_slice(f, &[sa, zero])?;
                let lss = self.apply_slice(f, &[sa, sb])?;
                let rss = self.apply_slice(f, &[a, b])?;
                Ok(self.def_eq(l0b, b_true)?
                    && self.def_eq(ls0, b_false)?
                    && self.def_eq(lss, rss)?)
            }
            NatOp::Div => self.verify_nat_div(f, nat, zero, succ, a, b),
            NatOp::Mod => self.verify_nat_mod(f, nat, zero, succ, a, b),
            NatOp::Gcd => self.verify_nat_gcd(f, nat, zero, succ, a, b),
            NatOp::Land => self.verify_nat_bitwise_op(f, a, b, [false, false, false, true]),
            NatOp::Lor => self.verify_nat_bitwise_op(f, a, b, [false, true, true, true]),
            NatOp::Xor => self.verify_nat_bitwise_op(f, a, b, [false, true, true, false]),
            NatOp::ShiftLeft => {
                // shiftLeft a 0 = a AND shiftLeft a (succ b) = shiftLeft (2 * a) b (or a + a, or 2 * shiftLeft a b)
                let add_id = self.names.lookup_str(self.nat_ty, b"add");
                let mul_id = self.names.lookup_str(self.nat_ty, b"mul");
                let l0 = self.apply_slice(f, &[a, zero])?;
                if !self.def_eq(l0, a)? {
                    return Ok(false);
                }
                let l1 = self.apply_slice(f, &[a, sb])?;
                let one = self.apply1(succ, zero)?;
                let two = self.apply1(succ, one)?;
                if let Some(mid) = mul_id.filter(|&id| self.native_nat_ops.contains(id)) {
                    let mul_f = self.mk_const(mid, 0);
                    let two_a = self.apply_slice(mul_f, &[two, a])?;
                    let r1 = self.apply_slice(f, &[two_a, b])?;
                    if self.def_eq(l1, r1)? {
                        return Ok(true);
                    }
                    let sl_ab = self.apply_slice(f, &[a, b])?;
                    let r2 = self.apply_slice(mul_f, &[two, sl_ab])?;
                    if self.def_eq(l1, r2)? {
                        return Ok(true);
                    }
                }
                if let Some(aid) = add_id.filter(|&id| self.native_nat_ops.contains(id)) {
                    let add_f = self.mk_const(aid, 0);
                    let a_plus_a = self.apply_slice(add_f, &[a, a])?;
                    let r3 = self.apply_slice(f, &[a_plus_a, b])?;
                    if self.def_eq(l1, r3)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            NatOp::ShiftRight => {
                // shiftRight a 0 = a AND shiftRight a (succ b) = div (shiftRight a b) 2 (or shiftRight (div a 2) b)
                let Some(div_id) = self.names.lookup_str(self.nat_ty, b"div") else {
                    return Ok(false);
                };
                if !self.native_nat_ops.contains(div_id) {
                    return Ok(false);
                }
                let l0 = self.apply_slice(f, &[a, zero])?;
                if !self.def_eq(l0, a)? {
                    return Ok(false);
                }
                let l1 = self.apply_slice(f, &[a, sb])?;
                let one = self.apply1(succ, zero)?;
                let two = self.apply1(succ, one)?;
                let div_f = self.mk_const(div_id, 0);
                let sr_ab = self.apply_slice(f, &[a, b])?;
                let r1 = self.apply_slice(div_f, &[sr_ab, two])?;
                if self.def_eq(l1, r1)? {
                    return Ok(true);
                }
                let a_div_2 = self.apply_slice(div_f, &[a, two])?;
                let r2 = self.apply_slice(f, &[a_div_2, b])?;
                self.def_eq(l1, r2)
            }
            NatOp::ByteArraySize | NatOp::ByteArrayGetAsNat => Ok(false),
        }
    }

    /// Symbolically verify that `dec_le : Nat -> Nat -> Decidable (a <= b)` satisfies
    /// `decLe 0 b = isTrue _`, `decLe (succ a) 0 = isFalse _`, `decLe (succ a) (succ b) = decLe a b`.
    fn verify_nat_dec_le(&mut self, dec_le_id: u32, nat: ValId, zero: ValId, succ: ValId) -> FResult<bool> {
        let Some(dec_id) = self.names.lookup_path(&[b"Decidable"]) else {
            return Ok(false);
        };
        let Some(is_true) = self.names.lookup_str(dec_id, b"isTrue") else {
            return Ok(false);
        };
        let Some(is_false) = self.names.lookup_str(dec_id, b"isFalse") else {
            return Ok(false);
        };
        let f = self.mk_const(dec_le_id, 0);
        let a = self.mk_var((1 << 29) + 10, nat);
        let b = self.mk_var((1 << 29) + 11, nat);
        let sa = self.apply1(succ, a)?;
        let sb = self.apply1(succ, b)?;
        let app0 = self.apply_slice(f, &[zero, b])?;
        let w0 = self.whnf(app0)?;
        let h0 = self.rec(self.head_val(w0));
        if h0.kind() != ValKind::Const || h0.a != is_true {
            return Ok(false);
        }
        let app1 = self.apply_slice(f, &[sa, zero])?;
        let w1 = self.whnf(app1)?;
        let h1 = self.rec(self.head_val(w1));
        if h1.kind() != ValKind::Const || h1.a != is_false {
            return Ok(false);
        }
        let lss = self.apply_slice(f, &[sa, sb])?;
        let rss = self.apply_slice(f, &[a, b])?;
        self.def_eq(lss, rss)
    }

    /// Extract `(then_val, else_val)` from a WHNF branch on `y <= x` (handles Lean 4.34/4.36
    /// nested `Decidable.rec` / `dite` on `Nat.decLe y x` and Lean 4.38 `Bool.rec` on `Nat.ble y x`).
    fn extract_ble_branch(
        &mut self,
        w: ValId,
        y: ValId,
        x: ValId,
        nat: ValId,
        zero: ValId,
        succ: ValId,
    ) -> FResult<Option<(ValId, ValId)>> {
        // Unified fast path: `Bool.rec` or (nested) `Decidable.rec` whose underlying boolean condition is `Nat.ble y x`
        if let Some((cond_raw, then_v, else_v)) = self.extract_bool_cond_raw(w)? {
            if let Some(ble_id) = self.names.lookup_str(self.nat_ty, b"ble") {
                if self.native_nat_ops.get(ble_id) == Some(&NatOp::Ble) {
                    let ble_c = self.mk_const(ble_id, 0);
                    let ble_yx = self.apply_slice(ble_c, &[y, x])?;
                    if self.def_eq(cond_raw, ble_yx)? {
                        return Ok(Some((then_v, else_v)));
                    }
                }
            }
        }
        // Fallback: `Decidable.rec` directly on a 2-arg `Nat.decLe y x` without `Bool.rec`
        let head = self.head_val(w);
        let hr = self.rec(head);
        if hr.kind() != ValKind::Const {
            return Ok(None);
        }
        if let Some(dec_id) = self.names.lookup_path(&[b"Decidable"]) {
            if let Some(dec_rec) = self.names.lookup_str(dec_id, b"rec") {
                if hr.a == dec_rec && self.app_nargs(w) == 5 {
                    let dec_raw = self.store.app_arg(w, 4);
                    let dec_arg = self.whnf(dec_raw)?;
                    let dh = self.rec(self.head_val(dec_arg));
                    if dh.kind() == ValKind::Const && self.app_nargs(dec_arg) == 2 {
                        let dec_c = self.mk_const(dh.a, 0);
                        let dec_yx = self.apply_slice(dec_c, &[y, x])?;
                        if self.def_eq(dec_arg, dec_yx)?
                            && self.verify_nat_dec_le(dh.a, nat, zero, succ)?
                        {
                            let f_fn = self.store.app_arg(w, 2);
                            let t_fn = self.store.app_arg(w, 3);
                            let t_ty = self.value_type(t_fn)?;
                            let t_pi = self.expect_pi(t_ty)?;
                            let hp = self.mk_var((1 << 29) + 25, self.rec(t_pi).b);
                            let then_v = self.apply1(t_fn, hp)?;
                            let f_ty = self.value_type(f_fn)?;
                            let f_pi = self.expect_pi(f_ty)?;
                            let hnp = self.mk_var((1 << 29) + 26, self.rec(f_pi).b);
                            let else_v = self.apply1(f_fn, hnp)?;
                            return Ok(Some((then_v, else_v)));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Helper: instantiate `go_id` at `(y, hy, fuel, x, hfuel)` by opening `go_id`'s 5-arg Pi type
    /// to get exact proof domains for `hy : 0 < y` and `hfuel : x < fuel`.
    fn mk_go_call(
        &mut self,
        go_id: u32,
        nat: ValId,
        y: ValId,
        fuel: ValId,
        x: ValId,
        var_base: u32,
    ) -> FResult<Option<ValId>> {
        let Some(&gd) = self.decls.get(go_id) else {
            return Ok(None);
        };
        if !self.levels.list_slice(gd.params_id).is_empty() || gd.body == 0 {
            return Ok(None);
        }
        let gty = self.eval(gd.ty, ENV_EMPTY, 0)?;
        let t1 = self.check_pi_dom_and_enter(gty, y, nat)?;
        let pi_hy = self.expect_pi(t1)?;
        let hy = self.mk_var(var_base, self.rec(pi_hy).b);
        let t2 = self.enter_binder(pi_hy, hy)?;
        let t3 = self.check_pi_dom_and_enter(t2, fuel, nat)?;
        let t4 = self.check_pi_dom_and_enter(t3, x, nat)?;
        let pi_hf = self.expect_pi(t4)?;
        let hfuel = self.mk_var(var_base + 1, self.rec(pi_hf).b);
        let go_c = self.mk_const(go_id, 0);
        let app = self.apply_slice(go_c, &[y, hy, fuel, x, hfuel])?;
        Ok(Some(app))
    }

    /// Symbolically verify `Nat.div.go` or `Nat.modCore.go` (course-of-values `Nat.brecOn` on `fuel`):
    /// `go y hy (succ fuel) x hfuel` must WHNF to a branch on `y <= x` (`Nat.ble y x` or `Nat.decLe y x`)
    /// where `then ≡ succ (go y hy fuel (x - y) _)` (div) or `go y hy fuel (x - y) _` (mod)
    /// and `else ≡ 0` (div) or `x` (mod) — checked purely via `self.def_eq` (works through `Nat.brecOn`!).
    fn verify_nat_div_or_mod_go(
        &mut self,
        go_id: u32,
        is_div: bool,
        nat: ValId,
        zero: ValId,
        succ: ValId,
    ) -> FResult<bool> {
        let Some(sub_id) = self.names.lookup_str(self.nat_ty, b"sub") else {
            return Ok(false);
        };
        if !self.native_nat_ops.contains(sub_id) {
            return Ok(false);
        }
        let y = self.mk_var((1 << 29) + 20, nat);
        let fuel = self.mk_var((1 << 29) + 22, nat);
        let sfuel = self.apply1(succ, fuel)?;
        let x = self.mk_var((1 << 29) + 23, nat);
        let Some(lhs_app) = self.mk_go_call(go_id, nat, y, sfuel, x, (1 << 29) + 21)? else {
            return Ok(false);
        };
        let sub_c = self.mk_const(sub_id, 0);
        let sub_xy = self.apply_slice(sub_c, &[x, y])?;
        let Some(rec_call) = self.mk_go_call(go_id, nat, y, fuel, sub_xy, (1 << 29) + 27)? else {
            return Ok(false);
        };
        let w = self.whnf(lhs_app)?;
        let Some((then_raw, else_v)) = self.extract_ble_branch(w, y, x, nat, zero, succ)? else {
            return Ok(false);
        };
        let expected_then = if is_div {
            self.apply1(succ, rec_call)?
        } else {
            rec_call
        };
        let expected_else = if is_div { zero } else { x };
        Ok(self.def_eq(then_raw, expected_then)? && self.def_eq(else_v, expected_else)?)
    }

    fn verify_nat_div(
        &mut self,
        f: ValId,
        nat: ValId,
        zero: ValId,
        succ: ValId,
        a: ValId,
        b: ValId,
    ) -> FResult<bool> {
        let Some(go_id) = self.names.lookup_path(&[b"Nat", b"div", b"go"]) else {
            return Ok(false);
        };
        let l0 = self.apply_slice(f, &[a, zero])?;
        if !self.def_eq(l0, zero)? {
            return Ok(false);
        }
        if !self.verify_nat_div_or_mod_go(go_id, true, nat, zero, succ)? {
            return Ok(false);
        }
        let sa = self.apply1(succ, a)?;
        let sb = self.apply1(succ, b)?;
        let Some(exp_go) = self.mk_go_call(go_id, nat, sb, sa, a, (1 << 29) + 29)? else {
            return Ok(false);
        };
        let lhs = self.apply_slice(f, &[a, sb])?;
        self.def_eq(lhs, exp_go)
    }

    fn verify_nat_mod(
        &mut self,
        f: ValId,
        nat: ValId,
        zero: ValId,
        succ: ValId,
        a: ValId,
        b: ValId,
    ) -> FResult<bool> {
        let Some(go_id) = self.names.lookup_path(&[b"Nat", b"modCore", b"go"]) else {
            return Ok(false);
        };
        let sa = self.apply1(succ, a)?;
        let sb = self.apply1(succ, b)?;
        let l0y = self.apply_slice(f, &[zero, b])?;
        let lx0 = self.apply_slice(f, &[sa, zero])?;
        if !self.def_eq(l0y, zero)? || !self.def_eq(lx0, sa)? {
            return Ok(false);
        }
        if !self.verify_nat_div_or_mod_go(go_id, false, nat, zero, succ)? {
            return Ok(false);
        }
        // Verify `Nat.modCore` (if present) equals `Nat.modCore.go (succ b) _ (succ a) a _`
        if let Some(mc_id) = self.names.lookup_str(self.nat_ty, b"modCore") {
            let mc_c = self.mk_const(mc_id, 0);
            let mc_a0 = self.apply_slice(mc_c, &[a, zero])?;
            let Some(exp_mc_go) = self.mk_go_call(go_id, nat, sb, sa, a, (1 << 29) + 29)? else {
                return Ok(false);
            };
            let mc_asb = self.apply_slice(mc_c, &[a, sb])?;
            if self.def_eq(mc_a0, a)? && self.def_eq(mc_asb, exp_mc_go)? {
                let app_ss = self.apply_slice(f, &[sa, sb])?;
                let mc_sasb = self.apply_slice(mc_c, &[sa, sb])?;
                if self.def_eq(app_ss, mc_sasb)? {
                    return Ok(true);
                }
                let w0 = self.whnf(app_ss)?;
                if let Some((then_raw, else_v)) =
                    self.extract_ble_branch(w0, sb, sa, nat, zero, succ)?
                {
                    if self.def_eq(else_v, sa)? && self.def_eq(then_raw, mc_sasb)? {
                        return Ok(true);
                    }
                }
            }
        }
        // Fallback: `f a (succ b) ≡ Nat.modCore.go (succ b) _ (succ a) a _` directly
        let Some(exp_go) = self.mk_go_call(go_id, nat, sb, sa, a, (1 << 29) + 29)? else {
            return Ok(false);
        };
        let lhs = self.apply_slice(f, &[a, sb])?;
        self.def_eq(lhs, exp_go)
    }

    /// Unfold `v` step-by-step via `whnf_core` + `unfold_step` until head is `Const(target)`,
    /// without unfolding past `target` (unlike full `whnf`).
    fn unfold_until_const(
        &mut self,
        mut v: ValId,
        target: u32,
        max_steps: usize,
    ) -> FResult<Option<ValId>> {
        for _ in 0..max_steps {
            v = self.whnf_core(v)?;
            let h = self.rec(self.head_val(v));
            if h.kind() == ValKind::Const && h.a == target {
                return Ok(Some(v));
            }
            let next = self.unfold_step(v)?;
            if next == 0 {
                return Ok(None);
            }
            v = next;
        }
        Ok(None)
    }

    /// Extract `(measure_fn, step_fn, arg)` from `WellFounded.Nat.fix α motive measure step_fn arg`,
    /// also checking that `WellFounded.Nat.fix` unfolds to `WellFounded.Nat.fix.go` (Lean 4.38) or
    /// `Acc.rec` applying `step_fn` (preventing forged `WellFounded.Nat.fix` from bypassing soundness).
    fn extract_wf_nat_fix(&mut self, v: ValId) -> FResult<Option<(ValId, ValId, ValId)>> {
        let Some(wf_nat_fix) = self.names.lookup_path(&[b"WellFounded", b"Nat", b"fix"]) else {
            return Ok(None);
        };
        let Some(w) = self.unfold_until_const(v, wf_nat_fix, 8)? else {
            return Ok(None);
        };
        if self.app_nargs(w) < 5 {
            return Ok(None);
        }
        let measure = self.store.app_arg(w, 2);
        let step_f = self.store.app_arg(w, 3);
        let arg = self.store.app_arg(w, 4);

        // Soundness guard 1 (Lean 4.38): `w` unfolds to `WellFounded.Nat.fix.go`
        if let Some(wf_go) = self
            .names
            .lookup_path(&[b"WellFounded", b"Nat", b"fix", b"go"])
        {
            if let Some(w_go) = self.unfold_until_const(w, wf_go, 6)? {
                if self.app_nargs(w_go) >= 7 {
                    let nat = self.mk_const(self.nat_ty, 0);
                    let succ = self.mk_const(self.nat_succ, 0);
                    let meas_arg = self.apply1(measure, arg)?;
                    let succ_meas = self.apply1(succ, meas_arg)?;
                    let fuel_arg = self.store.app_arg(w_go, 4);
                    let fuel_ok = if self.def_eq(fuel_arg, succ_meas)? {
                        true
                    } else {
                        let fw = self.whnf(fuel_arg)?;
                        if let Some((_, t_v, f_v)) = self.extract_bool_cond_raw(fw)? {
                            self.def_eq(t_v, succ_meas)? && self.def_eq(f_v, succ_meas)?
                        } else {
                            false
                        }
                    };
                    if fuel_ok {
                        let alpha = self.store.app_arg(w_go, 0);
                        let motive = self.store.app_arg(w_go, 1);
                        let h_meas = self.store.app_arg(w_go, 2);
                        let go_h = self.head_val(w_go);
                        let step_ty = self.value_type(step_f)?;
                        let f_var = self.mk_var((1 << 29) + 34, step_ty);
                        let fuel_var = self.mk_var((1 << 29) + 33, nat);
                        let sfuel = self.apply1(succ, fuel_var)?;
                        let go_pre = self.apply_slice(
                            go_h,
                            &[alpha, motive, h_meas, f_var, sfuel, arg],
                        )?;
                        let go_pre_ty = self.value_type(go_pre)?;
                        let pi_hf = self.expect_pi(go_pre_ty)?;
                        let hfuel = self.mk_var((1 << 29) + 35, self.rec(pi_hf).b);
                        let go_app = self.apply1(go_pre, hfuel)?;
                        let r = self.whnf(go_app)?;
                        if self.head_val(r) == f_var
                            && self.app_nargs(r) == 2
                            && self.def_eq(self.store.app_arg(r, 0), arg)?
                        {
                            let rec_fn = self.store.app_arg(r, 1);
                            let rf_ty = self.value_type(rec_fn)?;
                            let rf_pi1 = self.expect_pi(rf_ty)?;
                            let y_var = self.mk_var((1 << 29) + 36, self.rec(rf_pi1).b);
                            let rf_ty2 = self.enter_binder(rf_pi1, y_var)?;
                            let rf_pi2 = self.expect_pi(rf_ty2)?;
                            let hy_var = self.mk_var((1 << 29) + 37, self.rec(rf_pi2).b);
                            let rec_app = self.apply_slice(rec_fn, &[y_var, hy_var])?;
                            if let Some(rw) = self.unfold_until_const(rec_app, wf_go, 6)? {
                                if self.app_nargs(rw) >= 7
                                    && self.def_eq(self.store.app_arg(rw, 4), fuel_var)?
                                    && self.def_eq(self.store.app_arg(rw, 5), y_var)?
                                {
                                    return Ok(Some((measure, step_f, arg)));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Soundness guard 2 (fallback): `w` unfolds to `Acc.rec` whose minor premise applies `step_f`.
        let Some(acc_rec) = self.names.lookup_path(&[b"Acc", b"rec"]) else {
            return Ok(None);
        };
        let Some(w_acc) = self.unfold_until_const(w, acc_rec, 8)? else {
            return Ok(None);
        };
        if self.app_nargs(w_acc) < 5 {
            return Ok(None);
        }
        let minor = self.store.app_arg(w_acc, 3);
        let m_ty = self.value_type(minor)?;
        let m_pi1 = self.expect_pi(m_ty)?;
        let m_ty2 = self.enter_binder(m_pi1, arg)?;
        let m_pi2 = self.expect_pi(m_ty2)?;
        let h_acc = self.mk_var((1 << 29) + 35, self.rec(m_pi2).b);
        let m_ty3 = self.enter_binder(m_pi2, h_acc)?;
        let m_pi3 = self.expect_pi(m_ty3)?;
        let ih_var = self.mk_var((1 << 29) + 36, self.rec(m_pi3).b);
        let minor_body = self.apply_slice(minor, &[arg, h_acc, ih_var])?;
        let step_body = self.apply_slice(step_f, &[arg, ih_var])?;
        if !self.def_eq(minor_body, step_body)? {
            return Ok(None);
        }

        Ok(Some((measure, step_f, arg)))
    }

    fn verify_nat_gcd(
        &mut self,
        f: ValId,
        _nat: ValId,
        zero: ValId,
        succ: ValId,
        a: ValId,
        b: ValId,
    ) -> FResult<bool> {
        let Some(mod_id) = self.names.lookup_str(self.nat_ty, b"mod") else {
            return Ok(false);
        };
        if !self.native_nat_ops.contains(mod_id) {
            return Ok(false);
        }
        let Some(psigma_mk) = self.names.lookup_path(&[b"PSigma", b"mk"]) else {
            return Ok(false);
        };
        let app = self.apply_slice(f, &[a, b])?;
        let Some((measure, step_f, arg)) = self.extract_wf_nat_fix(app)? else {
            return Ok(false);
        };
        let aw = self.whnf(arg)?;
        let mk_h = self.head_val(aw);
        let ah = self.rec(mk_h);
        if ah.kind() != ValKind::Const || ah.a != psigma_mk || self.app_nargs(aw) != 4 {
            return Ok(false);
        }
        let pa0 = self.store.app_arg(aw, 0);
        let pa1 = self.store.app_arg(aw, 1);

        let pair_ab = self.apply_slice(mk_h, &[pa0, pa1, a, b])?;
        if !self.def_eq(arg, pair_ab)? {
            return Ok(false);
        }
        let meas_ab = self.apply1(measure, pair_ab)?;
        if !self.def_eq(meas_ab, a)? {
            return Ok(false);
        }
        let pair_0b = self.apply_slice(mk_h, &[pa0, pa1, zero, b])?;
        let sa = self.apply1(succ, a)?;
        let pair_sab = self.apply_slice(mk_h, &[pa0, pa1, sa, b])?;

        // Build fresh `rec` for `step_f pair_0b rec` and `step_f pair_sab rec`
        let st0_app = self.apply1(step_f, pair_0b)?;
        let step_ty0 = self.value_type(st0_app)?;
        let pi0 = self.expect_pi(step_ty0)?;
        let rec0 = self.mk_var((1 << 29) + 30, self.rec(pi0).b);
        let r0 = self.apply_slice(step_f, &[pair_0b, rec0])?;
        if !self.def_eq(r0, b)? {
            return Ok(false);
        }

        let st1_app = self.apply1(step_f, pair_sab)?;
        let step_ty1 = self.value_type(st1_app)?;
        let pi1 = self.expect_pi(step_ty1)?;
        let rec1 = self.mk_var((1 << 29) + 31, self.rec(pi1).b);
        let r1_app = self.apply_slice(step_f, &[pair_sab, rec1])?;
        let r1 = self.whnf(r1_app)?;
        if self.head_val(r1) != rec1 || self.app_nargs(r1) != 2 {
            return Ok(false);
        }
        let mod_c = self.mk_const(mod_id, 0);
        let mod_b_sa = self.apply_slice(mod_c, &[b, sa])?;
        let exp_pair = self.apply_slice(mk_h, &[pa0, pa1, mod_b_sa, sa])?;
        let r1_arg0 = self.store.app_arg(r1, 0);
        self.def_eq(r1_arg0, exp_pair)
    }

    /// Exhaustively verify a `Bool -> Bool -> Bool` truth table `[ff, ft, tf, tt]`,
    /// verify `f a b ≡ Nat.bitwise op_bool a b` symbolically, and certify `Nat.bitwise`.
    fn verify_nat_bitwise_op(
        &mut self,
        f: ValId,
        a: ValId,
        b: ValId,
        truth_table: [bool; 4],
    ) -> FResult<bool> {
        if self.bool_ty == 0 || self.bool_false == 0 || self.bool_true == 0 {
            return Ok(false);
        }
        let Some(bw_id) = self.names.lookup_str(self.nat_ty, b"bitwise") else {
            return Ok(false);
        };
        if !self.decls.contains(bw_id) {
            return Ok(false);
        }
        // Extract `op_bool` from `f`'s definition: `f` must unfold to `Nat.bitwise op_bool`
        let Some(f_unfolded) = self.unfold_until_const(f, bw_id, 6)? else {
            return Ok(false);
        };
        if self.app_nargs(f_unfolded) != 1 {
            return Ok(false);
        }
        let op_bool = self.store.app_arg(f_unfolded, 0);
        // Exhaustively check all 4 `(Bool, Bool)` inputs (finite domain -> 100% complete!)
        let bf = self.mk_const(self.bool_false, 0);
        let bt = self.mk_const(self.bool_true, 0);
        let pairs = [
            (bf, bf, truth_table[0]),
            (bf, bt, truth_table[1]),
            (bt, bf, truth_table[2]),
            (bt, bt, truth_table[3]),
        ];
        for (x, y, exp) in pairs {
            let got = self.apply_slice(op_bool, &[x, y])?;
            let want = if exp { bt } else { bf };
            if !self.def_eq(got, want)? {
                return Ok(false);
            }
        }
        // Verify `f a b ≡ Nat.bitwise op_bool a b` symbolically on fresh `a, b : Nat`
        let bw_c = self.mk_const(bw_id, 0);
        let lhs = self.apply_slice(f, &[a, b])?;
        let rhs = self.apply_slice(bw_c, &[op_bool, a, b])?;
        if !self.def_eq(lhs, rhs)? {
            return Ok(false);
        }
        self.verify_nat_bitwise_core(bw_id, a, b)
    }

    /// Recursively peel `Decidable.rec` / `Bool.rec` wrappers on a `Decidable` witness to extract
    /// the underlying `Bool` condition (handles Lean 4.34/4.36 nested `dite`/`Bool.decEq` and Lean 4.38).
    fn extract_decidable_bool_cond(&mut self, dec_raw: ValId, depth: u8) -> FResult<Option<ValId>> {
        if depth > 4 {
            return Ok(None);
        }
        let bool_rec = self.names.lookup_str(self.bool_ty, b"rec");
        let Some(dec_id) = self.names.lookup_path(&[b"Decidable"]) else {
            return Ok(None);
        };
        let (Some(dec_rec), Some(is_false), Some(is_true)) = (
            self.names.lookup_str(dec_id, b"rec"),
            self.names.lookup_str(dec_id, b"isFalse"),
            self.names.lookup_str(dec_id, b"isTrue"),
        ) else {
            return Ok(None);
        };
        let dec_arg = self.whnf(dec_raw)?;
        let dh = self.rec(self.head_val(dec_arg));
        if dh.kind() != ValKind::Const {
            return Ok(None);
        }
        // Case A: `Bool.rec motive (isFalse ...) (isTrue ...) cond`
        if Some(dh.a) == bool_rec && self.app_nargs(dec_arg) == 4 {
            let f_w = self.whnf(self.store.app_arg(dec_arg, 1))?;
            let t_w = self.whnf(self.store.app_arg(dec_arg, 2))?;
            let fh = self.rec(self.head_val(f_w));
            let th = self.rec(self.head_val(t_w));
            if fh.kind() == ValKind::Const
                && fh.a == is_false
                && th.kind() == ValKind::Const
                && th.a == is_true
            {
                return Ok(Some(self.store.app_arg(dec_arg, 3)));
            }
            return Ok(None);
        }
        // Case B: nested `Decidable.rec p motive (λ _ => isFalse _) (λ _ => isTrue _) inner_dec`
        if dh.a == dec_rec && self.app_nargs(dec_arg) == 5 {
            let f_fn = self.store.app_arg(dec_arg, 2);
            let t_fn = self.store.app_arg(dec_arg, 3);
            let f_ty = self.value_type(f_fn)?;
            let f_pi = self.expect_pi(f_ty)?;
            let hf = self.mk_var((1 << 29) + 50 + (depth as u32) * 2, self.rec(f_pi).b);
            let f_out = self.apply1(f_fn, hf)?;
            let f_w = self.whnf(f_out)?;
            let t_ty = self.value_type(t_fn)?;
            let t_pi = self.expect_pi(t_ty)?;
            let ht = self.mk_var((1 << 29) + 51 + (depth as u32) * 2, self.rec(t_pi).b);
            let t_out = self.apply1(t_fn, ht)?;
            let t_w = self.whnf(t_out)?;
            let fh = self.rec(self.head_val(f_w));
            let th = self.rec(self.head_val(t_w));
            if fh.kind() == ValKind::Const
                && fh.a == is_false
                && th.kind() == ValKind::Const
                && th.a == is_true
            {
                return self.extract_decidable_bool_cond(self.store.app_arg(dec_arg, 4), depth + 1);
            }
        }
        Ok(None)
    }

    /// Extract `(cond_raw, then_val, else_val)` from a WHNF branch (`Bool.rec` 4/5 args or
    /// `Decidable.rec` 5 args whose decidable witness peels to `Bool.rec _ (isFalse _) (isTrue _) cond`).
    fn extract_bool_cond_raw(&mut self, w: ValId) -> FResult<Option<(ValId, ValId, ValId)>> {
        let head = self.head_val(w);
        let hr = self.rec(head);
        if hr.kind() != ValKind::Const {
            return Ok(None);
        }
        let nargs = self.app_nargs(w);
        let bool_rec = self.names.lookup_str(self.bool_ty, b"rec");
        if Some(hr.a) == bool_rec && (nargs == 4 || nargs == 5) {
            let cond_raw = self.store.app_arg(w, 3);
            let else_raw = self.store.app_arg(w, 1);
            let then_raw = self.store.app_arg(w, 2);
            if nargs == 4 {
                return Ok(Some((cond_raw, then_raw, else_raw)));
            }
            let t_ty = self.value_type(then_raw)?;
            let t_pi = self.expect_pi(t_ty)?;
            let hp = self.mk_var((1 << 29) + 45, self.rec(t_pi).b);
            let then_v = self.apply1(then_raw, hp)?;
            let f_ty = self.value_type(else_raw)?;
            let f_pi = self.expect_pi(f_ty)?;
            let hnp = self.mk_var((1 << 29) + 46, self.rec(f_pi).b);
            let else_v = self.apply1(else_raw, hnp)?;
            return Ok(Some((cond_raw, then_v, else_v)));
        }
        if let Some(dec_id) = self.names.lookup_path(&[b"Decidable"]) {
            if let Some(dec_rec) = self.names.lookup_str(dec_id, b"rec") {
                if hr.a == dec_rec && nargs == 5 {
                    let dec_raw = self.store.app_arg(w, 4);
                    if let Some(cond_raw) = self.extract_decidable_bool_cond(dec_raw, 0)? {
                        let f_fn = self.store.app_arg(w, 2);
                        let t_fn = self.store.app_arg(w, 3);
                        let t_ty = self.value_type(t_fn)?;
                        let t_pi = self.expect_pi(t_ty)?;
                        let hp = self.mk_var((1 << 29) + 45, self.rec(t_pi).b);
                        let then_v = self.apply1(t_fn, hp)?;
                        let f_ty = self.value_type(f_fn)?;
                        let f_pi = self.expect_pi(f_ty)?;
                        let hnp = self.mk_var((1 << 29) + 46, self.rec(f_pi).b);
                        let else_v = self.apply1(f_fn, hnp)?;
                        return Ok(Some((cond_raw, then_v, else_v)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Extract `(then_val, else_val)` from a WHNF branch on boolean condition `expected_cond`.
    fn extract_bool_cond_branch(
        &mut self,
        w: ValId,
        expected_cond: ValId,
    ) -> FResult<Option<(ValId, ValId)>> {
        let Some((cond_raw, then_v, else_v)) = self.extract_bool_cond_raw(w)? else {
            return Ok(None);
        };
        if self.def_eq(cond_raw, expected_cond)? {
            Ok(Some((then_v, else_v)))
        } else {
            Ok(None)
        }
    }

    /// Check whether boolean expression `v` equals `expected_beq` either directly or via
    /// `Decidable.decide _ (instDecidableEqNat ...)` -> `Bool.rec _ false true expected_beq`.
    fn is_bool_eq_of(
        &mut self,
        v: ValId,
        expected_beq: ValId,
        bf: ValId,
        bt: ValId,
    ) -> FResult<bool> {
        if self.def_eq(v, expected_beq)? {
            return Ok(true);
        }
        let w = self.whnf(v)?;
        if let Some((c, t_v, f_v)) = self.extract_bool_cond_raw(w)? {
            if self.def_eq(c, expected_beq)? && self.def_eq(t_v, bt)? && self.def_eq(f_v, bf)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Symbolically verify `Nat.bitwise`: checks `WellFounded.Nat.fix` measure `n`, base cases
    /// `n = 0` and `m = 0`, and recursive step `n = succ a, m = succ b` using certified
    /// `Nat.div`, `Nat.mod`, `Nat.add`, `Nat.beq`, verifying every branch condition.
    fn verify_nat_bitwise_core(&mut self, bw_id: u32, a: ValId, b: ValId) -> FResult<bool> {
        let Some(div_id) = self.names.lookup_str(self.nat_ty, b"div") else {
            return Ok(false);
        };
        let Some(mod_id) = self.names.lookup_str(self.nat_ty, b"mod") else {
            return Ok(false);
        };
        let Some(add_id) = self.names.lookup_str(self.nat_ty, b"add") else {
            return Ok(false);
        };
        let Some(beq_id) = self.names.lookup_str(self.nat_ty, b"beq") else {
            return Ok(false);
        };
        if !self.native_nat_ops.contains(div_id)
            || !self.native_nat_ops.contains(mod_id)
            || !self.native_nat_ops.contains(add_id)
            || !self.native_nat_ops.contains(beq_id)
        {
            return Ok(false);
        }
        let Some(psigma_mk) = self.names.lookup_path(&[b"PSigma", b"mk"]) else {
            return Ok(false);
        };
        let zero = self.mk_const(self.nat_zero, 0);
        let succ = self.mk_const(self.nat_succ, 0);
        let one = self.apply1(succ, zero)?;
        let two = self.apply1(succ, one)?;
        let sa = self.apply1(succ, a)?;
        let sb = self.apply1(succ, b)?;
        let bf = self.mk_const(self.bool_false, 0);
        let bt = self.mk_const(self.bool_true, 0);

        // Fresh symbolic `bf_var : Bool -> Bool -> Bool`
        let bw_decl = *self.decls.get(bw_id).unwrap();
        let bw_ty = self.eval(bw_decl.ty, ENV_EMPTY, 0)?;
        let pi_bf = self.expect_pi(bw_ty)?;
        let bf_var = self.mk_var((1 << 29) + 40, self.rec(pi_bf).b);
        let bw_c = self.mk_const(bw_id, 0);

        let app = self.apply_slice(bw_c, &[bf_var, a, b])?;
        let Some((measure, step_f, arg)) = self.extract_wf_nat_fix(app)? else {
            return Ok(false);
        };
        let aw = self.whnf(arg)?;
        let mk_h = self.head_val(aw);
        let ah = self.rec(mk_h);
        if ah.kind() != ValKind::Const || ah.a != psigma_mk || self.app_nargs(aw) != 4 {
            return Ok(false);
        }
        let pa0 = self.store.app_arg(aw, 0);
        let pa1 = self.store.app_arg(aw, 1);
        let pair_ab = self.apply_slice(mk_h, &[pa0, pa1, a, b])?;
        let meas_ab = self.apply1(measure, pair_ab)?;
        if !self.def_eq(arg, pair_ab)? || !self.def_eq(meas_ab, a)? {
            return Ok(false);
        }

        // Check `step_f` on `n = 0`: `ite (bf_var false true = true) m 0`
        let pair_0b = self.apply_slice(mk_h, &[pa0, pa1, zero, b])?;
        let st0_app = self.apply1(step_f, pair_0b)?;
        let st0_ty = self.value_type(st0_app)?;
        let pi0 = self.expect_pi(st0_ty)?;
        let rec0 = self.mk_var((1 << 29) + 41, self.rec(pi0).b);
        let w0_app = self.apply_slice(step_f, &[pair_0b, rec0])?;
        let w0 = self.whnf(w0_app)?;
        let cond0 = self.apply_slice(bf_var, &[bf, bt])?;
        let Some((w0_t, w0_e)) = self.extract_bool_cond_branch(w0, cond0)? else {
            return Ok(false);
        };
        if !self.def_eq(w0_t, b)? || !self.def_eq(w0_e, zero)? {
            return Ok(false);
        }

        // Check `step_f` on `n = succ a, m = 0`: `ite (bf_var true false = true) (succ a) 0`
        let pair_sa0 = self.apply_slice(mk_h, &[pa0, pa1, sa, zero])?;
        let st1_app = self.apply1(step_f, pair_sa0)?;
        let st1_ty = self.value_type(st1_app)?;
        let pi1 = self.expect_pi(st1_ty)?;
        let rec1 = self.mk_var((1 << 29) + 42, self.rec(pi1).b);
        let w1_app = self.apply_slice(step_f, &[pair_sa0, rec1])?;
        let w1 = self.whnf(w1_app)?;
        let cond1 = self.apply_slice(bf_var, &[bt, bf])?;
        let Some((w1_t, w1_e)) = self.extract_bool_cond_branch(w1, cond1)? else {
            return Ok(false);
        };
        if !self.def_eq(w1_t, sa)? || !self.def_eq(w1_e, zero)? {
            return Ok(false);
        }

        // Check `step_f` on `n = succ a, m = succ b`:
        // `ite (bf_var (sa % 2 == 1) (sb % 2 == 1) = true) (r + r + 1) (r + r)` where `r = rec ⟨sa / 2, sb / 2⟩ _`
        let pair_sasb = self.apply_slice(mk_h, &[pa0, pa1, sa, sb])?;
        let st2_app = self.apply1(step_f, pair_sasb)?;
        let st2_ty = self.value_type(st2_app)?;
        let pi2 = self.expect_pi(st2_ty)?;
        let rec2 = self.mk_var((1 << 29) + 43, self.rec(pi2).b);
        let w2_app = self.apply_slice(step_f, &[pair_sasb, rec2])?;
        let w2 = self.whnf(w2_app)?;
        let mod_f = self.mk_const(mod_id, 0);
        let beq_f = self.mk_const(beq_id, 0);
        let sa_mod2 = self.apply_slice(mod_f, &[sa, two])?;
        let sb_mod2 = self.apply_slice(mod_f, &[sb, two])?;
        let b1 = self.apply_slice(beq_f, &[sa_mod2, one])?;
        let b2 = self.apply_slice(beq_f, &[sb_mod2, one])?;
        let Some((cond2_raw, then2_raw, else2_raw)) = self.extract_bool_cond_raw(w2)? else {
            return Ok(false);
        };
        let c2w = self.whnf(cond2_raw)?;
        if self.head_val(c2w) != bf_var || self.app_nargs(c2w) != 2 {
            return Ok(false);
        }
        let c2_arg0 = self.store.app_arg(c2w, 0);
        let c2_arg1 = self.store.app_arg(c2w, 1);
        if !self.is_bool_eq_of(c2_arg0, b1, bf, bt)? || !self.is_bool_eq_of(c2_arg1, b2, bf, bt)? {
            return Ok(false);
        }
        let add_f = self.mk_const(add_id, 0);
        let div_f = self.mk_const(div_id, 0);
        let sa_div2 = self.apply_slice(div_f, &[sa, two])?;
        let sb_div2 = self.apply_slice(div_f, &[sb, two])?;
        let exp_rec_pair = self.apply_slice(mk_h, &[pa0, pa1, sa_div2, sb_div2])?;
        // Build `r_call = rec2 ⟨sa / 2, sb / 2⟩ h_lt` with a fresh proof var `h_lt` (proof-irrel).
        let rec2_ty = self.value_type(rec2)?;
        let rec2_pi1 = self.expect_pi(rec2_ty)?;
        let rec2_ty2 = self.enter_binder(rec2_pi1, exp_rec_pair)?;
        let rec2_pi2 = self.expect_pi(rec2_ty2)?;
        let h_lt = self.mk_var((1 << 29) + 44, self.rec(rec2_pi2).b);
        let r_call = self.apply_slice(rec2, &[exp_rec_pair, h_lt])?;
        let exp_else2 = self.apply_slice(add_f, &[r_call, r_call])?;
        if !self.def_eq(else2_raw, exp_else2)? {
            return Ok(false);
        }
        let exp_then2 = self.apply_slice(add_f, &[exp_else2, one])?;
        let exp_then2_s = self.apply1(succ, exp_else2)?;
        if !self.def_eq(then2_raw, exp_then2)? && !self.def_eq(then2_raw, exp_then2_s)? {
            return Ok(false);
        }
        Ok(true)
    }

    fn try_certify_ite(&mut self, ite_id: u32, seq: u32) {
        let Some(dec_id) = self.names.lookup_path(&[b"Decidable"]) else {
            return;
        };
        let Some(is_true) = self.names.lookup_str(dec_id, b"isTrue") else {
            return;
        };
        let Some(is_false) = self.names.lookup_str(dec_id, b"isFalse") else {
            return;
        };
        if !self.constructors.contains(is_true) || !self.constructors.contains(is_false) {
            return;
        }
        // Verify ite α c (Decidable.isTrue h) t f == t AND ite α c (Decidable.isFalse h) t f == f
        let saved_nomemo = self.nomemo;
        let saved_fuel = self.fuel;
        let saved_probe = self.probe_fuel;
        let saved_exh = self.probe_exhausted;
        self.nomemo = true;
        self.fuel = 50_000;
        self.probe_fuel = 50_000;
        self.probe_exhausted = false;
        let r = self.verify_ite_inner(ite_id, is_true, is_false);
        let ok = self.finish_fast(r).unwrap_or(false);
        self.nomemo = saved_nomemo;
        self.fuel = saved_fuel;
        self.probe_fuel = saved_probe;
        self.probe_exhausted = saved_exh;
        if ok {
            let sh = self.shared_mut();
            sh.ite_const = ite_id;
            sh.ite_seq = seq;
            sh.dec_is_true = is_true;
            sh.dec_is_false = is_false;
        }
    }

    fn verify_ite_inner(&mut self, ite_id: u32, is_true: u32, is_false: u32) -> FResult<bool> {
        let d = *self.decls.get(ite_id).unwrap();
        let ps = self.levels.list_slice(d.params_id);
        if ps.len() != 1 {
            return Ok(false);
        }
        let u = self.levels.mk_param(ps[0]);
        let us = self.levels.intern_list(&[u]);
        let f = self.mk_const(ite_id, us);
        let sort_u = self.mk_sort(u);
        let prop = self.mk_sort(LEVEL_ZERO);
        let alpha = self.mk_var(1 << 29, sort_u);
        let cond = self.mk_var((1 << 29) + 1, prop);
        let proof = self.mk_var((1 << 29) + 2, cond);
        let t_v = self.mk_var((1 << 29) + 3, alpha);
        let e_v = self.mk_var((1 << 29) + 4, alpha);
        let it_c = self.mk_const(is_true, 0);
        let if_c = self.mk_const(is_false, 0);
        let inst_t = self.apply_slice(it_c, &[cond, proof])?;
        let inst_f = self.apply_slice(if_c, &[cond, proof])?;
        let app_t = self.apply_slice(f, &[alpha, cond, inst_t, t_v, e_v])?;
        let app_f = self.apply_slice(f, &[alpha, cond, inst_f, t_v, e_v])?;
        Ok(self.def_eq(app_t, t_v)? && self.def_eq(app_f, e_v)?)
    }
}
