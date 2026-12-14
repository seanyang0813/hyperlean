use crate::ast::{Declaration, TermTag, HINT_ABBREV, HINT_OPAQUE};
use crate::env::{Kernel, ALPHA_ADAPTIVE_STEPS, HC_DEF, VALUE_RETENTION};
use crate::error::{KResult, Verdict};
use crate::json::JsonVal;
use crate::level::LEVEL_ZERO;
use crate::value::ENV_EMPTY;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Def,
    Thm,
    Axiom,
    Opaque,
}

impl Kernel {
    #[inline]
    pub fn enter_params(&mut self, params: &[u32]) {
        self.cur_params.clear();
        self.cur_params.extend_from_slice(params);
        self.cur_params_id = self.levels.intern_list(params);
    }

    pub fn start_declaration(&mut self) {
        let count = self.tables.retained();
        if count > VALUE_RETENTION {
            self.reset_durable_values();
        } else if !self.widened && count > 131_072 {
            self.tables.widen_windows();
            self.widened = true;
        }
        self.fuel = ALPHA_ADAPTIVE_STEPS;
        self.alpha_on = false;
        self.ite_active = 0;
        self.probe_fuel = -1;
        self.probe_exhausted = false;
        self.projection_retry = false;
        self.depth = 0;
        self.val_stack.clear();
        self.expr_stack.clear();
        self.succ_stack.clear();
    }

    /// Fast path for compact safe `def`/`thm`/`axiom`/`opaque` records parsed by SWAR reader!
    pub fn check_constant_fast(
        &mut self,
        kind: DeclKind,
        raw_name: u32,
        raw_type: u32,
        raw_value: Option<u32>,
        hint: u32,
    ) -> KResult<()> {
        self.start_declaration();
        let name_id = self.lookup_exp_name(raw_name)?;
        if name_id == 0 || self.is_taken(name_id) {
            return Err(Verdict::reject("duplicate or anonymous declaration"));
        }
        // `self.param_buf` holds raw export name IDs; resolve and validate uniqueness
        let nparams = self.param_buf.len();
        let mut resolved = [0u32; 16];
        let mut resolved_vec: Vec<u32>;
        let ps: &[u32] = if nparams <= 16 {
            for i in 0..nparams {
                let p = self.lookup_exp_name(self.param_buf[i])?;
                if p == 0 {
                    return Err(Verdict::reject("anonymous universe parameter"));
                }
                for j in 0..i {
                    if resolved[j] == p {
                        return Err(Verdict::reject("duplicate universe parameter"));
                    }
                }
                resolved[i] = p;
            }
            &resolved[..nparams]
        } else {
            resolved_vec = Vec::with_capacity(nparams);
            for i in 0..nparams {
                let p = self.lookup_exp_name(self.param_buf[i])?;
                if p == 0 || resolved_vec.contains(&p) {
                    return Err(Verdict::reject("invalid universe parameters"));
                }
                resolved_vec.push(p);
            }
            &resolved_vec
        };
        self.enter_params(ps);

        let ty = self.lookup_exp_term(raw_type)?;
        let lev = self.sort_of(ty, ENV_EMPTY, 0, true).map_err(|e| match e {
            Verdict::Reject(s) => Verdict::Reject(format!("{}: {s}", self.names.format_name(name_id))),
            Verdict::Decline(s) => Verdict::Decline(format!("{}: {s}", self.names.format_name(name_id))),
        })?;
        if kind == DeclKind::Thm && !self.levels.ueq(lev, LEVEL_ZERO) {
            return Err(Verdict::reject("theorem type is not a proposition"));
        }
        let body = match raw_value {
            Some(rv) => {
                let b = self.lookup_exp_term(rv)?;
                self.check_value_against_type(b, ty).map_err(|e| match e {
                    Verdict::Reject(s) => Verdict::Reject(format!("{}: {s}", self.names.format_name(name_id))),
                    Verdict::Decline(s) => Verdict::Decline(format!("{}: {s}", self.names.format_name(name_id))),
                })?;
                b
            }
            None => 0,
        };
        let decl = Declaration {
            params_id: self.cur_params_id,
            ty,
            body: if kind == DeclKind::Def { body } else { 0 },
            height: if kind == DeclKind::Def { hint } else { HINT_OPAQUE },
        };
        self.decls.insert(name_id, decl);
        if kind == DeclKind::Def {
            self.set_head_class(name_id, HC_DEF);
            self.try_certify_def(name_id)?;
        }
        self.decl_count += 1;
        Ok(())
    }

    /// Check `body` against already-verified `ty`.
    /// When leading lambdas of `body` have the exact same domain AST node ID as leading Pis of `ty`,
    /// skip re-checking the domain (already verified when `ty` was checked!) and bind the canonical local!
    pub fn check_value_against_type(&mut self, mut body: u32, mut ty: u32) -> KResult<()> {
        let saved_depth = self.depth;
        let mut env = ENV_EMPTY;
        loop {
            let b = self.node(body);
            let t = self.node(ty);
            if b.tag != TermTag::Lam || t.tag != TermTag::Pi || b.a != t.a {
                break;
            }
            self.tick()?;
            let b_reads = self.node(b.b).reads_zero();
            let t_reads = self.node(t.b).reads_zero();
            let x = if b_reads || t_reads {
                let dom = self.eval(b.a, env, 0)?;
                self.binder_local(dom)
            } else {
                crate::value::VAL_UNUSED
            };
            self.depth += 1;
            env = self.push_env(env, x);
            body = b.b;
            ty = t.b;
        }
        let ok = if self.node(body).tag == TermTag::Lam {
            self.eval(ty, env, 0)
                .and_then(|expected| self.check_lambda(body, env, 0, expected))
        } else {
            self.infer(body, env, 0, true).and_then(|actual| {
                let expected = self.eval(ty, env, 0)?;
                self.def_eq(actual, expected)
            })
        };
        self.depth = saved_depth;
        if !ok? {
            return Err(Verdict::reject("declaration value type mismatch"));
        }
        Ok(())
    }

    /// General JSON declaration dispatcher (handles `inductive`, `quot`, unsafe/partial, and fallback constants).
    pub fn check_json_decl(&mut self, kind_str: &str, data: &JsonVal) -> KResult<()> {
        match kind_str {
            "inductive" => {
                self.start_declaration();
                self.with_scratch(|k| k.check_inductive(data))?;
                self.decl_count += 1;
                Ok(())
            }
            "quot" => {
                self.start_declaration();
                self.with_scratch(|k| k.check_quotient(data))?;
                self.decl_count += 1;
                Ok(())
            }
            "def" | "thm" | "axiom" | "opaque" => {
                let is_unsafe = data
                    .get("isUnsafe")
                    .and_then(|v| v.as_bool().ok())
                    .unwrap_or(false)
                    || data
                        .get("safety")
                        .and_then(|v| v.as_str().ok())
                        .map(|s| s != "safe")
                        .unwrap_or(false);
                if is_unsafe {
                    let name_id = self.lookup_exp_name(data.req("name")?.as_u32()?)?;
                    if name_id == 0 || self.is_taken(name_id) {
                        return Err(Verdict::reject("duplicate or anonymous unsafe declaration"));
                    }
                    self.unsafe_names.insert(name_id);
                    if self.deferred_decline.is_none() {
                        self.deferred_decline = Some("unsafe or partial declaration".to_string());
                    }
                    return Ok(());
                }
                let kind = match kind_str {
                    "def" => DeclKind::Def,
                    "thm" => DeclKind::Thm,
                    "axiom" => DeclKind::Axiom,
                    "opaque" => DeclKind::Opaque,
                    _ => unreachable!(),
                };
                let raw_name = data.req("name")?.as_u32()?;
                let raw_type = data.req("type")?.as_u32()?;
                let raw_value = if kind == DeclKind::Axiom {
                    None
                } else {
                    Some(data.req("value")?.as_u32()?)
                };
                let lp_arr = data.req("levelParams")?.as_arr()?;
                self.param_buf.clear();
                for x in lp_arr {
                    self.param_buf.push(x.as_u32()?);
                }
                let hint = if kind == DeclKind::Def {
                    parse_hint(data.get("hints"))?
                } else {
                    HINT_OPAQUE
                };
                self.check_constant_fast(kind, raw_name, raw_type, raw_value, hint)
            }
            _ => Err(Verdict::decline(format!(
                "unsupported declaration kind '{kind_str}'"
            ))),
        }
    }
}

fn parse_hint(val: Option<&JsonVal>) -> KResult<u32> {
    let Some(v) = val else {
        return Ok(HINT_OPAQUE);
    };
    match v {
        JsonVal::Str(s) => match s.as_str() {
            "opaque" => Ok(HINT_OPAQUE),
            "abbrev" => Ok(HINT_ABBREV),
            _ => Err(Verdict::reject("unknown hint string")),
        },
        JsonVal::Obj(_) => {
            let reg = v.req("regular")?.as_u32()?;
            Ok(reg.saturating_add(1).min(HINT_ABBREV - 1))
        }
        _ => Err(Verdict::reject("invalid hints field")),
    }
}
