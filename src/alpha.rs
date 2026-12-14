use crate::ast::TermTag;
use crate::env::{AlphaShape, Kernel};
use crate::error::KResult;
use crate::value::{EnvId, ValId, VAL_NONE};

const ALPHA_WALK_LIMIT: i32 = 20_000;
const ALPHA_CELL_LIMIT: i32 = 120_000;
const ALPHA_NODE_LIMIT: usize = 500_000;
const ALPHA_RESULT_LIMIT: usize = 500_000;

pub const ALPHA_EVAL: u32 = 1;
pub const ALPHA_INFER: u32 = 2;
pub const ALPHA_CHECK: u32 = 3;

impl Kernel {
    fn alpha_build(&mut self, root: u32) -> Option<u32> {
        if let Some(s) = self.alpha.nodes.get(&root) {
            return Some(s.shape);
        }
        let mut walk = ALPHA_WALK_LIMIT;
        let mut cells = ALPHA_CELL_LIMIT;
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((id, ready)) = stack.pop() {
            walk -= 1;
            if walk < 0 {
                return None;
            }
            if self.alpha.nodes.contains_key(&id) {
                continue;
            }
            let n = self.node(id);
            let mut children: [(u32, bool); 3] = [(0, false); 3];
            let nch = match n.tag {
                TermTag::App => {
                    children[0] = (n.a, false);
                    children[1] = (n.b, false);
                    2
                }
                TermTag::Lam | TermTag::Pi => {
                    children[0] = (n.a, false);
                    children[1] = (n.b, true);
                    2
                }
                TermTag::Let => {
                    children[0] = (n.a, false);
                    children[1] = (n.b, false);
                    children[2] = (n.c, true);
                    3
                }
                TermTag::Proj => {
                    children[0] = (n.c, false);
                    1
                }
                TermTag::Annot => {
                    children[0] = (n.a, false);
                    1
                }
                _ => 0,
            };
            if !ready && nch > 0 {
                stack.push((id, true));
                for &(cid, _) in &children[..nch] {
                    if !self.alpha.nodes.contains_key(&cid) {
                        stack.push((cid, false));
                    }
                }
                continue;
            }
            if self.alpha.nodes.len() >= ALPHA_NODE_LIMIT {
                return None;
            }
            let mut slots: Vec<u32> = Vec::new();
            let mut key: Vec<u32> = vec![n.tag as u32];
            if n.tag == TermTag::Bound {
                slots.push(n.a);
            } else if nch == 0 {
                key.push(n.a);
                key.push(n.b);
                key.push(n.c);
            } else {
                if n.tag == TermTag::Proj {
                    key.push(n.a);
                    key.push(n.b);
                }
                for &(cid, is_binder) in &children[..nch] {
                    let cshape = self.alpha.nodes.get(&cid)?;
                    key.push(cshape.shape);
                    key.push(cshape.slots.len() as u32);
                    for &idx in &cshape.slots {
                        cells -= (slots.len() as i32) + 1;
                        if cells < 0 {
                            return None;
                        }
                        if is_binder && idx == 0 {
                            key.push(0);
                        } else {
                            let outer = idx - (is_binder as u32);
                            let pos = if let Some(p) = slots.iter().position(|&x| x == outer) {
                                p + 1
                            } else {
                                slots.push(outer);
                                slots.len()
                            };
                            key.push(pos as u32);
                        }
                    }
                }
            }
            let shape_id = if let Some(&sid) = self.alpha.shapes.get(&key) {
                sid
            } else {
                let sid = self.alpha.next_shape;
                self.alpha.next_shape += 1;
                self.alpha.shapes.insert(key, sid);
                sid
            };
            self.alpha.nodes.insert(
                id,
                AlphaShape {
                    shape: shape_id,
                    slots,
                },
            );
        }
        self.alpha.nodes.get(&root).map(|s| s.shape)
    }

    pub fn alpha_lookup(
        &mut self,
        id: u32,
        env: EnvId,
        sub: u32,
        mode: u32,
    ) -> KResult<Option<(Vec<u32>, ValId)>> {
        if self.alpha.results.len() >= ALPHA_RESULT_LIMIT {
            return Ok(None);
        }
        let Some(shape) = self.alpha_build(id) else {
            return Ok(None);
        };
        let slots = self.alpha.nodes[&id].slots.clone();
        let mut key = Vec::with_capacity(slots.len() + 3);
        key.push(mode);
        key.push(shape);
        key.push(sub);
        for s in slots {
            key.push(self.env_get(env, s)?);
        }
        let known = self.alpha.results.get(&key).copied().unwrap_or(VAL_NONE);
        Ok(Some((key, known)))
    }

    #[inline(never)]
    pub fn eval_open_alpha(&mut self, id: u32, env: EnvId, sub: u32) -> KResult<Option<ValId>> {
        let Some((key, known)) = self.alpha_lookup(id, env, sub, ALPHA_EVAL)? else {
            return Ok(None);
        };
        if known != VAL_NONE {
            return Ok(Some(known));
        }
        self.tick()?;
        let v = self.eval_spine(id, env, sub)?;
        self.alpha.results.insert(key, v);
        Ok(Some(v))
    }

    #[inline(never)]
    pub fn eval_lambda_alpha(
        &mut self,
        id: u32,
        n: crate::ast::Node,
        env: EnvId,
        sub: u32,
        _k0: u64,
        _h: u64,
    ) -> KResult<Option<ValId>> {
        let Some((key, known)) = self.alpha_lookup(id, env, sub, ALPHA_EVAL)? else {
            return Ok(None);
        };
        if known != VAL_NONE {
            return Ok(Some(known));
        }
        let inner = self.trim_env(env, id)?;
        self.tick()?;
        let dom = self.mk_delayed(n.a, inner, sub)?;
        let v = self.mk_binder(false, false, n.b, dom, inner, sub)?;
        self.alpha.results.insert(key, v);
        Ok(Some(v))
    }
}
