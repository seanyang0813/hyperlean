//! `hyperlean`: a two-layer, zero-dependency Lean 4 external kernel checker in Rust.
//!
//! - **Layer 1 — Cold Batch Core ([`core`], inside TCB):** Zero-overhead batch checker for the
//!   Lean Kernel Arena (`0` accept, `1` reject, `2` decline), enforcing linear backward-only ref
//!   order, kernel-derived inductive recursors/iota rules, and `Init.Prelude` structural checks
//!   before enabling `Nat`/`String` literal shortcuts.
//! - **Layer 2 — Persistent Incremental Layer (`inc`, outside TCB):** Content-addressed interning,
//!   cryptographic early-cutoff hashing (`sig_hash`/`body_hash`), `CheckAppend`/`ReloadDiff`/
//!   `ForkSnapshot`/`DropSnapshot` orchestration.

pub(crate) mod alpha;
pub(crate) mod ast;
pub(crate) mod bignat;
pub(crate) mod conv;
pub(crate) mod decl;
pub(crate) mod derive;
pub(crate) mod env;
pub(crate) mod error;
pub(crate) mod eval;
pub mod inc;
pub(crate) mod inductive;
pub(crate) mod infer;
pub(crate) mod json;
pub(crate) mod level;
pub(crate) mod name;
pub(crate) mod primitives;
pub(crate) mod quotient;
pub(crate) mod reader;
pub(crate) mod reduce;
pub mod sys;
pub(crate) mod tables;
pub(crate) mod value;

/// Cold Batch Core (inside the Trusted Computing Base).
pub mod core {
    pub use crate::ast::{Declaration, ExprId, LevelId, LitId, NameId, Node, TermTag};
    pub use crate::decl::DeclKind;
    pub use crate::env::{Kernel, SharedEnv};
    pub use crate::error::{KResult, Verdict, VerdictKind};
    pub use crate::sys::MmapGuard;
}
