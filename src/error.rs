use std::fmt;

#[derive(Debug, Clone)]
pub enum VerdictKind {
    Reject(String),
    Decline(String),
}

/// Compact 8-byte error handle (`sizeof(KResult<()>) == 8`, `sizeof(KResult<ValId>) == 16`),
/// eliminating x86-64 `sret` hidden pointers across all hot kernel functions.
#[derive(Debug, Clone)]
pub struct Verdict(Box<VerdictKind>);

const _: () = assert!(std::mem::size_of::<Verdict>() == 8);
const _: () = assert!(std::mem::size_of::<KResult<()>>() == 8);
const _: () = assert!(std::mem::size_of::<KResult<u32>>() <= 16);

impl Verdict {
    #[inline]
    pub fn kind(&self) -> &VerdictKind {
        &self.0
    }

    #[inline]
    pub fn into_kind(self) -> VerdictKind {
        *self.0
    }

    #[inline]
    pub fn is_reject(&self) -> bool {
        matches!(*self.0, VerdictKind::Reject(_))
    }

    #[inline]
    pub fn is_decline(&self) -> bool {
        matches!(*self.0, VerdictKind::Decline(_))
    }

    #[inline]
    pub fn code(&self) -> i32 {
        match *self.0 {
            VerdictKind::Reject(_) => 1,
            VerdictKind::Decline(_) => 2,
        }
    }

    #[inline]
    pub fn message(&self) -> &str {
        match &*self.0 {
            VerdictKind::Reject(s) | VerdictKind::Decline(s) => s.as_str(),
        }
    }

    #[cold]
    #[inline(never)]
    pub fn reject(msg: impl Into<String>) -> Self {
        Verdict(Box::new(VerdictKind::Reject(msg.into())))
    }

    #[cold]
    #[inline(never)]
    pub fn decline(msg: impl Into<String>) -> Self {
        Verdict(Box::new(VerdictKind::Decline(msg.into())))
    }

    #[cold]
    #[inline(never)]
    pub fn with_prefix(mut self, prefix: &str) -> Self {
        match &mut *self.0 {
            VerdictKind::Reject(s) | VerdictKind::Decline(s) => {
                let mut out = String::with_capacity(prefix.len() + 2 + s.len());
                out.push_str(prefix);
                out.push_str(": ");
                out.push_str(s);
                *s = out;
            }
        }
        self
    }

    #[cold]
    #[inline(never)]
    pub fn with_line(mut self, line: usize) -> Self {
        match &mut *self.0 {
            VerdictKind::Reject(s) | VerdictKind::Decline(s) => {
                let mut out = format!("line {line}: ");
                out.push_str(s);
                *s = out;
            }
        }
        self
    }
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message())
    }
}

pub type KResult<T> = Result<T, Verdict>;

/// Zero-sized error sentinel for the internal hot kernel engine (`eval`, `infer`, `conv`, `reduce`, `derive`).
/// Error payloads are stored cold in `Kernel::last_err` so hot kernel calls return strictly in registers
/// (`FResult<()>` = 1B `al`, `FResult<bool>` = 1B `al`, `FResult<ValId>` = 8B `eax:edx`) with zero x86-64 `sret`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErrToken;

pub type FResult<T> = Result<T, ErrToken>;

const _: () = assert!(std::mem::size_of::<ErrToken>() == 0);
const _: () = assert!(std::mem::size_of::<FResult<()>>() == 1);
const _: () = assert!(std::mem::size_of::<FResult<bool>>() == 1);
const _: () = assert!(std::mem::size_of::<FResult<u32>>() == 8);

#[cold]
#[inline(never)]
fn cold_branch_hint() {}

/// Branch-prediction hint steering cold error/fallback blocks out of hot L1i instruction paths.
#[inline(always)]
pub fn unlikely(b: bool) -> bool {
    if b {
        cold_branch_hint();
    }
    b
}

#[macro_export]
macro_rules! kfast {
    ($k:expr, $e:expr) => {
        match $e {
            Ok(v) => v,
            Err($crate::error::ErrToken) => return Err($k.take_err()),
        }
    };
}

#[macro_export]
macro_rules! reject {
    ($($arg:tt)*) => {
        return Err($crate::error::Verdict::reject(format!($($arg)*)))
    };
}

#[macro_export]
macro_rules! decline {
    ($($arg:tt)*) => {
        return Err($crate::error::Verdict::decline(format!($($arg)*)))
    };
}
