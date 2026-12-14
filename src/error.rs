use std::fmt;

#[derive(Debug, Clone)]
pub enum Verdict {
    Reject(String),
    Decline(String),
}

impl Verdict {
    #[inline]
    pub fn code(&self) -> i32 {
        match self {
            Verdict::Reject(_) => 1,
            Verdict::Decline(_) => 2,
        }
    }

    #[cold]
    #[inline(never)]
    pub fn reject(msg: impl Into<String>) -> Self {
        Verdict::Reject(msg.into())
    }

    #[cold]
    #[inline(never)]
    pub fn decline(msg: impl Into<String>) -> Self {
        Verdict::Decline(msg.into())
    }
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Verdict::Reject(s) | Verdict::Decline(s) => f.write_str(s),
        }
    }
}

pub type KResult<T> = Result<T, Verdict>;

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
