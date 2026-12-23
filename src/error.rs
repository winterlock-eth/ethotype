//! One error type. Its text goes to the user as it is.
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Wrong input or data that failed a check. Most errors.
    Invalid,
    /// IPFS, a gateway or Kubo.
    Ipfs,
    /// There is no build of the current sources of an author project.
    Outdated,
    /// The operating system or the network.
    Os,
    /// A child process took too long.
    Timeout,
    /// Wrong command line, status 64.
    Usage,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub kind: Kind,
    pub text: String,
}

pub type Result<T = ()> = std::result::Result<T, Error>;

impl Error {
    pub fn new(kind: Kind, text: impl Into<String>) -> Self {
        Self { kind, text: text.into() }
    }

    /// Name the file that an input or output error is about.
    pub fn file(path: impl AsRef<std::path::Path>, err: std::io::Error) -> Self {
        Self::new(Kind::Os, format!("{}: {err}", path.as_ref().display()))
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

impl std::error::Error for Error {}

impl From<std::io::Error> for Error {
    fn from(err: std::io::Error) -> Self {
        Self::new(Kind::Os, err.to_string())
    }
}

/// An `Error` of kind `Invalid` with a formatted text.
#[macro_export]
macro_rules! invalid {
    ($($arg:tt)*) => { $crate::error::Error::new($crate::error::Kind::Invalid, format!($($arg)*)) };
}

/// Return an `Invalid` error unless the condition holds.
#[macro_export]
macro_rules! need {
    ($cond:expr, $($arg:tt)*) => { if !$cond { return Err($crate::invalid!($($arg)*)); } };
}
