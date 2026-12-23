//! Read runtime bytecode as hex.
use crate::{content, error::Result, invalid, sys};
use std::path::Path;

pub const MAX_RUNTIME: usize = 24576;

pub fn read_runtime(path: &Path) -> Result<Vec<u8>> {
    // Optional 0x and CRLF.
    let raw = sys::read_limited(path, MAX_RUNTIME * 2 + 4)?
        .ok_or_else(|| invalid!("{} too large", path.file_name().unwrap_or_default().to_string_lossy()))?;
    parse(raw.trim_ascii())
}

pub fn parse(text: &[u8]) -> Result<Vec<u8>> {
    let digits = text.strip_prefix(b"0x").unwrap_or(text);
    content::unhex(digits)
        .filter(|code| (1..=MAX_RUNTIME).contains(&code.len()))
        .ok_or_else(|| invalid!("expected 1–{MAX_RUNTIME} bytes of runtime hex"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtimes() {
        assert_eq!(parse(b"0x00fF").unwrap(), [0, 255]);
        for bad in [&b""[..], b"0x", b"0", b"0x0", b"0X00", b"zz", b"00 00", &[b'0'; 2 * MAX_RUNTIME + 2]] {
            assert!(parse(bad).is_err());
        }
        assert_eq!(parse(&[b'0'; 2 * MAX_RUNTIME]).unwrap().len(), MAX_RUNTIME);
    }
}
