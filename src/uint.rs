//! Unsigned 256-bit integers. Only what reading, comparing and printing needs.
use crate::{content, error::Result, invalid};
use std::fmt;

/// Big endian, so that the derived order is the numeric one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct U256(pub [u8; 32]);

impl U256 {
    pub const ZERO: Self = Self([0; 32]);

    /// Up to 32 bytes, big endian.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut out = [0; 32];
        out[32usize.checked_sub(bytes.len())?..].copy_from_slice(bytes);
        Some(Self(out))
    }

    /// 1 to 64 hex digits without 0x.
    pub fn from_hex(digits: &str) -> Option<Self> {
        if !(1..=64).contains(&digits.len()) {
            return None;
        }
        Self::from_bytes(&content::unhex(format!("{digits:0>64}").as_bytes())?)
    }

    /// Canonical decimal, 0 or without a leading zero.
    pub fn decimal(text: &str) -> Result<Self> {
        let bad = || invalid!("Expected an unsigned 256-bit decimal integer");
        if text.is_empty()
            || !text.bytes().all(|c| c.is_ascii_digit())
            || text.len() > 78
            || (text.len() > 1 && text.starts_with('0'))
        {
            return Err(bad());
        }
        let mut out = [0u8; 32];
        for digit in text.bytes() {
            let mut carry = u32::from(digit - b'0');
            for byte in out.iter_mut().rev() {
                carry += u32::from(*byte) * 10;
                *byte = carry as u8;
                carry >>= 8;
            }
            if carry != 0 {
                return Err(bad());
            }
        }
        Ok(Self(out))
    }

    /// Like Python's hex(): 0x without leading zeros.
    pub fn hex(&self) -> String {
        let digits = content::hex(&self.0);
        let short = digits.trim_start_matches('0');
        format!("0x{}", if short.is_empty() { "0" } else { short })
    }
}

impl From<u64> for U256 {
    fn from(value: u64) -> Self {
        Self::from_bytes(&value.to_be_bytes()).expect("8 bytes fit")
    }
}

impl fmt::Display for U256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (mut rest, mut digits) = (self.0, Vec::new());
        while digits.is_empty() || rest.iter().any(|&byte| byte != 0) {
            let mut left = 0u32;
            for byte in &mut rest {
                left = left << 8 | u32::from(*byte);
                *byte = (left / 10) as u8;
                left %= 10;
            }
            digits.push(b'0' + left as u8);
        }
        digits.reverse();
        f.pad_integral(true, "", std::str::from_utf8(&digits).expect("only digits"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers() {
        let max = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
        assert_eq!(U256::decimal(max).unwrap().0, [255; 32]);
        for text in ["0", "7", "10", "172800", max] {
            let value = U256::decimal(text).unwrap();
            assert_eq!(value.to_string(), text);
            assert_eq!(U256::from_hex(&value.hex()[2..]), Some(value));
        }
        for bad in ["", "00", "01", "-1", "+1", " 1", "1e3", "٣", &format!("{}6", &max[..77]), &"9".repeat(79)] {
            assert!(U256::decimal(bad).is_err(), "{bad}");
        }
        assert_eq!(U256::from(256).hex(), "0x100");
        assert_eq!(U256::ZERO.hex(), "0x0");
        assert!(U256::from(3) < U256::from(256));
        assert!(
            U256::from_hex("").is_none() && U256::from_hex(&"0".repeat(65)).is_none() && U256::from_hex("+1").is_none()
        );
    }
}
