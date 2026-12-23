//! Canonical IDs and catalog labels, independent of transport.
use crate::{error::Result, invalid, need};
use ring::digest::{SHA256, digest};

/// The codec inside a CIDv1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Codec {
    Raw,
    Dag,
    Pb,
}

impl Codec {
    /// CIDv1, content codec, SHA2-256, 32 bytes.
    fn prefix(self) -> [u8; 4] {
        [
            0x01,
            match self {
                Codec::Raw => 0x55,
                Codec::Dag => 0x71,
                Codec::Pb => 0x70,
            },
            0x12,
            0x20,
        ]
    }

    /// The name that Kubo uses.
    pub fn name(self) -> &'static str {
        match self {
            Codec::Raw => "raw",
            Codec::Dag => "dag-cbor",
            Codec::Pb => "dag-pb",
        }
    }
}

const ALPHABET: &[u8; 32] = b"abcdefghijklmnopqrstuvwxyz234567";

pub fn sha256(data: &[u8]) -> [u8; 32] {
    digest(&SHA256, data).as_ref().try_into().expect("SHA-256 has 32 bytes")
}

pub fn hex(data: &[u8]) -> String {
    data.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Strict hex without a prefix.
pub fn unhex(text: &[u8]) -> Option<Vec<u8>> {
    let digit = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
    if !text.len().is_multiple_of(2) {
        return None;
    }
    text.chunks(2).map(|pair| Some(digit(pair[0])? << 4 | digit(pair[1])?)).collect()
}

/// Lowercase base32 without padding.
pub fn base32(data: &[u8]) -> String {
    let (mut out, mut buffer, mut bits) = (String::new(), 0u32, 0);
    for &byte in data {
        buffer = buffer << 8 | u32::from(byte);
        bits += 8;
        while bits >= 5 {
            bits -= 5;
            out.push(ALPHABET[(buffer >> bits & 31) as usize] as char);
        }
        buffer &= (1 << bits) - 1;
    }
    if bits > 0 {
        out.push(ALPHABET[(buffer << (5 - bits) & 31) as usize] as char);
    }
    out
}

/// Lowercase base32. Trailing bits must be zero, so that one value has one spelling.
pub fn unbase32(text: &str) -> Option<Vec<u8>> {
    let (mut out, mut buffer, mut bits) = (Vec::new(), 0u32, 0);
    for c in text.bytes() {
        buffer = buffer << 5 | ALPHABET.iter().position(|&known| known == c)? as u32;
        bits += 5;
        if bits >= 8 {
            bits -= 8;
            out.push((buffer >> bits) as u8);
            buffer &= (1 << bits) - 1;
        }
    }
    (bits < 5 && buffer == 0).then_some(out)
}

pub fn cid(data: &[u8], codec: Codec) -> String {
    text([&codec.prefix()[..], &sha256(data)].concat().as_slice())
}

/// The text of a binary CID.
pub fn text(binary: &[u8]) -> String {
    format!("b{}", base32(binary))
}

/// The 36 bytes of a valid CID.
pub fn binary(key: &str) -> Option<Vec<u8>> {
    let data = unbase32(key.strip_prefix('b')?)?;
    (key.len() == 59).then_some(data)
}

pub fn valid(key: &str, codec: Codec) -> bool {
    binary(key).is_some_and(|data| data.starts_with(&codec.prefix()))
}

/// [a-z][a-z0-9]*(-[a-z0-9]+)*
pub fn slug(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_lowercase())
        && text
            .split('-')
            .all(|part| !part.is_empty() && part.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit()))
}

pub fn validate_name(label: &str) -> Result {
    need!(
        label.len() <= 63 && slug(label) && !valid(label, Codec::Raw) && !valid(label, Codec::Dag),
        "Invalid property name. Use lowercase names like size-limit"
    );
    Ok(())
}

/// Whether a character is safe in one line of output. Line breaks, control characters and invisible
/// ones could imitate other output. That excludes the Unicode categories Cc, Cf, Co, Zl, Zp and Zs, except the space.
pub fn printable(c: char) -> bool {
    let hidden = matches!(c, '\u{ad}' | '\u{600}'..='\u{605}' | '\u{61c}' | '\u{6dd}' | '\u{70f}' | '\u{890}'..='\u{891}' |
        '\u{8e2}' | '\u{180e}' | '\u{200b}'..='\u{200f}' | '\u{202a}'..='\u{202e}' |
        '\u{2060}'..='\u{2064}' | '\u{2066}'..='\u{206f}' | '\u{e000}'..='\u{f8ff}' | '\u{feff}' |
        '\u{fff9}'..='\u{fffb}' | '\u{110bd}' | '\u{110cd}' | '\u{13430}'..='\u{1343f}' |
        '\u{1bca0}'..='\u{1bca3}' | '\u{1d173}'..='\u{1d17a}' | '\u{e0001}' | '\u{e0020}'..='\u{e007f}'
        | '\u{f0000}'..='\u{ffffd}' | '\u{100000}'..='\u{10fffd}');
    c == ' ' || !(c.is_control() || c.is_whitespace() || hidden)
}

/// Point out a likely typing mistake, like Python's difflib.get_close_matches(name, known, 1).
pub fn suggestion<'a>(name: &str, known: impl IntoIterator<Item = &'a str>) -> String {
    let best = known
        .into_iter()
        .map(|other| (ratio(other, name), other))
        .filter(|(score, _)| *score >= 0.6)
        .max_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(b.1)));
    best.map_or(String::new(), |(_, other)| format!(" Did you mean {other}?"))
}

/// Ratcliff and Obershelp: twice the matching characters over the length of both.
fn ratio(a: &str, b: &str) -> f64 {
    fn matching(a: &[char], b: &[char]) -> usize {
        let (mut best, mut start) = (0, (0, 0));
        for i in 0..a.len() {
            for j in 0..b.len() {
                let size = a[i..].iter().zip(&b[j..]).take_while(|(x, y)| x == y).count();
                if size > best {
                    (best, start) = (size, (i, j));
                }
            }
        }
        if best == 0 {
            return 0;
        }
        let (i, j) = start;
        best + matching(&a[..i], &b[..j]) + matching(&a[i + best..], &b[j + best..])
    }
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    2.0 * matching(&a, &b) as f64 / (a.len() + b.len()) as f64
}

/// The CID behind a tag-42 link, or an error for data that is no CID.
pub fn link_target(data: &[u8]) -> Result<String> {
    if data.len() != 36 {
        return Err(invalid!("Invalid link"));
    }
    Ok(text(data))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_cids() {
        assert_eq!(cid(b"", Codec::Raw), "bafkreihdwdcefgh4dqkjv67uzcmw7ojee6xedzdetojuzjevtenxquvyku");
        for codec in [Codec::Raw, Codec::Dag, Codec::Pb] {
            let key = cid(b"x", codec);
            assert!(valid(&key, codec) && key.len() == 59);
            assert_eq!(text(&binary(&key).unwrap()), key);
            assert!(
                !valid(&key.to_uppercase(), codec) && !valid(&key[..58], codec) && !valid(&format!("{key}a"), codec)
            );
        }
        // The last character carries three bits, the other two must be zero.
        let key = cid(b"x", Codec::Raw);
        let accepted = ALPHABET.iter().filter(|&&c| valid(&format!("{}{}", &key[..58], c as char), Codec::Raw)).count();
        assert_eq!(accepted, 8);
    }

    #[test]
    fn names() {
        for good in ["a", "size-limit", "a1-2b"] {
            assert!(validate_name(good).is_ok(), "{good}");
        }
        for bad in ["", "A", "1a", "a-", "-a", "a--b", "a_b", "a b", "ä", &"a".repeat(64), &cid(b"", Codec::Raw)] {
            assert!(validate_name(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn hints() {
        assert_eq!(suggestion("chek", ["check", "show"]), " Did you mean check?");
        assert_eq!(suggestion("frobnicate", ["check", "show"]), "");
    }

    #[test]
    fn printing() {
        for good in ['a', ' ', '"', '\\', '\'', 'é', '…', '漢', '🙂', '\u{301}'] {
            assert!(printable(good), "{good:?}");
        }
        for bad in
            ['\n', '\t', '\0', '\u{7f}', '\u{1b}', '\u{a0}', '\u{ad}', '\u{200b}', '\u{202e}', '\u{2028}', '\u{e000}']
        {
            assert!(!printable(bad), "{bad:?}");
        }
    }
}
