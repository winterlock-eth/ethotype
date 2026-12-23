//! Canonical JSON, byte for byte like json.dumps(obj, sort_keys=True, separators=(",", ":")) in Python.
use crate::{error::Result, invalid};
use serde_json::Value;

/// Sorted keys, no spaces and only ASCII characters.
pub fn canonical(value: &Value) -> String {
    let mut out = String::new();
    write(value, &mut out);
    out
}

fn write(value: &Value, out: &mut String) {
    match value {
        Value::String(text) => string(text, out),
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write(item, out);
            }
            out.push(']');
        }
        // The map is a BTreeMap. UTF-8 sorts like the code points that Python compares.
        Value::Object(items) => {
            out.push('{');
            for (i, (key, item)) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                string(key, out);
                out.push(':');
                write(item, out);
            }
            out.push('}');
        }
        other => out.push_str(&other.to_string()),
    }
}

fn string(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            _ => {
                for unit in c.encode_utf16(&mut [0; 2]) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
}

pub fn parse(raw: &[u8]) -> Result<Value> {
    serde_json::from_slice(raw).map_err(|err| invalid!("Invalid JSON. {err}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn like_python() {
        let value = json!({"b": [1, true, null, "é🙂\u{7f}\"\\\n\u{1}/"], "a": {}, "é": ""});
        assert_eq!(
            canonical(&value),
            r#"{"a":{},"b":[1,true,null,"\u00e9\ud83d\ude42\u007f\"\\\n\u0001/"],"\u00e9":""}"#
        );
        assert_eq!(parse(canonical(&value).as_bytes()).unwrap(), value);
    }
}
