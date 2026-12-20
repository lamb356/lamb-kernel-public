//! The IR codec accepts ASCII JSON with UTF-16 escapes. The wire accepts
//! UTF-8 JSONL as well, so escape raw non-ASCII characters at the boundary.
use crate::kernel_json::{parse_strict_json, write_json_string, JsonInt, JsonValue};
use crate::Result;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{BufRead, Read};

pub type Json = JsonValue;
pub type Object = BTreeMap<String, Json>;
pub const MAX_LINE: u64 = 64 * 1024 * 1024;

pub fn line(input: &mut impl BufRead) -> Result<Option<String>> {
    let mut buf = String::new();
    let n = input.take(MAX_LINE + 1).read_line(&mut buf)? as u64;
    if n > MAX_LINE {
        return Err("JSON line exceeds 64 MiB".into());
    }
    Ok((n > 0).then_some(buf))
}

pub fn parse(s: &str) -> Result<Object> {
    let ascii;
    let bytes = if s.is_ascii() {
        s.as_bytes()
    } else {
        let mut escaped = String::with_capacity(s.len());
        let mut backslash = false;
        for ch in s.chars() {
            if ch.is_ascii() {
                escaped.push(ch);
                backslash = ch == '\\' && !backslash;
            } else {
                if backslash {
                    return Err("invalid non-ASCII JSON escape".into());
                }
                for unit in ch.encode_utf16(&mut [0; 2]) {
                    write!(&mut escaped, "\\u{unit:04x}")?;
                }
            }
        }
        ascii = escaped;
        ascii.as_bytes()
    };
    match parse_strict_json(bytes)? {
        Json::Object(obj) => Ok(obj),
        _ => Err("expected a JSON object".into()),
    }
}

impl From<bool> for Json {
    fn from(value: bool) -> Self {
        Self::Bool(value)
    }
}

impl From<u64> for Json {
    fn from(value: u64) -> Self {
        Self::Int(JsonInt::U64(value))
    }
}

impl From<&str> for Json {
    fn from(value: &str) -> Self {
        Self::Str(value.to_owned())
    }
}

impl From<String> for Json {
    fn from(value: String) -> Self {
        Self::Str(value)
    }
}

pub fn object<const N: usize>(fields: [(&str, Json); N]) -> Object {
    fields.into_iter().map(|(k, v)| (k.to_owned(), v)).collect()
}

pub fn failure(err: impl std::fmt::Display) -> Object {
    object([("ok", false.into()), ("error", err.to_string().into())])
}

pub fn string<'a>(obj: &'a Object, key: &str) -> Result<&'a str> {
    match obj.get(key) {
        Some(Json::Str(s)) => Ok(s),
        _ => Err(format!("missing or invalid string '{key}'").into()),
    }
}

pub fn flag(obj: &Object, key: &str) -> Result<bool> {
    match obj.get(key) {
        Some(Json::Bool(value)) => Ok(*value),
        _ => Err(format!("missing or invalid boolean '{key}'").into()),
    }
}

pub fn strings(obj: &mut Object, key: &str) -> Result<Vec<String>> {
    let Some(Json::Array(values)) = obj.remove(key) else {
        return Err(format!("missing array '{key}'").into());
    };
    values
        .into_iter()
        .map(|v| match v {
            Json::Str(s) => Ok(s),
            _ => Err(format!("invalid string in '{key}'").into()),
        })
        .collect()
}

fn encode_value(out: &mut String, value: &Json) {
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Json::Int(JsonInt::I64(i)) => out.push_str(&i.to_string()),
        Json::Int(JsonInt::U64(i)) => out.push_str(&i.to_string()),
        Json::Str(s) => write_json_string(out, s),
        Json::Array(a) => {
            out.push('[');
            for (i, value) in a.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                encode_value(out, value);
            }
            out.push(']');
        }
        Json::Object(o) => encode_object(out, o),
    }
}

fn encode_object(out: &mut String, obj: &Object) {
    out.push('{');
    for (i, (key, value)) in obj.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_json_string(out, key);
        out.push(':');
        encode_value(out, value);
    }
    out.push('}');
}

pub fn encode(obj: &Object) -> String {
    let mut out = String::new();
    encode_object(&mut out, obj);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unicode_and_escapes_roundtrip() {
        let mixed = r#"{"source":"theorem α : ∀ x, x = x := by\n  intro 𝕩\n  rfl\n","diagnostics":[null,true,3,-1,{"msg":"\"\\☂"}]}"#;
        let parsed = parse(mixed).unwrap();
        assert_eq!(parsed, parse(&encode(&parsed)).unwrap());
    }

    #[test]
    fn rejects_bad_request_framing() {
        for bad in [
            "[]",
            "{}",
            "{",
            r#"{"op":"stop","op":"status"}"#,
            r#"{"op":"\ud800"}"#,
            r#"{"op":"\ϕ"}"#,
        ] {
            assert!(parse(bad)
                .and_then(|o| string(&o, "op").map(str::to_owned))
                .is_err());
        }
    }
}
