#![forbid(unsafe_code)]

//! Strict pure-ASCII-on-disk, integer-only JSON parser and `lamb_lean_ir_v1` -> `.lkir` binary packer.
//!
//! Enforces canonical validation rules so malformed JSON/bin cases reject cleanly.

use std::collections::{BTreeMap, HashMap};

use lamb_kernel_core::ir::{
    BinderInfo, BufWriter, DeclSafety, IrHeader, IrView, RedHints, IR_VERSION,
};

pub const MAX_JSON_DEPTH: usize = 128;

const VOLATILE_KEYS: &[&str] = &[
    "timestamp",
    "created_at",
    "updated_at",
    "elapsed",
    "elapsed_sec",
    "duration",
    "duration_sec",
    "wall_sec",
    "pid",
    "hostname",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonInt {
    U64(u64),
    I64(i64),
}

impl JsonInt {
    pub fn as_u32(&self) -> Option<u32> {
        match *self {
            JsonInt::U64(v) => u32::try_from(v).ok(),
            JsonInt::I64(v) => u32::try_from(v).ok(),
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match *self {
            JsonInt::U64(v) => Some(v),
            JsonInt::I64(v) => u64::try_from(v).ok(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(JsonInt),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

pub fn write_json_string(out: &mut String, s: &str) {
    lamb_olean_adapter::write_json_string(out, s);
}

pub fn parse_strict_json(bytes: &[u8]) -> Result<JsonValue, String> {
    for (idx, &b) in bytes.iter().enumerate() {
        if b >= 128 {
            return Err(format!(
                "non-ASCII byte 0x{:02x} at offset {} rejected",
                b, idx
            ));
        }
    }
    let mut p = Parser { bytes, pos: 0 };
    p.skip_ws();
    let val = p.parse_value(0)?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing characters at byte offset {}", p.pos));
    }
    Ok(val)
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            match b {
                b' ' | b'\n' | b'\r' | b'\t' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".into());
        }
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| String::from("unexpected end of JSON input"))?;
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => self.parse_string().map(JsonValue::Str),
            b't' => {
                self.expect_lit(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            b'f' => {
                self.expect_lit(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            b'n' => {
                self.expect_lit(b"null")?;
                Ok(JsonValue::Null)
            }
            b'-' | b'0'..=b'9' => self.parse_int().map(JsonValue::Int),
            b'N' | b'I' => Err("non-finite constant rejected".into()),
            _ => Err(format!(
                "unexpected byte 0x{:02x} at offset {}",
                b, self.pos
            )),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("invalid literal at offset {}", self.pos))
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".into());
        }
        self.pos += 1;
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected object string key at offset {}", self.pos));
            }
            let key = self.parse_string()?;
            if !key.is_ascii() {
                return Err("non-ASCII object key rejected".into());
            }
            if VOLATILE_KEYS.contains(&key.as_str()) {
                return Err(format!("volatile key '{}' rejected", key));
            }
            if map.contains_key(&key) {
                return Err(format!("duplicate object key '{}'", key));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at offset {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".into());
        }
        self.pos += 1;
        self.skip_ws();
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(out));
        }
        loop {
            let val = self.parse_value(depth)?;
            out.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(out));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1;
        let mut out = String::new();
        loop {
            let b = self
                .peek()
                .ok_or_else(|| String::from("unterminated JSON string"))?;
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                0x00..=0x1f => {
                    return Err(format!("unescaped control character 0x{:02x} in string", b));
                }
                b'\\' => {
                    let esc = self
                        .peek()
                        .ok_or_else(|| String::from("unterminated escape sequence"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let u1 = self.parse_hex4()?;
                            if (0xd800..=0xdbff).contains(&u1) {
                                if !self.bytes[self.pos..].starts_with(b"\\u") {
                                    return Err("unpaired high UTF-16 surrogate".into());
                                }
                                self.pos += 2;
                                let u2 = self.parse_hex4()?;
                                if !(0xdc00..=0xdfff).contains(&u2) {
                                    return Err("invalid low UTF-16 surrogate".into());
                                }
                                let cp =
                                    0x10000 + (((u1 as u32 - 0xd800) << 10) | (u2 as u32 - 0xdc00));
                                let ch = char::from_u32(cp)
                                    .ok_or_else(|| String::from("invalid surrogate pair"))?;
                                out.push(ch);
                            } else if (0xdc00..=0xdfff).contains(&u1) {
                                return Err("unpaired low UTF-16 surrogate".into());
                            } else {
                                let ch = char::from_u32(u1 as u32)
                                    .ok_or_else(|| String::from("invalid \\uXXXX scalar"))?;
                                out.push(ch);
                            }
                        }
                        _ => return Err(format!("invalid escape '\\{}'", esc as char)),
                    }
                }
                _ => out.push(b as char),
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated \\uXXXX escape".into());
        }
        let mut val: u16 = 0;
        for i in 0..4 {
            let b = self.bytes[self.pos + i];
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => return Err("invalid hex digit in \\uXXXX".into()),
            };
            val = (val << 4) | d;
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_int(&mut self) -> Result<JsonInt, String> {
        let start = self.pos;
        let neg = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        let d0 = self
            .peek()
            .ok_or_else(|| String::from("expected digit in integer"))?;
        match d0 {
            b'0' => {
                self.pos += 1;
                if let Some(next) = self.peek() {
                    if next.is_ascii_digit() {
                        return Err("leading zero in integer rejected".into());
                    }
                }
            }
            b'1'..=b'9' => {
                self.pos += 1;
                while let Some(b) = self.peek() {
                    if b.is_ascii_digit() {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            }
            _ => return Err("invalid integer syntax".into()),
        }
        if let Some(b) = self.peek() {
            if b == b'.' || b == b'e' || b == b'E' {
                return Err("floating-point number rejected".into());
            }
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| String::from("invalid UTF-8 in integer"))?;
        if raw == "-0" {
            return Err("negative zero '-0' rejected".into());
        }
        if neg {
            raw.parse::<i64>()
                .map(JsonInt::I64)
                .map_err(|_| format!("integer out of i64 range: {}", raw))
        } else {
            raw.parse::<u64>()
                .map(JsonInt::U64)
                .map_err(|_| format!("integer out of u64 range: {}", raw))
        }
    }
}

fn expect_obj<'a>(v: &'a JsonValue, ctx: &str) -> Result<&'a BTreeMap<String, JsonValue>, String> {
    match v {
        JsonValue::Object(m) => Ok(m),
        _ => Err(format!("expected JSON object for {}", ctx)),
    }
}

fn expect_arr<'a>(v: &'a JsonValue, ctx: &str) -> Result<&'a [JsonValue], String> {
    match v {
        JsonValue::Array(a) => Ok(a),
        _ => Err(format!("expected JSON array for {}", ctx)),
    }
}

fn expect_exact_keys(
    m: &BTreeMap<String, JsonValue>,
    keys: &[&str],
    ctx: &str,
) -> Result<(), String> {
    if m.len() != keys.len() {
        return Err(format!(
            "unexpected key count in {}: expected {}, got {}",
            ctx,
            keys.len(),
            m.len()
        ));
    }
    for k in keys {
        if !m.contains_key(*k) {
            return Err(format!("missing key '{}' in {}", k, ctx));
        }
    }
    Ok(())
}

fn get_str<'a>(m: &'a BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<&'a str, String> {
    match m.get(k) {
        Some(JsonValue::Str(s)) => Ok(s.as_str()),
        _ => Err(format!("expected string field '{}' in {}", k, ctx)),
    }
}

fn get_u32(m: &BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<u32, String> {
    match m.get(k) {
        Some(JsonValue::Int(i)) => i
            .as_u32()
            .ok_or_else(|| format!("u32 out of range for '{}' in {}", k, ctx)),
        _ => Err(format!("expected u32 field '{}' in {}", k, ctx)),
    }
}

fn get_u64(m: &BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<u64, String> {
    match m.get(k) {
        Some(JsonValue::Int(i)) => i
            .as_u64()
            .ok_or_else(|| format!("u64 out of range for '{}' in {}", k, ctx)),
        _ => Err(format!("expected u64 field '{}' in {}", k, ctx)),
    }
}

fn get_bool(m: &BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<bool, String> {
    match m.get(k) {
        Some(JsonValue::Bool(b)) => Ok(*b),
        _ => Err(format!("expected bool field '{}' in {}", k, ctx)),
    }
}

fn get_u32_vec(m: &BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<Vec<u32>, String> {
    let arr = match m.get(k) {
        Some(JsonValue::Array(a)) => a,
        _ => return Err(format!("expected array field '{}' in {}", k, ctx)),
    };
    let mut out = Vec::with_capacity(arr.len());
    for v in arr {
        match v {
            JsonValue::Int(i) => {
                let n = i
                    .as_u32()
                    .ok_or_else(|| format!("u32 out of range in '{}' of {}", k, ctx))?;
                out.push(n);
            }
            _ => return Err(format!("expected u32 element in '{}' of {}", k, ctx)),
        }
    }
    Ok(out)
}

enum NameRec {
    Anon,
    Str { p: u32, s: String },
    Num { p: u32, n: u64 },
}

enum LevelRec {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

enum ExprRec {
    BVar(u32),
    Sort(u32),
    Const {
        name: u32,
        ls: Vec<u32>,
    },
    App {
        fn_idx: u32,
        arg_idx: u32,
    },
    Lam {
        name: u32,
        bi: BinderInfo,
        ty: u32,
        body: u32,
    },
    Forall {
        name: u32,
        bi: BinderInfo,
        ty: u32,
        body: u32,
    },
    Let {
        name: u32,
        non_dep: bool,
        ty: u32,
        val: u32,
        body: u32,
    },
    LitNat(String),
    LitStr(String),
    Proj {
        sname: u32,
        idx: u32,
        s: u32,
    },
}

struct MutDefRec {
    name: u32,
    lparams: Vec<u32>,
    ty: u32,
    val: u32,
    hints: RedHints,
    safety: DeclSafety,
}

// The inductive name and type followed by each constructor's name and type.
type InductiveRec = (u32, u32, Vec<(u32, u32)>);

enum DeclRec {
    Axiom {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        is_unsafe: bool,
    },
    Def {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        val: u32,
        hints: RedHints,
        safety: DeclSafety,
    },
    Thm {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        val: u32,
    },
    Opaque {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        val: u32,
        is_unsafe: bool,
    },
    Quot,
    Induct {
        lparams: Vec<u32>,
        num_params: u32,
        is_unsafe: bool,
        types: Vec<InductiveRec>,
    },
    MutualDef {
        items: Vec<MutDefRec>,
    },
}

/// Parse strict `lamb_lean_ir_v1` JSON bytes and pack directly into validated `.lkir` binary bytes.
pub fn json_bytes_to_lkir_bin(raw: &[u8]) -> Result<Vec<u8>, String> {
    let val = parse_strict_json(raw)?;
    let root = expect_obj(&val, "root")?;
    expect_exact_keys(
        root,
        &["decls", "exprs", "levels", "names", "schema"],
        "root",
    )?;
    if get_str(root, "schema", "root")? != "lamb_lean_ir_v1" {
        return Err("unsupported schema: expected 'lamb_lean_ir_v1'".into());
    }

    let names_arr = expect_arr(&root["names"], "names")?;
    let mut names = Vec::with_capacity(names_arr.len());
    for (idx, nv) in names_arr.iter().enumerate() {
        let ctx = format!("names[{}]", idx);
        let obj = expect_obj(nv, &ctx)?;
        match get_str(obj, "k", &ctx)? {
            "anon" => {
                expect_exact_keys(obj, &["k"], &ctx)?;
                names.push(NameRec::Anon);
            }
            "str" => {
                expect_exact_keys(obj, &["k", "p", "s"], &ctx)?;
                let p = get_u32(obj, "p", &ctx)?;
                let s = get_str(obj, "s", &ctx)?.to_string();
                if s.is_empty() {
                    return Err(format!("empty Name::str segment at {}", ctx));
                }
                names.push(NameRec::Str { p, s });
            }
            "num" => {
                expect_exact_keys(obj, &["k", "n", "p"], &ctx)?;
                names.push(NameRec::Num {
                    p: get_u32(obj, "p", &ctx)?,
                    n: get_u64(obj, "n", &ctx)?,
                });
            }
            other => return Err(format!("unknown name kind '{}' at {}", other, ctx)),
        }
    }

    let levels_arr = expect_arr(&root["levels"], "levels")?;
    let mut levels = Vec::with_capacity(levels_arr.len());
    for (idx, lv) in levels_arr.iter().enumerate() {
        let ctx = format!("levels[{}]", idx);
        let obj = expect_obj(lv, &ctx)?;
        match get_str(obj, "k", &ctx)? {
            "zero" => {
                expect_exact_keys(obj, &["k"], &ctx)?;
                levels.push(LevelRec::Zero);
            }
            "succ" => {
                expect_exact_keys(obj, &["a", "k"], &ctx)?;
                levels.push(LevelRec::Succ(get_u32(obj, "a", &ctx)?));
            }
            "max" => {
                expect_exact_keys(obj, &["a", "b", "k"], &ctx)?;
                levels.push(LevelRec::Max(
                    get_u32(obj, "a", &ctx)?,
                    get_u32(obj, "b", &ctx)?,
                ));
            }
            "imax" => {
                expect_exact_keys(obj, &["a", "b", "k"], &ctx)?;
                levels.push(LevelRec::IMax(
                    get_u32(obj, "a", &ctx)?,
                    get_u32(obj, "b", &ctx)?,
                ));
            }
            "param" => {
                expect_exact_keys(obj, &["k", "name"], &ctx)?;
                levels.push(LevelRec::Param(get_u32(obj, "name", &ctx)?));
            }
            other => return Err(format!("unknown level kind '{}' at {}", other, ctx)),
        }
    }

    let exprs_arr = expect_arr(&root["exprs"], "exprs")?;
    let mut exprs = Vec::with_capacity(exprs_arr.len());
    for (idx, ev) in exprs_arr.iter().enumerate() {
        let ctx = format!("exprs[{}]", idx);
        let obj = expect_obj(ev, &ctx)?;
        match get_str(obj, "k", &ctx)? {
            "bvar" => {
                expect_exact_keys(obj, &["i", "k"], &ctx)?;
                exprs.push(ExprRec::BVar(get_u32(obj, "i", &ctx)?));
            }
            "sort" => {
                expect_exact_keys(obj, &["k", "l"], &ctx)?;
                exprs.push(ExprRec::Sort(get_u32(obj, "l", &ctx)?));
            }
            "const" => {
                expect_exact_keys(obj, &["k", "ls", "name"], &ctx)?;
                exprs.push(ExprRec::Const {
                    name: get_u32(obj, "name", &ctx)?,
                    ls: get_u32_vec(obj, "ls", &ctx)?,
                });
            }
            "app" => {
                expect_exact_keys(obj, &["arg", "fn", "k"], &ctx)?;
                exprs.push(ExprRec::App {
                    fn_idx: get_u32(obj, "fn", &ctx)?,
                    arg_idx: get_u32(obj, "arg", &ctx)?,
                });
            }
            "lam" => {
                expect_exact_keys(obj, &["bi", "body", "k", "name", "ty"], &ctx)?;
                let bi_s = get_str(obj, "bi", &ctx)?;
                let bi = BinderInfo::from_str_name(bi_s)
                    .ok_or_else(|| format!("invalid bi '{}' at {}", bi_s, ctx))?;
                exprs.push(ExprRec::Lam {
                    name: get_u32(obj, "name", &ctx)?,
                    bi,
                    ty: get_u32(obj, "ty", &ctx)?,
                    body: get_u32(obj, "body", &ctx)?,
                });
            }
            "forall" => {
                expect_exact_keys(obj, &["bi", "body", "k", "name", "ty"], &ctx)?;
                let bi_s = get_str(obj, "bi", &ctx)?;
                let bi = BinderInfo::from_str_name(bi_s)
                    .ok_or_else(|| format!("invalid bi '{}' at {}", bi_s, ctx))?;
                exprs.push(ExprRec::Forall {
                    name: get_u32(obj, "name", &ctx)?,
                    bi,
                    ty: get_u32(obj, "ty", &ctx)?,
                    body: get_u32(obj, "body", &ctx)?,
                });
            }
            "let" => {
                expect_exact_keys(obj, &["body", "k", "name", "non_dep", "ty", "val"], &ctx)?;
                exprs.push(ExprRec::Let {
                    name: get_u32(obj, "name", &ctx)?,
                    non_dep: get_bool(obj, "non_dep", &ctx)?,
                    ty: get_u32(obj, "ty", &ctx)?,
                    val: get_u32(obj, "val", &ctx)?,
                    body: get_u32(obj, "body", &ctx)?,
                });
            }
            "lit_nat" => {
                expect_exact_keys(obj, &["k", "v"], &ctx)?;
                exprs.push(ExprRec::LitNat(get_str(obj, "v", &ctx)?.to_string()));
            }
            "lit_str" => {
                expect_exact_keys(obj, &["k", "v"], &ctx)?;
                exprs.push(ExprRec::LitStr(get_str(obj, "v", &ctx)?.to_string()));
            }
            "proj" => {
                expect_exact_keys(obj, &["idx", "k", "s", "sname"], &ctx)?;
                exprs.push(ExprRec::Proj {
                    sname: get_u32(obj, "sname", &ctx)?,
                    idx: get_u32(obj, "idx", &ctx)?,
                    s: get_u32(obj, "s", &ctx)?,
                });
            }
            other => return Err(format!("unknown expr kind '{}' at {}", other, ctx)),
        }
    }

    let decls_arr = expect_arr(&root["decls"], "decls")?;
    let mut decls = Vec::with_capacity(decls_arr.len());
    for (idx, dv) in decls_arr.iter().enumerate() {
        let ctx = format!("decls[{}]", idx);
        let obj = expect_obj(dv, &ctx)?;
        match get_str(obj, "k", &ctx)? {
            "axiom" => {
                expect_exact_keys(obj, &["k", "lparams", "name", "ty", "unsafe"], &ctx)?;
                decls.push(DeclRec::Axiom {
                    name: get_u32(obj, "name", &ctx)?,
                    lparams: get_u32_vec(obj, "lparams", &ctx)?,
                    ty: get_u32(obj, "ty", &ctx)?,
                    is_unsafe: get_bool(obj, "unsafe", &ctx)?,
                });
            }
            "def" => {
                expect_exact_keys(
                    obj,
                    &[
                        "hint_height",
                        "hints",
                        "k",
                        "lparams",
                        "name",
                        "safety",
                        "ty",
                        "val",
                    ],
                    &ctx,
                )?;
                let hs = get_str(obj, "hints", &ctx)?;
                let hh = get_u32(obj, "hint_height", &ctx)?;
                let hints = RedHints::from_str_parts(hs, hh)
                    .ok_or_else(|| format!("invalid hints '{}/{}' at {}", hs, hh, ctx))?;
                let ss = get_str(obj, "safety", &ctx)?;
                let safety = DeclSafety::from_str_name(ss)
                    .ok_or_else(|| format!("invalid safety '{}' at {}", ss, ctx))?;
                decls.push(DeclRec::Def {
                    name: get_u32(obj, "name", &ctx)?,
                    lparams: get_u32_vec(obj, "lparams", &ctx)?,
                    ty: get_u32(obj, "ty", &ctx)?,
                    val: get_u32(obj, "val", &ctx)?,
                    hints,
                    safety,
                });
            }
            "thm" => {
                expect_exact_keys(obj, &["k", "lparams", "name", "ty", "val"], &ctx)?;
                decls.push(DeclRec::Thm {
                    name: get_u32(obj, "name", &ctx)?,
                    lparams: get_u32_vec(obj, "lparams", &ctx)?,
                    ty: get_u32(obj, "ty", &ctx)?,
                    val: get_u32(obj, "val", &ctx)?,
                });
            }
            "opaque" => {
                expect_exact_keys(obj, &["k", "lparams", "name", "ty", "unsafe", "val"], &ctx)?;
                decls.push(DeclRec::Opaque {
                    name: get_u32(obj, "name", &ctx)?,
                    lparams: get_u32_vec(obj, "lparams", &ctx)?,
                    ty: get_u32(obj, "ty", &ctx)?,
                    val: get_u32(obj, "val", &ctx)?,
                    is_unsafe: get_bool(obj, "unsafe", &ctx)?,
                });
            }
            "quot" => {
                expect_exact_keys(obj, &["k"], &ctx)?;
                decls.push(DeclRec::Quot);
            }
            "induct" => {
                expect_exact_keys(
                    obj,
                    &["k", "lparams", "num_params", "types", "unsafe"],
                    &ctx,
                )?;
                let t_arr = expect_arr(&obj["types"], &format!("{}.types", ctx))?;
                let mut types = Vec::with_capacity(t_arr.len());
                for (ti, tv) in t_arr.iter().enumerate() {
                    let tctx = format!("{}.types[{}]", ctx, ti);
                    let tobj = expect_obj(tv, &tctx)?;
                    expect_exact_keys(tobj, &["ctors", "name", "ty"], &tctx)?;
                    let c_arr = expect_arr(&tobj["ctors"], &format!("{}.ctors", tctx))?;
                    let mut ctors = Vec::with_capacity(c_arr.len());
                    for (ci, cv) in c_arr.iter().enumerate() {
                        let cctx = format!("{}.ctors[{}]", tctx, ci);
                        let cobj = expect_obj(cv, &cctx)?;
                        expect_exact_keys(cobj, &["name", "ty"], &cctx)?;
                        ctors.push((get_u32(cobj, "name", &cctx)?, get_u32(cobj, "ty", &cctx)?));
                    }
                    types.push((
                        get_u32(tobj, "name", &tctx)?,
                        get_u32(tobj, "ty", &tctx)?,
                        ctors,
                    ));
                }
                decls.push(DeclRec::Induct {
                    lparams: get_u32_vec(obj, "lparams", &ctx)?,
                    num_params: get_u32(obj, "num_params", &ctx)?,
                    is_unsafe: get_bool(obj, "unsafe", &ctx)?,
                    types,
                });
            }
            "mutual_def" => {
                expect_exact_keys(obj, &["items", "k"], &ctx)?;
                let i_arr = expect_arr(&obj["items"], &format!("{}.items", ctx))?;
                let mut items = Vec::with_capacity(i_arr.len());
                for (ii, iv) in i_arr.iter().enumerate() {
                    let ictx = format!("{}.items[{}]", ctx, ii);
                    let iobj = expect_obj(iv, &ictx)?;
                    expect_exact_keys(
                        iobj,
                        &[
                            "hint_height",
                            "hints",
                            "lparams",
                            "name",
                            "safety",
                            "ty",
                            "val",
                        ],
                        &ictx,
                    )?;
                    let hs = get_str(iobj, "hints", &ictx)?;
                    let hh = get_u32(iobj, "hint_height", &ictx)?;
                    let hints = RedHints::from_str_parts(hs, hh)
                        .ok_or_else(|| format!("invalid hints '{}/{}' at {}", hs, hh, ictx))?;
                    let ss = get_str(iobj, "safety", &ictx)?;
                    let safety = DeclSafety::from_str_name(ss)
                        .ok_or_else(|| format!("invalid safety '{}' at {}", ss, ictx))?;
                    items.push(MutDefRec {
                        name: get_u32(iobj, "name", &ictx)?,
                        lparams: get_u32_vec(iobj, "lparams", &ictx)?,
                        ty: get_u32(iobj, "ty", &ictx)?,
                        val: get_u32(iobj, "val", &ictx)?,
                        hints,
                        safety,
                    });
                }
                decls.push(DeclRec::MutualDef { items });
            }
            other => return Err(format!("unknown decl kind '{}' at {}", other, ctx)),
        }
    }

    pack_recs_to_bin(&names, &levels, &exprs, &decls)
}

fn pack_recs_to_bin(
    names: &[NameRec],
    levels: &[LevelRec],
    exprs: &[ExprRec],
    decls: &[DeclRec],
) -> Result<Vec<u8>, String> {
    if names.is_empty() {
        return Err("names must have at least 1 entry (anon)".into());
    }
    if levels.is_empty() {
        return Err("levels must have at least 1 entry (zero)".into());
    }
    let mut strings_buf: Vec<u8> = Vec::new();
    let mut str_pool: HashMap<&[u8], (u32, u32)> = HashMap::new();
    fn intern_str<'a>(
        s: &'a str,
        buf: &mut Vec<u8>,
        pool: &mut HashMap<&'a [u8], (u32, u32)>,
    ) -> Result<(u32, u32), String> {
        let b = s.as_bytes();
        if b.is_empty() {
            return Ok((0, 0));
        }
        if let Some(&loc) = pool.get(b) {
            return Ok(loc);
        }
        let off = u32::try_from(buf.len()).map_err(|_| String::from("strings pool overflow"))?;
        let len = u32::try_from(b.len()).map_err(|_| String::from("string length overflow"))?;
        let _ = off
            .checked_add(len)
            .ok_or_else(|| String::from("strings pool overflow"))?;
        buf.extend_from_slice(b);
        pool.insert(b, (off, len));
        Ok((off, len))
    }

    let mut name_locs = Vec::with_capacity(names.len());
    for n in names {
        match n {
            NameRec::Str { s, .. } => {
                name_locs.push(intern_str(s, &mut strings_buf, &mut str_pool)?)
            }
            _ => name_locs.push((0, 0)),
        }
    }

    let mut expr_locs = Vec::with_capacity(exprs.len());
    for e in exprs {
        match e {
            ExprRec::LitNat(v) | ExprRec::LitStr(v) => {
                expr_locs.push(intern_str(v, &mut strings_buf, &mut str_pool)?);
            }
            _ => expr_locs.push((0, 0)),
        }
    }

    let mut level_lists: Vec<u32> = Vec::new();
    let mut expr_lvl_slices = Vec::with_capacity(exprs.len());
    for e in exprs {
        match e {
            ExprRec::Const { ls, .. } if !ls.is_empty() => {
                let start = u32::try_from(level_lists.len())
                    .map_err(|_| String::from("level_lists overflow"))?;
                let len = u32::try_from(ls.len())
                    .map_err(|_| String::from("level_lists len overflow"))?;
                level_lists.extend_from_slice(ls);
                expr_lvl_slices.push((start, len));
            }
            _ => expr_lvl_slices.push((0, 0)),
        }
    }

    let mut name_lists: Vec<u32> = Vec::new();
    let mut ind_ctors: Vec<(u32, u32)> = Vec::new();
    let mut ind_types: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut mut_defs: Vec<(u32, u32, u32, u32, u32, RedHints, DeclSafety)> = Vec::new();

    enum DeclPacked {
        Axiom {
            is_unsafe: bool,
            name: u32,
            lp_s: u32,
            lp_l: u32,
            ty: u32,
        },
        Def {
            safety: DeclSafety,
            hints: RedHints,
            name: u32,
            lp_s: u32,
            lp_l: u32,
            ty: u32,
            val: u32,
        },
        Thm {
            name: u32,
            lp_s: u32,
            lp_l: u32,
            ty: u32,
            val: u32,
        },
        Opaque {
            is_unsafe: bool,
            name: u32,
            lp_s: u32,
            lp_l: u32,
            ty: u32,
            val: u32,
        },
        Quot,
        Induct {
            is_unsafe: bool,
            lp_s: u32,
            lp_l: u32,
            num_params: u32,
            it_s: u32,
            it_l: u32,
        },
        MutualDef {
            md_s: u32,
            md_l: u32,
        },
    }

    let push_nl = |nl: &mut Vec<u32>, lps: &[u32]| -> Result<(u32, u32), String> {
        if lps.is_empty() {
            Ok((0, 0))
        } else {
            let s = u32::try_from(nl.len()).map_err(|_| String::from("name_lists overflow"))?;
            let l =
                u32::try_from(lps.len()).map_err(|_| String::from("name_lists len overflow"))?;
            nl.extend_from_slice(lps);
            Ok((s, l))
        }
    };

    let mut decls_packed = Vec::with_capacity(decls.len());
    for d in decls {
        match d {
            DeclRec::Axiom {
                name,
                lparams,
                ty,
                is_unsafe,
            } => {
                let (lp_s, lp_l) = push_nl(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Axiom {
                    is_unsafe: *is_unsafe,
                    name: *name,
                    lp_s,
                    lp_l,
                    ty: *ty,
                });
            }
            DeclRec::Def {
                name,
                lparams,
                ty,
                val,
                hints,
                safety,
            } => {
                let (lp_s, lp_l) = push_nl(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Def {
                    safety: *safety,
                    hints: *hints,
                    name: *name,
                    lp_s,
                    lp_l,
                    ty: *ty,
                    val: *val,
                });
            }
            DeclRec::Thm {
                name,
                lparams,
                ty,
                val,
            } => {
                let (lp_s, lp_l) = push_nl(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Thm {
                    name: *name,
                    lp_s,
                    lp_l,
                    ty: *ty,
                    val: *val,
                });
            }
            DeclRec::Opaque {
                name,
                lparams,
                ty,
                val,
                is_unsafe,
            } => {
                let (lp_s, lp_l) = push_nl(&mut name_lists, lparams)?;
                decls_packed.push(DeclPacked::Opaque {
                    is_unsafe: *is_unsafe,
                    name: *name,
                    lp_s,
                    lp_l,
                    ty: *ty,
                    val: *val,
                });
            }
            DeclRec::Quot => decls_packed.push(DeclPacked::Quot),
            DeclRec::Induct {
                lparams,
                num_params,
                is_unsafe,
                types,
            } => {
                let (lp_s, lp_l) = push_nl(&mut name_lists, lparams)?;
                let it_s = u32::try_from(ind_types.len())
                    .map_err(|_| String::from("ind_types overflow"))?;
                let it_l = u32::try_from(types.len())
                    .map_err(|_| String::from("ind_types len overflow"))?;
                for (tname, tty, ctors) in types {
                    let c_s = if ctors.is_empty() {
                        0
                    } else {
                        u32::try_from(ind_ctors.len())
                            .map_err(|_| String::from("ind_ctors overflow"))?
                    };
                    let c_l = u32::try_from(ctors.len())
                        .map_err(|_| String::from("ind_ctors len overflow"))?;
                    for &(cn, ct) in ctors {
                        ind_ctors.push((cn, ct));
                    }
                    ind_types.push((*tname, *tty, c_s, c_l));
                }
                decls_packed.push(DeclPacked::Induct {
                    is_unsafe: *is_unsafe,
                    lp_s,
                    lp_l,
                    num_params: *num_params,
                    it_s,
                    it_l,
                });
            }
            DeclRec::MutualDef { items } => {
                let md_s =
                    u32::try_from(mut_defs.len()).map_err(|_| String::from("mut_defs overflow"))?;
                let md_l = u32::try_from(items.len())
                    .map_err(|_| String::from("mut_defs len overflow"))?;
                for it in items {
                    let (lp_s, lp_l) = push_nl(&mut name_lists, &it.lparams)?;
                    mut_defs.push((it.name, lp_s, lp_l, it.ty, it.val, it.hints, it.safety));
                }
                decls_packed.push(DeclPacked::MutualDef { md_s, md_l });
            }
        }
    }

    let header = IrHeader {
        version: IR_VERSION,
        flags: 0,
        n_strings_bytes: u32::try_from(strings_buf.len()).map_err(|_| String::from("overflow"))?,
        n_names: u32::try_from(names.len()).map_err(|_| String::from("overflow"))?,
        n_levels: u32::try_from(levels.len()).map_err(|_| String::from("overflow"))?,
        n_level_lists: u32::try_from(level_lists.len()).map_err(|_| String::from("overflow"))?,
        n_name_lists: u32::try_from(name_lists.len()).map_err(|_| String::from("overflow"))?,
        n_exprs: u32::try_from(exprs.len()).map_err(|_| String::from("overflow"))?,
        n_decls: u32::try_from(decls.len()).map_err(|_| String::from("overflow"))?,
        n_ind_types: u32::try_from(ind_types.len()).map_err(|_| String::from("overflow"))?,
        n_ind_ctors: u32::try_from(ind_ctors.len()).map_err(|_| String::from("overflow"))?,
        n_mut_defs: u32::try_from(mut_defs.len()).map_err(|_| String::from("overflow"))?,
    };
    let total = header.total_bytes().map_err(|e| e.to_string())?;
    let mut out = vec![0u8; total];
    let mut w = BufWriter::new(&mut out);
    w.write_header(&header).map_err(|e| e.to_string())?;
    w.write_bytes(&strings_buf).map_err(|e| e.to_string())?;
    for (i, n) in names.iter().enumerate() {
        match n {
            NameRec::Anon => w.write_name_anon(),
            NameRec::Str { p, .. } => w.write_name_str(*p, name_locs[i].0, name_locs[i].1),
            NameRec::Num { p, n } => w.write_name_num(*p, *n),
        }
        .map_err(|e| e.to_string())?;
    }
    for l in levels {
        match l {
            LevelRec::Zero => w.write_level_zero(),
            LevelRec::Succ(a) => w.write_level_succ(*a),
            LevelRec::Max(a, b) => w.write_level_max(*a, *b),
            LevelRec::IMax(a, b) => w.write_level_imax(*a, *b),
            LevelRec::Param(n) => w.write_level_param(*n),
        }
        .map_err(|e| e.to_string())?;
    }
    w.write_u32s(&level_lists).map_err(|e| e.to_string())?;
    w.write_u32s(&name_lists).map_err(|e| e.to_string())?;
    for (i, e) in exprs.iter().enumerate() {
        match e {
            ExprRec::BVar(idx) => w.write_expr_bvar(*idx),
            ExprRec::Sort(l) => w.write_expr_sort(*l),
            ExprRec::Const { name, .. } => {
                w.write_expr_const(*name, expr_lvl_slices[i].0, expr_lvl_slices[i].1)
            }
            ExprRec::App { fn_idx, arg_idx } => w.write_expr_app(*fn_idx, *arg_idx),
            ExprRec::Lam { name, bi, ty, body } => w.write_expr_lam(*bi, *name, *ty, *body),
            ExprRec::Forall { name, bi, ty, body } => w.write_expr_forall(*bi, *name, *ty, *body),
            ExprRec::Let {
                name,
                non_dep,
                ty,
                val,
                body,
            } => w.write_expr_let(*non_dep, *name, *ty, *val, *body),
            ExprRec::LitNat(_) => w.write_expr_lit_nat(expr_locs[i].0, expr_locs[i].1),
            ExprRec::LitStr(_) => w.write_expr_lit_str(expr_locs[i].0, expr_locs[i].1),
            ExprRec::Proj { sname, idx, s } => w.write_expr_proj(*sname, *idx, *s),
        }
        .map_err(|e| e.to_string())?;
    }
    for &(cn, ct) in &ind_ctors {
        w.write_ind_ctor(cn, ct).map_err(|e| e.to_string())?;
    }
    for &(tn, tt, cs, cl) in &ind_types {
        w.write_ind_type(tn, tt, cs, cl)
            .map_err(|e| e.to_string())?;
    }
    for &(nm, lps, lpl, ty, val, hints, safety) in &mut_defs {
        w.write_mut_def(nm, lps, lpl, ty, val, hints, safety)
            .map_err(|e| e.to_string())?;
    }
    for dp in &decls_packed {
        match dp {
            DeclPacked::Axiom {
                is_unsafe,
                name,
                lp_s,
                lp_l,
                ty,
            } => w.write_decl_axiom(*is_unsafe, *name, *lp_s, *lp_l, *ty),
            DeclPacked::Def {
                safety,
                hints,
                name,
                lp_s,
                lp_l,
                ty,
                val,
            } => w.write_decl_def(*safety, *hints, *name, *lp_s, *lp_l, *ty, *val),
            DeclPacked::Thm {
                name,
                lp_s,
                lp_l,
                ty,
                val,
            } => w.write_decl_thm(*name, *lp_s, *lp_l, *ty, *val),
            DeclPacked::Opaque {
                is_unsafe,
                name,
                lp_s,
                lp_l,
                ty,
                val,
            } => w.write_decl_opaque(*is_unsafe, *name, *lp_s, *lp_l, *ty, *val),
            DeclPacked::Quot => w.write_decl_quot(),
            DeclPacked::Induct {
                is_unsafe,
                lp_s,
                lp_l,
                num_params,
                it_s,
                it_l,
            } => w.write_decl_induct(*is_unsafe, *lp_s, *lp_l, *num_params, *it_s, *it_l),
            DeclPacked::MutualDef { md_s, md_l } => w.write_decl_mutual_def(*md_s, *md_l),
        }
        .map_err(|e| e.to_string())?;
    }
    let mut scratch = vec![0u32; header.n_exprs as usize];
    let _ = IrView::validate(&out, &mut scratch).map_err(|e| e.to_string())?;
    Ok(out)
}
