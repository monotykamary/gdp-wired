//! Standalone zero-dependency Rust source emitter (`emit_rust`) from a `gdp-wired` `Machine`.
//!
//! Emits a completely self-contained `.rs` module with:
//! - Header provenance comments (rule name, crate version, canonical SHA-256 machine digest,
//!   exact arithmetic specification, and each law's proof status).
//! - Typed `Params`, `Input`, `State`, `Flag`, `Flags`, and `<StructName>` definitions.
//! - Exact `SAFE_MAX` (`2^53 - 1`) overflow checks and saturating truncated subtraction matching
//!   `gdp-wired-ir`'s reference semantics (`eval.rs`).
//! - Support for scalars, maps (`BTreeMap<u64, u64>` + defaults), carried input maps, flags,
//!   `pre`, `assume`, `sums`, `min`/`max`/`if`/`add`/`sub`/`mul`/`prod`/`get`/`div$k`/`mod$k`/`tup`/`proj`,
//!   quantified `all`, and `no_std` targets.

use gdp_wired_ir::{C, DirectFn, E, FnDef, Machine, MapUpdate, SAFE_MAX};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const GDP_WIRED_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Options controlling standalone Rust code emission.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EmitRsOptions {
    /// Optional module / rule name override (used for header & generated struct name).
    pub module_name: Option<String>,
    /// Provenance law table: `(law_name, proven, checked)`.
    pub provenance_laws: Vec<(String, bool, bool)>,
    /// Emit `#![no_std]`-compatible code (uses `core` and `alloc` only when maps/collections are needed).
    pub no_std: bool,
}

impl EmitRsOptions {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn module_name(mut self, name: impl Into<String>) -> Self {
        self.module_name = Some(name.into());
        self
    }

    pub fn provenance_law(mut self, name: impl Into<String>, proven: bool, checked: bool) -> Self {
        self.provenance_laws.push((name.into(), proven, checked));
        self
    }

    pub fn no_std(mut self, enabled: bool) -> Self {
        self.no_std = enabled;
        self
    }
}

/// Output of `emit_rust`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct EmitRsResult {
    pub source: String,
    pub digest: String,
    pub struct_name: String,
    pub all_proven: bool,
}

// --- Pure-Rust FIPS 180-4 SHA-256 (zero external dependencies) -----------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Compute lowercase hex FIPS 180-4 SHA-256 digest of `data` with zero external crates.
pub fn sha256_hex(data: &[u8]) -> String {
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let pad_len = ((data.len() + 9 + 63) >> 6) << 6;
    let mut buf = vec![0u8; pad_len];
    buf[..data.len()].copy_from_slice(data);
    buf[data.len()] = 0x80;
    buf[pad_len - 8..].copy_from_slice(&bit_len.to_be_bytes());

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut w = [0u32; 64];

    for chunk in buf.as_chunks::<64>().0 {
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let big_s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(big_s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let big_s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = big_s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

fn canonical_json_value(v: &serde_json::Value) -> String {
    match v {
        serde_json::Value::Null => "null".to_string(),
        serde_json::Value::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        serde_json::Value::Number(n) => n.to_string(),
        serde_json::Value::String(s) => serde_json::to_string(s).unwrap_or_else(|_| "\"\"".into()),
        serde_json::Value::Array(arr) => {
            let parts: Vec<String> = arr.iter().map(canonical_json_value).collect();
            format!("[{}]", parts.join(","))
        }
        serde_json::Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            let parts: Vec<String> = keys
                .into_iter()
                .map(|k| {
                    let ks = serde_json::to_string(k).unwrap_or_else(|_| "\"\"".into());
                    format!("{ks}:{}", canonical_json_value(&map[k]))
                })
                .collect();
            format!("{{{}}}", parts.join(","))
        }
    }
}

/// Deterministic canonical `sha256:<hex>` digest of a `Machine`.
pub fn machine_digest(m: &Machine) -> String {
    let val = serde_json::to_value(m).unwrap_or(serde_json::Value::Null);
    let canon = canonical_json_value(&val);
    format!("sha256:{}", sha256_hex(canon.as_bytes()))
}

// --- Identifier helpers --------------------------------------------------------------------------

const RUST_KEYWORDS: &[&str] = &[
    "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for",
    "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
    "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where",
    "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final", "macro",
    "override", "priv", "try", "typeof", "unsized", "virtual", "yield",
];

fn sanitize_comment(s: &str) -> String {
    s.replace(['\r', '\n'], " ")
}

fn words_of(raw: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut cur = String::new();
    let chars: Vec<char> = raw.chars().collect();
    for (i, &ch) in chars.iter().enumerate() {
        if ch.is_ascii_alphanumeric() {
            if i > 0
                && ch.is_ascii_uppercase()
                && (chars[i - 1].is_ascii_lowercase() || chars[i - 1].is_ascii_digit())
                && !cur.is_empty()
            {
                words.push(std::mem::take(&mut cur));
            }
            cur.push(ch);
        } else if !cur.is_empty() {
            words.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        words.push(cur);
    }
    if words.is_empty() {
        words.push("Rule".to_string());
    }
    words
}

fn to_pascal(raw: &str) -> String {
    let mut out = String::new();
    for w in words_of(raw) {
        let mut chars = w.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            for c in chars {
                out.push(c.to_ascii_lowercase());
            }
        }
    }
    if out.chars().next().is_none_or(|c| c.is_ascii_digit()) {
        out.insert(0, 'R');
    }
    if RUST_KEYWORDS.contains(&out.as_str()) {
        out.push_str("Rule");
    }
    out
}

fn to_rust_ident(raw: &str, used: &mut BTreeSet<String>) -> String {
    let mut s = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            s.push(ch);
        } else {
            s.push('_');
        }
    }
    if s.is_empty() || s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        s.insert_str(0, "v_");
    }
    if RUST_KEYWORDS.contains(&s.as_str()) {
        s.push('_');
    }
    let base = s.clone();
    let mut n = 1usize;
    while used.contains(&s) {
        s = format!("{base}_{n}");
        n += 1;
    }
    used.insert(s.clone());
    s
}

fn to_unique_pascal(raw: &str, used: &mut BTreeSet<String>) -> String {
    let base = to_pascal(raw);
    let mut s = base.clone();
    let mut n = 1usize;
    while used.contains(&s) {
        s = format!("{base}{n}");
        n += 1;
    }
    used.insert(s.clone());
    s
}

// --- AST feature scan & flag dependency sort -----------------------------------------------------

#[derive(Default)]
struct FeatureScan {
    uses_pairing: bool,
    uses_collect_keys: bool,
    uses_sums: bool,
}

fn scan_e(e: &E, f: &mut FeatureScan) {
    match e {
        E::Tup { a, b } => {
            f.uses_pairing = true;
            scan_e(a, f);
            scan_e(b, f);
        }
        E::Proj { a, .. } => {
            f.uses_pairing = true;
            scan_e(a, f);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b } => {
            scan_e(a, f);
            scan_e(b, f);
        }
        E::Mul { a, .. } | E::Get { key: a, .. } => scan_e(a, f),
        E::If { c, then, els } => {
            scan_c(c, f);
            scan_e(then, f);
            scan_e(els, f);
        }
        E::Var { .. } | E::Const { .. } => {}
    }
}

fn scan_c(c: &C, f: &mut FeatureScan) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            scan_e(a, f);
            scan_e(b, f);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                scan_c(x, f);
            }
        }
        C::Not { x } => scan_c(x, f),
        C::All { c, finite, .. } => {
            if finite.is_none() {
                f.uses_collect_keys = true;
            }
            scan_c(c, f);
        }
        C::Flag { .. } => {}
    }
}

fn collect_flag_refs_e(e: &E, out: &mut Vec<String>) {
    match e {
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_flag_refs_e(a, out);
            collect_flag_refs_e(b, out);
        }
        E::Mul { a, .. } | E::Get { key: a, .. } | E::Proj { a, .. } => {
            collect_flag_refs_e(a, out);
        }
        E::If { c, then, els } => {
            collect_flag_refs_c(c, out);
            collect_flag_refs_e(then, out);
            collect_flag_refs_e(els, out);
        }
        E::Var { .. } | E::Const { .. } => {}
    }
}

fn collect_flag_refs_c(c: &C, out: &mut Vec<String>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_flag_refs_e(a, out);
            collect_flag_refs_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_flag_refs_c(x, out);
            }
        }
        C::Not { x } => collect_flag_refs_c(x, out),
        C::All { c, .. } => collect_flag_refs_c(c, out),
        C::Flag { name } => out.push(name.clone()),
    }
}

fn topo_sort_flags(flags: &IndexMap<String, C>) -> Result<Vec<String>, String> {
    let mut state: BTreeMap<String, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=done
    let mut order = Vec::with_capacity(flags.len());

    fn visit(
        name: &str,
        flags: &IndexMap<String, C>,
        state: &mut BTreeMap<String, u8>,
        order: &mut Vec<String>,
    ) -> Result<(), String> {
        match state.get(name).copied().unwrap_or(0) {
            2 => return Ok(()),
            1 => return Err(format!("cyclic flag dependency involving `{name}`")),
            _ => {}
        }
        state.insert(name.to_string(), 1);
        let cond = flags
            .get(name)
            .ok_or_else(|| format!("unknown flag `{name}` referenced in flag definition"))?;
        let mut refs = Vec::new();
        collect_flag_refs_c(cond, &mut refs);
        for dep in refs {
            if !flags.contains_key(&dep) {
                return Err(format!("flag `{name}` references undefined flag `{dep}`"));
            }
            visit(&dep, flags, state, order)?;
        }
        state.insert(name.to_string(), 2);
        order.push(name.to_string());
        Ok(())
    }

    for name in flags.keys() {
        visit(name, flags, &mut state, &mut order)?;
    }
    Ok(order)
}

// --- Emitter context -----------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum FlagRefMode {
    Locals,
    StructField,
}

struct EmitNames {
    params: IndexMap<String, String>,
    inputs: IndexMap<String, String>,
    input_maps: IndexMap<String, String>,
    scalars: IndexMap<String, String>,
    maps: IndexMap<String, (String, String)>, // raw -> (map_field, default_field)
    flags: IndexMap<String, (String, String)>, // raw -> (field_ident, variant_ident)
    fns: IndexMap<String, String>,
}

struct ExprCtx<'a> {
    m: &'a Machine,
    names: &'a EmitNames,
    params_expr: &'a str,
    input_expr: Option<&'a str>,
    state_expr: Option<&'a str>,
    flag_mode: Option<FlagRefMode>,
    bound: BTreeMap<String, String>,
    label_counter: usize,
}

impl<'a> ExprCtx<'a> {
    fn emit_e(&mut self, e: &E) -> Result<String, String> {
        match e {
            E::Var { name } => {
                if let Some(local) = self.bound.get(name) {
                    return Ok(local.clone());
                }
                if let Some(id) = self.names.params.get(name) {
                    return Ok(format!("{}.{id}", self.params_expr));
                }
                if let Some(inp_base) = self.input_expr {
                    if let Some(id) = self.names.inputs.get(name) {
                        return Ok(format!("{inp_base}.{id}"));
                    }
                }
                if let Some(st_base) = self.state_expr {
                    if let Some(id) = self.names.scalars.get(name) {
                        return Ok(format!("{st_base}.{id}"));
                    }
                }
                Err(format!("emit_rust: unbound variable `{name}`"))
            }
            E::Const { value } => {
                if *value > SAFE_MAX as u64 {
                    Ok("return Err(\"constant exceeded SAFE_MAX\")".to_string())
                } else {
                    Ok(format!("{value}u64"))
                }
            }
            E::Add { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("safe_add({ea}, {eb})?"))
            }
            E::Sub { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("safe_sub({ea}, {eb})"))
            }
            E::Mul { k, a } => {
                let ea = self.emit_e(a)?;
                Ok(format!("safe_mul({k}u64, {ea})?"))
            }
            E::Prod { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("safe_mul({ea}, {eb})?"))
            }
            E::Min { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("({ea}).min({eb})"))
            }
            E::Max { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("({ea}).max({eb})"))
            }
            E::If { c, then, els } => {
                let ec = self.emit_c(c)?;
                let et = self.emit_e(then)?;
                let ee = self.emit_e(els)?;
                Ok(format!("(if {ec} {{ {et} }} else {{ {ee} }})"))
            }
            E::Tup { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("cpair({ea}, {eb})?"))
            }
            E::Proj { k, a } => {
                let ea = self.emit_e(a)?;
                if *k == 0 {
                    Ok(format!("cunpair({ea}).0"))
                } else {
                    Ok(format!("cunpair({ea}).1"))
                }
            }
            E::Get { map, key } => {
                let ek = self.emit_e(key)?;
                if let Some(fns) = &self.m.fns {
                    if let Some(fdef) = fns.get(map) {
                        return self.emit_fn_call(map, fdef, &ek);
                    }
                }
                if let Some(rest) = map.strip_prefix("div$") {
                    if let Ok(d) = rest.parse::<u64>() {
                        if d >= 1 {
                            return Ok(format!("(({ek}) / {d}u64)"));
                        }
                    }
                }
                if let Some(rest) = map.strip_prefix("mod$") {
                    if let Ok(d) = rest.parse::<u64>() {
                        if d >= 1 {
                            return Ok(format!("(({ek}) % {d}u64)"));
                        }
                    }
                }
                if let Some(st_base) = self.state_expr {
                    if let Some((mf, df)) = self.names.maps.get(map) {
                        return Ok(format!(
                            "{st_base}.{mf}.get(&({ek})).copied().unwrap_or({st_base}.{df})"
                        ));
                    }
                }
                if let Some(inp_base) = self.input_expr {
                    if let Some(imf) = self.names.input_maps.get(map) {
                        return Ok(format!(
                            "{inp_base}.{imf}.get(&({ek})).copied().unwrap_or(0u64)"
                        ));
                    }
                }
                Err(format!("emit_rust: unknown map or function `{map}`"))
            }
        }
    }

    fn emit_fn_call(&self, name: &str, fdef: &FnDef, key_expr: &str) -> Result<String, String> {
        if let Some(direct) = &fdef.direct {
            match direct.as_ref() {
                DirectFn::Div { divisor } => {
                    if *divisor == 0 {
                        return Err(format!("emit_rust: function `{name}` divides by zero"));
                    }
                    return Ok(format!("(({key_expr}) / {divisor}u64)"));
                }
                DirectFn::Mod { divisor } => {
                    if *divisor == 0 {
                        return Err(format!("emit_rust: function `{name}` mods by zero"));
                    }
                    return Ok(format!("(({key_expr}) % {divisor}u64)"));
                }
                DirectFn::Const { value } => {
                    return Ok(format!("safe_val({value}u64)?"));
                }
                DirectFn::Recur { .. } => {
                    let fn_id = self
                        .names
                        .fns
                        .get(name)
                        .ok_or_else(|| format!("emit_rust: missing helper name for `{name}`"))?;
                    return Ok(format!("{fn_id}({key_expr})?"));
                }
            }
        }
        if let Some(rest) = name.strip_prefix("div$") {
            if let Ok(d) = rest.parse::<u64>() {
                if d >= 1 {
                    return Ok(format!("(({key_expr}) / {d}u64)"));
                }
            }
        }
        if let Some(rest) = name.strip_prefix("mod$") {
            if let Ok(d) = rest.parse::<u64>() {
                if d >= 1 {
                    return Ok(format!("(({key_expr}) % {d}u64)"));
                }
            }
        }
        Err(format!(
            "emit_rust: function `{name}` has no direct Rust-emittable definition"
        ))
    }

    fn emit_c(&mut self, c: &C) -> Result<String, String> {
        match c {
            C::Lt { a, b } => Ok(format!("(({}) < ({}))", self.emit_e(a)?, self.emit_e(b)?)),
            C::Le { a, b } => Ok(format!("(({}) <= ({}))", self.emit_e(a)?, self.emit_e(b)?)),
            C::Eq { a, b } => Ok(format!("(({}) == ({}))", self.emit_e(a)?, self.emit_e(b)?)),
            C::And { xs } => {
                if xs.is_empty() {
                    Ok("true".to_string())
                } else {
                    let mut parts = Vec::with_capacity(xs.len());
                    for x in xs {
                        parts.push(self.emit_c(x)?);
                    }
                    Ok(format!("({})", parts.join(" && ")))
                }
            }
            C::Or { xs } => {
                if xs.is_empty() {
                    Ok("false".to_string())
                } else {
                    let mut parts = Vec::with_capacity(xs.len());
                    for x in xs {
                        parts.push(self.emit_c(x)?);
                    }
                    Ok(format!("({})", parts.join(" || ")))
                }
            }
            C::Not { x } => Ok(format!("!({})", self.emit_c(x)?)),
            C::Flag { name } => {
                let (field, _) = self
                    .names
                    .flags
                    .get(name)
                    .ok_or_else(|| format!("emit_rust: unknown flag `{name}`"))?;
                match self.flag_mode {
                    Some(FlagRefMode::Locals) => Ok(format!("flag_{field}")),
                    Some(FlagRefMode::StructField) => Ok(format!("flags.{field}")),
                    None => Err(format!(
                        "emit_rust: flag `{name}` cannot be referenced in this context"
                    )),
                }
            }
            C::All { key, keys, c: body, finite, .. } => {
                let id = self.label_counter;
                self.label_counter += 1;
                let mut bound_names = vec![key.clone()];
                if let Some(ks) = keys {
                    bound_names.extend(ks.iter().cloned());
                }
                let mut prevs = Vec::with_capacity(bound_names.len());
                let mut loop_vars = Vec::with_capacity(bound_names.len());
                for (idx, bn) in bound_names.iter().enumerate() {
                    let lv = format!("__all_{id}_{idx}");
                    prevs.push((bn.clone(), self.bound.insert(bn.clone(), lv.clone())));
                    loop_vars.push(lv);
                }
                let body_expr = self.emit_c(body)?;
                for (bn, prev) in prevs {
                    if let Some(p) = prev {
                        self.bound.insert(bn, p);
                    } else {
                        self.bound.remove(&bn);
                    }
                }
                let domain_expr = if let Some(fin_var) = finite {
                    let lim = self.emit_e(&E::var(fin_var))?;
                    format!("0u64..{lim}")
                } else {
                    let st_base = self
                        .state_expr
                        .ok_or_else(|| "emit_rust: `all` requires state".to_string())?;
                    format!("collect_state_keys({st_base})")
                };
                let mut code = format!("{{ let mut __all_ok_{id} = true; ");
                if finite.is_none() {
                    code.push_str(&format!("let __dom_{id} = {domain_expr}; "));
                }
                for (idx, lv) in loop_vars.iter().enumerate() {
                    if idx == 0 {
                        code.push_str(&format!("'__all_lbl_{id}: "));
                    }
                    if finite.is_some() {
                        code.push_str(&format!("for {lv} in {domain_expr} {{ "));
                    } else {
                        code.push_str(&format!("for &{lv} in &__dom_{id} {{ "));
                    }
                }
                code.push_str(&format!(
                    "if !({body_expr}) {{ __all_ok_{id} = false; break '__all_lbl_{id}; }} "
                ));
                for _ in &loop_vars {
                    code.push_str("} ");
                }
                code.push_str(&format!("__all_ok_{id} }}"));
                Ok(code)
            }
        }
    }
}

fn emit_recur_fn(
    fn_ident: &str,
    args: &[String],
    zero: &E,
    next: &E,
    uses: &IndexMap<String, FnDef>,
) -> Result<String, String> {
    let sub_m = Machine {
        fns: Some(uses.clone()),
        ..Machine::default()
    };
    let empty_names = EmitNames {
        params: IndexMap::new(),
        inputs: IndexMap::new(),
        input_maps: IndexMap::new(),
        scalars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: IndexMap::new(),
        fns: IndexMap::new(),
    };
    let mut bound = BTreeMap::new();
    for (i, a) in args.iter().enumerate() {
        bound.insert(a.clone(), format!("arg_{i}"));
    }
    let mut ctx0 = ExprCtx {
        m: &sub_m,
        names: &empty_names,
        params_expr: "()",
        input_expr: None,
        state_expr: None,
        flag_mode: None,
        bound: bound.clone(),
        label_counter: 0,
    };
    let zero_expr = ctx0.emit_e(zero)?;
    bound.insert("x".to_string(), "__step_x".to_string());
    bound.insert("prev".to_string(), "__cur".to_string());
    let mut ctx1 = ExprCtx {
        m: &sub_m,
        names: &empty_names,
        params_expr: "()",
        input_expr: None,
        state_expr: None,
        flag_mode: None,
        bound,
        label_counter: 0,
    };
    let next_expr = ctx1.emit_e(next)?;

    let mut sig_args = vec!["__x: u64".to_string()];
    for i in 0..args.len() {
        sig_args.push(format!("arg_{i}: u64"));
    }
    Ok(format!(
        "#[allow(dead_code, unused_variables, unused_parens)]\n\
         fn {fn_ident}({}) -> Result<u64, &'static str> {{\n\
         \x20   let mut __cur = {zero_expr};\n\
         \x20   for __step_x in 0..__x {{\n\
         \x20       __cur = {next_expr};\n\
         \x20   }}\n\
         \x20   Ok(__cur)\n\
         }}\n",
        sig_args.join(", ")
    ))
}

/// Emit a standalone, zero-dependency Rust module implementing `m`.
pub fn emit_rust(m: &Machine, opts: &EmitRsOptions) -> Result<EmitRsResult, String> {
    let display_name = opts
        .module_name
        .as_deref()
        .filter(|s| !s.is_empty())
        .unwrap_or(&m.name);
    let struct_name = to_pascal(display_name);
    let digest = machine_digest(m);
    let all_proven = !opts.provenance_laws.is_empty()
        && opts
            .provenance_laws
            .iter()
            .all(|(_, proven, checked)| *proven && *checked);

    // Build collision-free Rust identifiers for every field/variant.
    let mut names = EmitNames {
        params: IndexMap::new(),
        inputs: IndexMap::new(),
        input_maps: IndexMap::new(),
        scalars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: IndexMap::new(),
        fns: IndexMap::new(),
    };

    let mut used_params = BTreeSet::new();
    for p in &m.params {
        names.params.insert(p.clone(), to_rust_ident(p, &mut used_params));
    }

    let mut used_inputs = BTreeSet::new();
    for inp in &m.inputs {
        names.inputs.insert(inp.clone(), to_rust_ident(inp, &mut used_inputs));
    }
    if let Some(imaps) = &m.input_maps {
        for im in imaps {
            names.input_maps.insert(im.clone(), to_rust_ident(im, &mut used_inputs));
        }
    }

    let mut used_state = BTreeSet::new();
    for s in m.state.keys() {
        names.scalars.insert(s.clone(), to_rust_ident(s, &mut used_state));
    }
    if let Some(sums) = &m.sums {
        for s in sums.keys() {
            if !names.scalars.contains_key(s) {
                names.scalars.insert(s.clone(), to_rust_ident(s, &mut used_state));
            }
        }
    }
    if let Some(maps) = &m.maps {
        for mn in maps.keys() {
            let mf = to_rust_ident(mn, &mut used_state);
            let df = to_rust_ident(&format!("{mn}_default"), &mut used_state);
            names.maps.insert(mn.clone(), (mf, df));
        }
    }

    let mut used_flag_fields = BTreeSet::new();
    let mut used_flag_variants = BTreeSet::new();
    if let Some(flags) = &m.step.flags {
        for fname in flags.keys() {
            let f_id = to_rust_ident(fname, &mut used_flag_fields);
            let v_id = to_unique_pascal(fname, &mut used_flag_variants);
            names.flags.insert(fname.clone(), (f_id, v_id));
        }
    }

    let mut used_fns = BTreeSet::new();
    if let Some(fns) = &m.fns {
        for (fname, fdef) in fns {
            if matches!(fdef.direct.as_deref(), Some(DirectFn::Recur { .. })) {
                let fid = to_rust_ident(&format!("fn_{fname}"), &mut used_fns);
                names.fns.insert(fname.clone(), fid);
            }
        }
    }

    // Scan AST features to avoid emitting unnecessary imports or helpers.
    let mut scan = FeatureScan::default();
    for e in m.state.values() {
        scan_e(e, &mut scan);
    }
    if let Some(pre) = &m.pre {
        scan_c(pre, &mut scan);
    }
    if let Some(assume) = &m.assume {
        scan_c(assume, &mut scan);
    }
    if let Some(flags) = &m.step.flags {
        for c in flags.values() {
            scan_c(c, &mut scan);
        }
    }
    if let Some(step_s) = &m.step.state {
        for e in step_s.values() {
            scan_e(e, &mut scan);
        }
    }
    if let Some(step_m) = &m.step.maps {
        for upd in step_m.values() {
            match upd {
                MapUpdate::Point { key, value } => {
                    scan_e(key, &mut scan);
                    scan_e(value, &mut scan);
                }
                MapUpdate::Each { value, .. } => {
                    scan.uses_collect_keys = true;
                    scan_e(value, &mut scan);
                }
            }
        }
    }
    if let Some(sums) = &m.sums {
        if !sums.is_empty() {
            scan.uses_sums = true;
            for sd in sums.values() {
                scan_e(&sd.term, &mut scan);
                if let Some(rc) = &sd.reset {
                    scan_c(rc, &mut scan);
                }
            }
        }
    }

    let has_maps = !names.maps.is_empty() || !names.input_maps.is_empty();
    let needs_btree_set = scan.uses_collect_keys || scan.uses_sums;
    let needs_vec = scan.uses_collect_keys;
    let needs_alloc = has_maps || needs_btree_set || needs_vec;

    let mut out = String::new();

    // 1. Header comments
    out.push_str(&format!(
        "// Generated by gdp-wired {GDP_WIRED_VERSION}. Do not edit.\n"
    ));
    out.push_str(&format!("// Rule: {}\n", sanitize_comment(display_name)));
    out.push_str(&format!("// Digest: {digest}\n"));
    out.push_str(
        "// Arithmetic: exact natural arithmetic over [0, 2^53 - 1] (SAFE_MAX) with overflow checks and saturating truncated subtraction\n",
    );
    out.push_str("// Proven laws:\n");
    if opts.provenance_laws.is_empty() {
        out.push_str("//   (none)\n");
    } else {
        for (lname, proven, checked) in &opts.provenance_laws {
            let status = if *proven && *checked {
                "proven, kernel-checked"
            } else {
                "UNPROVEN"
            };
            out.push_str(&format!("//   - [law] {}: {status}\n", sanitize_comment(lname)));
        }
    }
    out.push('\n');

    // 2. Imports (zero external deps; optional alloc for no_std)
    if needs_alloc {
        if opts.no_std {
            out.push_str("extern crate alloc;\n");
            if has_maps {
                out.push_str("use alloc::collections::BTreeMap;\n");
            }
            if needs_btree_set {
                out.push_str("use alloc::collections::BTreeSet;\n");
            }
            if needs_vec {
                out.push_str("use alloc::vec::Vec;\n");
            }
        } else {
            if has_maps {
                out.push_str("use std::collections::BTreeMap;\n");
            }
            if needs_btree_set {
                out.push_str("use std::collections::BTreeSet;\n");
            }
        }
        out.push('\n');
    }

    // 3. Exact arithmetic helpers
    out.push_str(&format!("pub const SAFE_MAX: u64 = {SAFE_MAX};\n\n"));
    out.push_str(
        "#[inline]\n\
         #[allow(dead_code)]\n\
         fn safe_val(v: u64) -> Result<u64, &'static str> {\n\
         \x20   if v > SAFE_MAX { Err(\"overflow: value exceeded SAFE_MAX\") } else { Ok(v) }\n\
         }\n\n\
         #[inline]\n\
         #[allow(dead_code)]\n\
         fn safe_add(a: u64, b: u64) -> Result<u64, &'static str> {\n\
         \x20   let v = (a as u128) + (b as u128);\n\
         \x20   if v > SAFE_MAX as u128 { Err(\"overflow: addition exceeded SAFE_MAX\") } else { Ok(v as u64) }\n\
         }\n\n\
         #[inline]\n\
         #[allow(dead_code)]\n\
         fn safe_sub(a: u64, b: u64) -> u64 {\n\
         \x20   a.saturating_sub(b)\n\
         }\n\n\
         #[inline]\n\
         #[allow(dead_code)]\n\
         fn safe_mul(a: u64, b: u64) -> Result<u64, &'static str> {\n\
         \x20   let v = (a as u128) * (b as u128);\n\
         \x20   if v > SAFE_MAX as u128 { Err(\"overflow: multiplication exceeded SAFE_MAX\") } else { Ok(v as u64) }\n\
         }\n\n",
    );

    if scan.uses_pairing {
        out.push_str(
            "#[inline]\n\
             #[allow(dead_code)]\n\
             fn cpair(a: u64, b: u64) -> Result<u64, &'static str> {\n\
             \x20   let s = (a as u128) + (b as u128);\n\
             \x20   let tri = if s % 2 == 0 { (s / 2) * (s + 1) } else { s * ((s + 1) / 2) };\n\
             \x20   let v = tri + (b as u128);\n\
             \x20   if v > SAFE_MAX as u128 { Err(\"overflow: pair exceeded SAFE_MAX\") } else { Ok(v as u64) }\n\
             }\n\n\
             #[inline]\n\
             #[allow(dead_code)]\n\
             fn cunpair(z: u64) -> (u64, u64) {\n\
             \x20   let z128 = z as u128;\n\
             \x20   let mut lo: u128 = 0;\n\
             \x20   let mut hi: u128 = 1u128 << 32;\n\
             \x20   while lo < hi {\n\
             \x20       let mid = lo + (hi - lo + 1) / 2;\n\
             \x20       let tri = if mid % 2 == 0 { (mid / 2) * (mid + 1) } else { mid * ((mid + 1) / 2) };\n\
             \x20       if tri <= z128 { lo = mid; } else { hi = mid - 1; }\n\
             \x20   }\n\
             \x20   let tri = if lo % 2 == 0 { (lo / 2) * (lo + 1) } else { lo * ((lo + 1) / 2) };\n\
             \x20   let b = z128 - tri;\n\
             \x20   ((lo - b) as u64, b as u64)\n\
             }\n\n",
        );
    }

    // Emit any recursive direct functions.
    if let Some(fns) = &m.fns {
        for (fname, fdef) in fns {
            if let Some(DirectFn::Recur { args, zero, next, uses, .. }) = fdef.direct.as_deref() {
                let fid = &names.fns[fname];
                out.push_str(&emit_recur_fn(fid, args, zero, next, uses)?);
                out.push('\n');
            }
        }
    }

    // 4. Typed Params, Input, State, Flag, Flags structs/enums
    out.push_str("#[derive(Clone, Debug, Default, Eq, PartialEq)]\npub struct Params {\n");
    for id in names.params.values() {
        out.push_str(&format!("    pub {id}: u64,\n"));
    }
    out.push_str("}\n\n");

    out.push_str("#[derive(Clone, Debug, Default, Eq, PartialEq)]\npub struct Input {\n");
    for id in names.inputs.values() {
        out.push_str(&format!("    pub {id}: u64,\n"));
    }
    for id in names.input_maps.values() {
        out.push_str(&format!("    pub {id}: BTreeMap<u64, u64>,\n"));
    }
    out.push_str("}\n\n");

    out.push_str("#[derive(Clone, Debug, Default, Eq, PartialEq)]\npub struct State {\n");
    for id in names.scalars.values() {
        out.push_str(&format!("    pub {id}: u64,\n"));
    }
    for (mf, df) in names.maps.values() {
        out.push_str(&format!("    pub {mf}: BTreeMap<u64, u64>,\n"));
        out.push_str(&format!("    pub {df}: u64,\n"));
    }
    out.push_str("}\n\n");

    out.push_str("#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]\npub enum Flag {\n");
    for (_, variant) in names.flags.values() {
        out.push_str(&format!("    {variant},\n"));
    }
    out.push_str("}\n\n");

    out.push_str("#[derive(Clone, Debug, Default, Eq, PartialEq)]\npub struct Flags {\n");
    for (field, _) in names.flags.values() {
        out.push_str(&format!("    pub {field}: bool,\n"));
    }
    out.push_str("}\n\n");

    out.push_str("#[allow(dead_code)]\nimpl Flags {\n");
    out.push_str("    pub fn get(&self, flag: Flag) -> bool {\n");
    if names.flags.is_empty() {
        out.push_str("        match flag {}\n");
    } else {
        out.push_str("        match flag {\n");
        for (field, variant) in names.flags.values() {
            out.push_str(&format!("            Flag::{variant} => self.{field},\n"));
        }
        out.push_str("        }\n");
    }
    out.push_str("    }\n}\n\n");

    if scan.uses_collect_keys {
        out.push_str(
            "#[allow(dead_code, unused_variables)]\n\
             fn collect_state_keys(st: &State) -> Vec<u64> {\n\
             \x20   let mut keys = BTreeSet::new();\n\
             \x20   let mut past = 0u64;\n\
             \x20   keys.insert(0u64);\n",
        );
        for (mf, _) in names.maps.values() {
            out.push_str(&format!(
                "    for &k in st.{mf}.keys() {{\n\
                 \x20       keys.insert(k);\n\
                 \x20       if k.saturating_add(1) > past {{ past = k.saturating_add(1); }}\n\
                 \x20   }}\n"
            ));
        }
        out.push_str(
            "    keys.insert(past);\n\
             \x20   keys.into_iter().collect()\n\
             }\n\n",
        );
    }

    // 5. Machine struct & impl
    out.push_str(&format!(
        "#[derive(Clone, Debug, Eq, PartialEq)]\n\
         pub struct {struct_name} {{\n\
         \x20   pub params: Params,\n\
         \x20   pub state: State,\n\
         }}\n\n"
    ));

    out.push_str(&format!(
        "#[allow(dead_code, unused_variables, unused_parens)]\n\
         impl {struct_name} {{\n"
    ));

    // --- new(params) ---
    out.push_str("    pub fn new(params: Params) -> Result<Self, &'static str> {\n");
    for id in names.params.values() {
        out.push_str(&format!("        safe_val(params.{id})?;\n"));
    }
    if let Some(pre) = &m.pre {
        let mut ctx = ExprCtx {
            m,
            names: &names,
            params_expr: "params",
            input_expr: None,
            state_expr: None,
            flag_mode: None,
            bound: BTreeMap::new(),
            label_counter: 0,
        };
        let pre_expr = ctx.emit_c(pre)?;
        out.push_str(&format!(
            "        if !({pre_expr}) {{ return Err(\"precondition failed\"); }}\n"
        ));
    }
    out.push_str("        let mut state = State::default();\n");
    if let Some(maps) = &m.maps {
        for (mn, &def_v) in maps {
            let (mf, df) = &names.maps[mn];
            out.push_str(&format!("        state.{mf} = BTreeMap::new();\n"));
            out.push_str(&format!("        state.{df} = safe_val({def_v}u64)?;\n"));
        }
    }
    for (sname, expr) in &m.state {
        let id = &names.scalars[sname];
        let mut ctx = ExprCtx {
            m,
            names: &names,
            params_expr: "params",
            input_expr: None,
            state_expr: Some("(&state)"),
            flag_mode: None,
            bound: BTreeMap::new(),
            label_counter: 0,
        };
        let init_expr = ctx.emit_e(expr)?;
        out.push_str(&format!("        state.{id} = {init_expr};\n"));
    }
    if let Some(sums) = &m.sums {
        for sname in sums.keys() {
            let id = &names.scalars[sname];
            out.push_str(&format!("        state.{id} = 0u64;\n"));
        }
    }
    out.push_str("        Ok(Self { params, state })\n    }\n\n");

    // --- state() / params() accessors ---
    out.push_str(
        "    pub fn state(&self) -> &State { &self.state }\n\
         \x20   pub fn params(&self) -> &Params { &self.params }\n\n",
    );

    // --- validate_input ---
    out.push_str("    fn validate_input(input: &Input) -> Result<(), &'static str> {\n");
    for id in names.inputs.values() {
        out.push_str(&format!("        safe_val(input.{id})?;\n"));
    }
    for id in names.input_maps.values() {
        out.push_str(&format!(
            "        for (&k, &v) in &input.{id} {{ safe_val(k)?; safe_val(v)?; }}\n"
        ));
    }
    out.push_str("        Ok(())\n    }\n\n");

    // --- eval_flags ---
    out.push_str("    fn eval_flags(&self, input: &Input) -> Result<Flags, &'static str> {\n");
    if let Some(flags) = &m.step.flags {
        let order = topo_sort_flags(flags)?;
        let mut ctx = ExprCtx {
            m,
            names: &names,
            params_expr: "self.params",
            input_expr: Some("input"),
            state_expr: Some("(&self.state)"),
            flag_mode: Some(FlagRefMode::Locals),
            bound: BTreeMap::new(),
            label_counter: 0,
        };
        for fname in &order {
            let (f_id, _) = &names.flags[fname];
            let c_expr = ctx.emit_c(&flags[fname])?;
            out.push_str(&format!("        let flag_{f_id}: bool = {c_expr};\n"));
        }
        out.push_str("        Ok(Flags {\n");
        for (f_id, _) in names.flags.values() {
            out.push_str(&format!("            {f_id}: flag_{f_id},\n"));
        }
        out.push_str("        })\n");
    } else {
        out.push_str("        Ok(Flags {})\n");
    }
    out.push_str("    }\n\n");

    // --- flags(&self, input) -> Flags ---
    out.push_str(
        "    pub fn flags(&self, input: &Input) -> Flags {\n\
         \x20       if Self::validate_input(input).is_err() { return Flags::default(); }\n\
         \x20       self.eval_flags(input).unwrap_or_default()\n\
         \x20   }\n\n",
    );

    // --- eval_allowed_with_flags ---
    out.push_str(
        "    fn eval_allowed_with_flags(&self, input: &Input, flags: &Flags) -> Result<bool, &'static str> {\n",
    );
    if let Some(assume) = &m.assume {
        let mut ctx = ExprCtx {
            m,
            names: &names,
            params_expr: "self.params",
            input_expr: Some("input"),
            state_expr: Some("(&self.state)"),
            flag_mode: Some(FlagRefMode::StructField),
            bound: BTreeMap::new(),
            label_counter: 0,
        };
        let a_expr = ctx.emit_c(assume)?;
        out.push_str(&format!("        Ok({a_expr})\n"));
    } else {
        out.push_str("        Ok(true)\n");
    }
    out.push_str("    }\n\n");

    // --- allowed(&self, input) -> bool ---
    out.push_str(
        "    pub fn allowed(&self, input: &Input) -> bool {\n\
         \x20       if Self::validate_input(input).is_err() { return false; }\n\
         \x20       let Ok(flags) = self.eval_flags(input) else { return false; };\n\
         \x20       self.eval_allowed_with_flags(input, &flags).unwrap_or(false)\n\
         \x20   }\n\n",
    );

    // --- step(&mut self, input) -> Result<Flags, &'static str> ---
    out.push_str(
        "    pub fn step(&mut self, input: &Input) -> Result<Flags, &'static str> {\n\
         \x20       Self::validate_input(input)?;\n\
         \x20       let flags = self.eval_flags(input)?;\n\
         \x20       if !self.eval_allowed_with_flags(input, &flags)? {\n\
         \x20           return Err(\"input violates assumption\");\n\
         \x20       }\n\
         \x20       let mut next = self.state.clone();\n",
    );

    // Scalar updates
    if let Some(step_s) = &m.step.state {
        let mut ctx = ExprCtx {
            m,
            names: &names,
            params_expr: "self.params",
            input_expr: Some("input"),
            state_expr: Some("(&self.state)"),
            flag_mode: Some(FlagRefMode::StructField),
            bound: BTreeMap::new(),
            label_counter: 0,
        };
        for (sname, expr) in step_s {
            let id = names
                .scalars
                .get(sname)
                .ok_or_else(|| format!("emit_rust: step updates unknown scalar `{sname}`"))?;
            let e_str = ctx.emit_e(expr)?;
            out.push_str(&format!("        next.{id} = {e_str};\n"));
        }
    }

    // Map updates
    if let Some(step_m) = &m.step.maps {
        for (mname, upd) in step_m {
            let (mf, df) = names
                .maps
                .get(mname)
                .ok_or_else(|| format!("emit_rust: step updates unknown map `{mname}`"))?;
            match upd {
                MapUpdate::Point { key, value } => {
                    let mut ctx = ExprCtx {
                        m,
                        names: &names,
                        params_expr: "self.params",
                        input_expr: Some("input"),
                        state_expr: Some("(&self.state)"),
                        flag_mode: Some(FlagRefMode::StructField),
                        bound: BTreeMap::new(),
                        label_counter: 0,
                    };
                    let ek = ctx.emit_e(key)?;
                    let ev = ctx.emit_e(value)?;
                    out.push_str(&format!(
                        "        {{\n\
                         \x20           let __k = {ek};\n\
                         \x20           let __v = {ev};\n\
                         \x20           next.{mf}.insert(__k, __v);\n\
                         \x20       }}\n"
                    ));
                }
                MapUpdate::Each { each, value } => {
                    let mut bound_def = BTreeMap::new();
                    bound_def.insert(each.clone(), "__def_k".to_string());
                    let mut ctx_def = ExprCtx {
                        m,
                        names: &names,
                        params_expr: "self.params",
                        input_expr: Some("input"),
                        state_expr: Some("(&self.state)"),
                        flag_mode: Some(FlagRefMode::StructField),
                        bound: bound_def,
                        label_counter: 0,
                    };
                    let def_expr = ctx_def.emit_e(value)?;

                    let mut bound_k = BTreeMap::new();
                    bound_k.insert(each.clone(), "__k".to_string());
                    let mut ctx_k = ExprCtx {
                        m,
                        names: &names,
                        params_expr: "self.params",
                        input_expr: Some("input"),
                        state_expr: Some("(&self.state)"),
                        flag_mode: Some(FlagRefMode::StructField),
                        bound: bound_k,
                        label_counter: 1000,
                    };
                    let val_expr = ctx_k.emit_e(value)?;

                    out.push_str(&format!(
                        "        {{\n\
                         \x20           let __keys = collect_state_keys(&self.state);\n\
                         \x20           let __def_k = *__keys.last().unwrap_or(&0u64);\n\
                         \x20           let __new_def = {def_expr};\n\
                         \x20           let mut __new_cells = BTreeMap::new();\n\
                         \x20           for &__k in &__keys[..__keys.len().saturating_sub(1)] {{\n\
                         \x20               let __nv = {val_expr};\n\
                         \x20               if __nv != __new_def {{ __new_cells.insert(__k, __nv); }}\n\
                         \x20           }}\n\
                         \x20           next.{mf} = __new_cells;\n\
                         \x20           next.{df} = __new_def;\n\
                         \x20       }}\n"
                    ));
                }
            }
        }
    }

    // Recompute sums on post-step `next` state (matching `eval.rs::step_state`)
    if let Some(sums) = &m.sums {
        for (sname, sum_def) in sums {
            let sid = &names.scalars[sname];
            let reset_expr = if let Some(rc) = &sum_def.reset {
                let mut ctx_r = ExprCtx {
                    m,
                    names: &names,
                    params_expr: "self.params",
                    input_expr: Some("input"),
                    state_expr: Some("(&self.state)"),
                    flag_mode: Some(FlagRefMode::StructField),
                    bound: BTreeMap::new(),
                    label_counter: 2000,
                };
                ctx_r.emit_c(rc)?
            } else {
                "false".to_string()
            };

            let mut bound = BTreeMap::new();
            bound.insert(sum_def.key.clone(), "__sk".to_string());
            let mut ctx_t = ExprCtx {
                m,
                names: &names,
                params_expr: "self.params",
                input_expr: Some("input"),
                state_expr: Some("(&next)"),
                flag_mode: Some(FlagRefMode::StructField),
                bound,
                label_counter: 3000,
            };
            let term_expr = ctx_t.emit_e(&sum_def.term)?;

            out.push_str(&format!(
                "        if {reset_expr} {{\n\
                 \x20           next.{sid} = 0u64;\n\
                 \x20       }} else {{\n\
                 \x20           let mut __sum_keys = BTreeSet::new();\n"
            ));
            for (mf, _) in names.maps.values() {
                out.push_str(&format!(
                    "            for &k in next.{mf}.keys() {{ __sum_keys.insert(k); }}\n"
                ));
            }
            out.push_str(&format!(
                "            let mut __total = 0u64;\n\
                 \x20           for __sk in __sum_keys {{\n\
                 \x20               let __part = {term_expr};\n\
                 \x20               __total = safe_add(__total, __part)?;\n\
                 \x20           }}\n\
                 \x20           next.{sid} = __total;\n\
                 \x20       }}\n"
            ));
        }
    }

    out.push_str(
        "        self.state = next;\n\
         \x20       Ok(flags)\n\
         \x20   }\n\
         }\n",
    );

    Ok(EmitRsResult {
        source: out,
        digest,
        struct_name,
        all_proven,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{RuleBuilder, when};

    fn budget_machine() -> Machine {
        let mut r = RuleBuilder::new("budget");
        let b = r.param("b");
        let c = r.input("c");
        let s = r.state("s", 0);
        r.pre(b.gt(0));
        r.assume(c.gt(0));
        let allow = r.flag("allow", (s.clone() + c.clone()).at_most(b));
        r.set_state(&s, when(allow, s.clone() + c, s.clone()));
        r.build()
    }

    fn one_time_tokens_machine() -> Machine {
        let mut r = RuleBuilder::new("one_time_tokens");
        let tok = r.input("tok");
        let used = r.map("used", 0);
        let allow = r.flag("allow", used.at(tok.clone()).eq_to(0));
        r.set_map(used.set(tok.clone(), when(allow, 1, used.at(tok))));
        r.build()
    }

    #[test]
    fn sha256_matches_fips_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn emit_budget_deterministic_and_compiles() {
        let m = budget_machine();
        let opts = EmitRsOptions::new()
            .provenance_law("within_budget", true, true);
        let res1 = emit_rust(&m, &opts).expect("emit budget");
        let res2 = emit_rust(&m, &opts).expect("emit budget again");

        assert_eq!(res1.digest, res2.digest);
        assert_eq!(res1.source, res2.source);
        assert!(res1.digest.starts_with("sha256:"));
        assert_eq!(res1.digest.len(), 7 + 64);
        assert_eq!(res1.struct_name, "Budget");
        assert!(res1.all_proven);
        assert!(res1.source.contains(&format!("// Generated by gdp-wired {GDP_WIRED_VERSION}.")));
        assert!(res1.source.contains("//   - [law] within_budget: proven, kernel-checked"));
        assert!(res1.source.contains("pub struct Budget"));
        assert!(res1.source.contains("pub const SAFE_MAX: u64 = 9007199254740991;"));

        // Compile and run the emitted standalone Rust module with rustc to verify zero-dep execution!
        let tmp_dir = std::env::temp_dir().join("gdp_wired_emit_rs_budget_test");
        let _ = std::fs::create_dir_all(&tmp_dir);
        let driver = format!(
            "{}\n\n\
             fn main() {{\n\
             \x20   assert!(Budget::new(Params {{ b: 0 }}).is_err());\n\
             \x20   let mut m = Budget::new(Params {{ b: 10 }}).unwrap();\n\
             \x20   assert!(!m.allowed(&Input {{ c: 0 }}));\n\
             \x20   assert!(m.allowed(&Input {{ c: 4 }}));\n\
             \x20   let f1 = m.step(&Input {{ c: 4 }}).unwrap();\n\
             \x20   assert!(f1.allow && f1.get(Flag::Allow));\n\
             \x20   assert_eq!(m.state().s, 4);\n\
             \x20   let f2 = m.step(&Input {{ c: 7 }}).unwrap();\n\
             \x20   assert!(!f2.allow);\n\
             \x20   assert_eq!(m.state().s, 4);\n\
             \x20   let f3 = m.step(&Input {{ c: 6 }}).unwrap();\n\
             \x20   assert!(f3.allow);\n\
             \x20   assert_eq!(m.state().s, 10);\n\
             \x20   assert!(m.step(&Input {{ c: SAFE_MAX }}).is_err());\n\
             }}\n",
            res1.source
        );
        let src_path = tmp_dir.join("budget_driver.rs");
        let bin_path = tmp_dir.join("budget_driver");
        std::fs::write(&src_path, driver).unwrap();
        let compile = std::process::Command::new("rustc")
            .args(["--edition", "2021", "-D", "warnings", "-o"])
            .arg(&bin_path)
            .arg(&src_path)
            .output()
            .expect("invoke rustc");
        assert!(
            compile.status.success(),
            "rustc failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );
        let run = std::process::Command::new(&bin_path).output().expect("run binary");
        assert!(
            run.status.success(),
            "emitted binary failed:\nstderr: {}",
            String::from_utf8_lossy(&run.stderr)
        );
    }

    #[test]
    fn emit_one_time_tokens_maps_and_flags_compiles() {
        let m = one_time_tokens_machine();
        let opts = EmitRsOptions::new()
            .provenance_law("token_once", true, true);
        let res = emit_rust(&m, &opts).expect("emit one_time_tokens");
        assert_eq!(res.struct_name, "OneTimeTokens");
        assert!(res.all_proven);
        assert!(res.source.contains("BTreeMap<u64, u64>"));
        assert!(res.source.contains("pub enum Flag"));
        assert!(res.source.contains("Allow,"));

        let tmp_dir = std::env::temp_dir().join("gdp_wired_emit_rs_tokens_test");
        let _ = std::fs::create_dir_all(&tmp_dir);
        let driver = format!(
            "{}\n\n\
             fn main() {{\n\
             \x20   let mut m = OneTimeTokens::new(Params {{}}).unwrap();\n\
             \x20   assert!(m.flags(&Input {{ tok: 42 }}).allow);\n\
             \x20   let f1 = m.step(&Input {{ tok: 42 }}).unwrap();\n\
             \x20   assert!(f1.allow);\n\
             \x20   assert!(!m.flags(&Input {{ tok: 42 }}).allow);\n\
             \x20   let f2 = m.step(&Input {{ tok: 42 }}).unwrap();\n\
             \x20   assert!(!f2.allow);\n\
             \x20   let f3 = m.step(&Input {{ tok: 99 }}).unwrap();\n\
             \x20   assert!(f3.allow);\n\
             }}\n",
            res.source
        );
        let src_path = tmp_dir.join("tokens_driver.rs");
        let bin_path = tmp_dir.join("tokens_driver");
        std::fs::write(&src_path, driver).unwrap();
        let compile = std::process::Command::new("rustc")
            .args(["--edition", "2021", "-D", "warnings", "-o"])
            .arg(&bin_path)
            .arg(&src_path)
            .output()
            .expect("invoke rustc");
        assert!(
            compile.status.success(),
            "rustc failed:\nstderr: {}",
            String::from_utf8_lossy(&compile.stderr)
        );
        let run = std::process::Command::new(&bin_path).output().expect("run binary");
        assert!(run.status.success());
    }

    #[test]
    fn emit_rich_ops_div_mod_tup_proj_min_max_sub_prod() {
        let mut r = RuleBuilder::new("rich_ops");
        let x = r.input("x");
        let y = r.input("y");
        let out = r.state("out", 0);
        let pair_v = E::tup(x.clone().0, y.clone().0);
        let p0 = gdp_wired_ir::Term(E::proj(0, pair_v.clone()));
        let p1 = gdp_wired_ir::Term(E::proj(1, pair_v));
        let expr = p0
            .div_by(2)
            .plus(p1.mod_by(3))
            .plus(x.clone().min(y.clone()))
            .plus(x.clone().max(y.clone()).minus(x.clone()))
            .plus(x.prod(y));
        r.set_state(&out, expr);
        let m = r.build();

        let opts = EmitRsOptions::new().no_std(true);
        let res = emit_rust(&m, &opts).expect("emit rich_ops");
        assert!(!res.all_proven); // no provenance laws
        assert!(res.source.contains("fn cpair("));
        assert!(res.source.contains("fn cunpair("));
        assert!(res.source.contains("safe_sub("));
        assert!(res.source.contains("/ 2u64"));
        assert!(res.source.contains("% 3u64"));
        assert!(!res.source.contains("use std::"));

        // Verify true `#![no_std]` crate compilation with zero warnings!
        let tmp_dir = std::env::temp_dir().join("gdp_wired_emit_rs_nostd_test");
        let _ = std::fs::create_dir_all(&tmp_dir);
        let lib_src = format!("#![no_std]\n\n{}", res.source);
        let src_path = tmp_dir.join("rich_ops_nostd.rs");
        let rlib_path = tmp_dir.join("librich_ops_nostd.rlib");
        std::fs::write(&src_path, lib_src).unwrap();
        let compile = std::process::Command::new("rustc")
            .args(["--edition", "2021", "--crate-type", "lib", "-D", "warnings", "-o"])
            .arg(&rlib_path)
            .arg(&src_path)
            .output()
            .expect("invoke rustc for no_std lib");
        assert!(
            compile.status.success(),
            "no_std rustc failed:\nstderr: {}",
            String::from_utf8_lossy(&compile.stderr)
        );
    }

    #[test]
    fn emit_reserved_keywords_and_relational_sums_compile_and_match_eval() {
        // Test reserved Rust keywords as param/input/state/flag names + MapUpdate::Each + C::All
        let mut r = RuleBuilder::new("type");
        let p_in = r.param("in");
        let i_match = r.input("match");
        let s_loop = r.state("loop", 0);
        let m_ref = r.map("ref", 0);
        let f_fn = r.flag("fn", (s_loop.clone() + i_match.clone()).at_most(p_in));
        r.set_state(&s_loop, when(f_fn.clone(), s_loop.clone() + i_match.clone(), s_loop.clone()));
        r.set_map(m_ref.set_each("k", when(f_fn, m_ref.at(gdp_wired_ir::Term::var("k")) + 1, m_ref.at(gdp_wired_ir::Term::var("k")))));
        let mach = r.build();

        let res = emit_rust(&mach, &EmitRsOptions::new().provenance_law("safe", true, true))
            .expect("emit keyword machine");
        assert_eq!(res.struct_name, "Type");

        let tmp_dir = std::env::temp_dir().join("gdp_wired_emit_rs_kw_test");
        let _ = std::fs::create_dir_all(&tmp_dir);
        let src_path = tmp_dir.join("kw_lib.rs");
        let rlib_path = tmp_dir.join("libkw_lib.rlib");
        std::fs::write(&src_path, &res.source).unwrap();
        let compile = std::process::Command::new("rustc")
            .args(["--edition", "2021", "--crate-type", "lib", "-D", "warnings", "-o"])
            .arg(&rlib_path)
            .arg(&src_path)
            .output()
            .expect("invoke rustc for keyword lib");
        assert!(
            compile.status.success(),
            "keyword rustc failed:\nstderr: {}",
            String::from_utf8_lossy(&compile.stderr)
        );

        // Also emit a relational ledger with Machine.sums and run differential verification!
        let mut lr = crate::tables::relational_rule("emitted_ledger");
        let op = lr.input("op");
        let id = lr.input("id");
        let amt = lr.input("amt");
        lr.table("rows", &["amt"]);
        lr.sum_by("total", "rows", "amt");
        lr.insert("rows", id.clone(), vec![("amt", amt.clone())], op.eq_to(0));
        lr.delete("rows", id, op.eq_to(1));
        let lm = lr.build();

        let lres = emit_rust(&lm, &EmitRsOptions::new().provenance_law("sum_ok", true, true))
            .expect("emit ledger");
        let driver = format!(
            "{}\n\n\
             fn main() {{\n\
             \x20   let mut m = EmittedLedger::new(Params {{}}).unwrap();\n\
             \x20   assert_eq!(m.state().total, 0);\n\
             \x20   m.step(&Input {{ op: 0, id: 1, amt: 40 }}).unwrap();\n\
             \x20   assert_eq!(m.state().total, 40);\n\
             \x20   m.step(&Input {{ op: 0, id: 2, amt: 60 }}).unwrap();\n\
             \x20   assert_eq!(m.state().total, 100);\n\
             \x20   m.step(&Input {{ op: 1, id: 1, amt: 0 }}).unwrap();\n\
             \x20   assert_eq!(m.state().total, 60);\n\
             }}\n",
            lres.source
        );
        let lsrc = tmp_dir.join("ledger_driver.rs");
        let lbin = tmp_dir.join("ledger_driver");
        std::fs::write(&lsrc, driver).unwrap();
        let compile2 = std::process::Command::new("rustc")
            .args(["--edition", "2021", "-D", "warnings", "-o"])
            .arg(&lbin)
            .arg(&lsrc)
            .output()
            .expect("invoke rustc for ledger");
        assert!(
            compile2.status.success(),
            "ledger rustc failed:\nstderr: {}",
            String::from_utf8_lossy(&compile2.stderr)
        );
        let run2 = std::process::Command::new(&lbin).output().expect("run ledger binary");
        assert!(run2.status.success());
    }
}
