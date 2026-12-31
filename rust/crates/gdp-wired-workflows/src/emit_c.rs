//! Standalone, allocation-free, UB-free ISO C23 code emitter (`emit_c`) from a `gdp-wired` `Machine`.
//!
//! 1:1 Rust twin of `core/emit-c.ts`. Emitted code has zero external runtime dependencies beyond
//! `<stdbool.h>`, `<stddef.h>`, and `<stdint.h>`, compiles cleanly with `-Wall -Wextra -Werror`
//! under FTLC (`-O3`, `--diff-opt`, `-fsanitize=undefined`), Clang (`-std=c23`), and GCC (`-std=c23`),
//! and includes a fail-closed allocation-free PolicyShield + SHA-256 provenance digest.

use crate::emit_rs::{GDP_WIRED_VERSION, machine_digest};
use gdp_wired_ir::{C, DirectFn, E, FnDef, Law, Machine, MapUpdate, SAFE_MAX};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Options controlling standalone ISO C23 code emission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmitCOptions {
    /// Optional C identifier prefix override (default derived from `machine.name`).
    pub prefix: Option<String>,
    /// Provenance law table: `(law_name, proven, checked)`.
    pub provenance_laws: Vec<(String, bool, bool)>,
    /// Fixed entry capacity per map in allocation-free state structs (default 64).
    pub map_capacity: usize,
    /// Allow emitting when not all laws are proven (generated shield still fails closed).
    pub allow_unproven: bool,
}

impl Default for EmitCOptions {
    fn default() -> Self {
        Self {
            prefix: None,
            provenance_laws: Vec::new(),
            map_capacity: 64,
            allow_unproven: false,
        }
    }
}

impl EmitCOptions {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn prefix(mut self, p: impl Into<String>) -> Self {
        self.prefix = Some(p.into());
        self
    }

    pub fn provenance_law(mut self, name: impl Into<String>, proven: bool, checked: bool) -> Self {
        self.provenance_laws.push((name.into(), proven, checked));
        self
    }

    pub fn map_capacity(mut self, cap: usize) -> Self {
        self.map_capacity = cap.max(1);
        self
    }

    pub fn allow_unproven(mut self, allow: bool) -> Self {
        self.allow_unproven = allow;
        self
    }
}

/// Result of `emit_c` / `emit_c_with_laws`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct EmitCResult {
    pub source: String,
    pub digest: String,
    pub prefix: String,
    pub macro_prefix: String,
    pub all_proven: bool,
}

const C_KEYWORDS: &[&str] = &[
    "alignas", "alignof", "auto", "bool", "break", "case", "char", "const", "constexpr",
    "continue", "default", "do", "double", "else", "enum", "extern", "false", "float",
    "for", "goto", "if", "inline", "int", "long", "nullptr", "register", "restrict",
    "return", "short", "signed", "sizeof", "static", "static_assert", "struct", "switch",
    "thread_local", "true", "typedef", "typeof", "typeof_unqual", "union", "unsigned",
    "void", "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_BitInt", "_Bool",
    "_Complex", "_Decimal128", "_Decimal32", "_Decimal64", "_Generic", "_Imaginary",
    "_Noreturn", "_Static_assert", "_Thread_local", "class", "namespace", "template",
    "new", "delete", "operator", "this", "try", "catch", "throw", "virtual", "public",
    "private", "protected", "using", "friend", "mutable", "explicit", "noexcept",
];

fn sanitize_comment(s: &str) -> String {
    s.replace(['\r', '\n'], " ").replace("*/", "* /")
}

fn to_prefix(raw: &str) -> String {
    let mut out = String::new();
    let chars: Vec<char> = raw.chars().collect();
    for (i, &ch) in chars.iter().enumerate() {
        if ch.is_ascii_alphanumeric() {
            if i > 0
                && ch.is_ascii_uppercase()
                && (chars[i - 1].is_ascii_lowercase() || chars[i - 1].is_ascii_digit())
                && !out.ends_with('_')
                && !out.is_empty()
            {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else if !out.is_empty() && !out.ends_with('_') {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_');
    let mut res = if trimmed.is_empty() {
        "gdp_rule".to_string()
    } else {
        trimmed.to_string()
    };
    if res.chars().next().is_none_or(|c| c.is_ascii_digit()) {
        res.insert_str(0, "gdp_");
    }
    if C_KEYWORDS.contains(&res.as_str()) {
        res.push_str("_rule");
    }
    res
}

fn to_c_ident(raw: &str, used: &mut BTreeSet<String>) -> String {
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
    if C_KEYWORDS.contains(&s.as_str()) {
        s.push_str("_v");
    }
    let base = s.clone();
    let mut idx = 1usize;
    while used.contains(&s) {
        s = format!("{base}_{idx}");
        idx += 1;
    }
    used.insert(s.clone());
    s
}

#[derive(Default)]
struct FeatureScan {
    uses_pairing: bool,
    uses_maps: bool,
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
        C::All { c, .. } => scan_c(c, f),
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
    let mut state: BTreeMap<String, u8> = BTreeMap::new();
    let mut order = Vec::with_capacity(flags.len());
    fn visit(
        name: &str,
        flags: &IndexMap<String, C>,
        state: &mut BTreeMap<String, u8>,
        order: &mut Vec<String>,
    ) -> Result<(), String> {
        match state.get(name).copied().unwrap_or(0) {
            2 => return Ok(()),
            1 => return Err(format!("emit_c: cyclic flag dependency involving `{name}`")),
            _ => {}
        }
        state.insert(name.to_string(), 1);
        let cond = flags
            .get(name)
            .ok_or_else(|| format!("emit_c: unknown flag `{name}`"))?;
        let mut refs = Vec::new();
        collect_flag_refs_c(cond, &mut refs);
        for dep in refs {
            if !flags.contains_key(&dep) {
                return Err(format!("emit_c: flag `{name}` references undefined flag `{dep}`"));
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

struct NameTable {
    prefix: String,
    params: IndexMap<String, String>,
    inputs: IndexMap<String, String>,
    input_maps: IndexMap<String, String>,
    scalars: IndexMap<String, String>,
    maps: IndexMap<String, String>,
    flags: IndexMap<String, String>,
}

struct CEmitter<'a> {
    m: &'a Machine,
    names: &'a NameTable,
    p_expr: &'a str,
    in_expr: Option<&'a str>,
    st_expr: Option<&'a str>,
    flag_expr: Option<&'a str>,
    fail_stmt: &'a str,
    bound: BTreeMap<String, String>,
    lines: Vec<String>,
    tmp_id: usize,
}

impl<'a> CEmitter<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        m: &'a Machine,
        names: &'a NameTable,
        p_expr: &'a str,
        in_expr: Option<&'a str>,
        st_expr: Option<&'a str>,
        flag_expr: Option<&'a str>,
        fail_stmt: &'a str,
        bound: BTreeMap<String, String>,
    ) -> Self {
        Self {
            m,
            names,
            p_expr,
            in_expr,
            st_expr,
            flag_expr,
            fail_stmt,
            bound,
            lines: Vec::new(),
            tmp_id: 0,
        }
    }

    fn fresh(&mut self, tag: &str) -> String {
        let id = self.tmp_id;
        self.tmp_id += 1;
        format!("{tag}_{id}")
    }

    fn emit_e(&mut self, e: &E) -> Result<String, String> {
        let pfx = &self.names.prefix;
        match e {
            E::Var { name } => {
                if let Some(b) = self.bound.get(name) {
                    return Ok(b.clone());
                }
                if let Some(id) = self.names.params.get(name) {
                    return Ok(format!("{}->{id}", self.p_expr));
                }
                if let Some(ib) = self.in_expr {
                    if let Some(id) = self.names.inputs.get(name) {
                        return Ok(format!("{ib}->{id}"));
                    }
                }
                if let Some(sb) = self.st_expr {
                    if let Some(id) = self.names.scalars.get(name) {
                        return Ok(format!("{sb}->{id}"));
                    }
                }
                Err(format!("emit_c: unbound variable `{name}`"))
            }
            E::Const { value } => {
                if *value > SAFE_MAX as u64 {
                    return Err(format!("emit_c: constant {value} exceeds SAFE_MAX"));
                }
                Ok(format!("{value}ULL"))
            }
            E::Add { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                let t = self.fresh("add");
                self.lines.push(format!(
                    "uint64_t {t} = 0; if (!{pfx}_safe_add({ea}, {eb}, &{t})) {{ {} }}",
                    self.fail_stmt
                ));
                Ok(t)
            }
            E::Sub { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("{pfx}_sat_sub({ea}, {eb})"))
            }
            E::Mul { k, a } => {
                if *k > SAFE_MAX as u64 {
                    return Err(format!("emit_c: multiplier {k} exceeds SAFE_MAX"));
                }
                let ea = self.emit_e(a)?;
                let t = self.fresh("mul");
                self.lines.push(format!(
                    "uint64_t {t} = 0; if (!{pfx}_safe_mul({k}ULL, {ea}, &{t})) {{ {} }}",
                    self.fail_stmt
                ));
                Ok(t)
            }
            E::Prod { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                let t = self.fresh("prod");
                self.lines.push(format!(
                    "uint64_t {t} = 0; if (!{pfx}_safe_mul({ea}, {eb}, &{t})) {{ {} }}",
                    self.fail_stmt
                ));
                Ok(t)
            }
            E::Min { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("{pfx}_min_u64({ea}, {eb})"))
            }
            E::Max { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                Ok(format!("{pfx}_max_u64({ea}, {eb})"))
            }
            E::If { c, then, els } => {
                let ec = self.emit_c(c)?;
                let t = self.fresh("ite");
                self.lines.push(format!("uint64_t {t} = 0;"));
                let mut te = CEmitter::new(
                    self.m,
                    self.names,
                    self.p_expr,
                    self.in_expr,
                    self.st_expr,
                    self.flag_expr,
                    self.fail_stmt,
                    self.bound.clone(),
                );
                let tv = te.emit_e(then)?;
                let mut ee = CEmitter::new(
                    self.m,
                    self.names,
                    self.p_expr,
                    self.in_expr,
                    self.st_expr,
                    self.flag_expr,
                    self.fail_stmt,
                    self.bound.clone(),
                );
                let ev = ee.emit_e(els)?;
                self.lines.push(format!("if ({ec}) {{"));
                for l in te.lines {
                    self.lines.push(format!("  {l}"));
                }
                self.lines.push(format!("  {t} = {tv};"));
                self.lines.push("} else {".to_string());
                for l in ee.lines {
                    self.lines.push(format!("  {l}"));
                }
                self.lines.push(format!("  {t} = {ev};"));
                self.lines.push("}".to_string());
                Ok(t)
            }
            E::Tup { a, b } => {
                let ea = self.emit_e(a)?;
                let eb = self.emit_e(b)?;
                let t = self.fresh("tup");
                self.lines.push(format!(
                    "uint64_t {t} = 0; if (!{pfx}_cpair({ea}, {eb}, &{t})) {{ {} }}",
                    self.fail_stmt
                ));
                Ok(t)
            }
            E::Proj { k, a } => {
                let ea = self.emit_e(a)?;
                if *k == 0 {
                    Ok(format!("{pfx}_cunpair0({ea})"))
                } else {
                    Ok(format!("{pfx}_cunpair1({ea})"))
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
                            return Ok(format!("(({ek}) / {d}ULL)"));
                        }
                    }
                }
                if let Some(rest) = map.strip_prefix("mod$") {
                    if let Ok(d) = rest.parse::<u64>() {
                        if d >= 1 {
                            return Ok(format!("(({ek}) % {d}ULL)"));
                        }
                    }
                }
                if let Some(sb) = self.st_expr {
                    if let Some(mf) = self.names.maps.get(map) {
                        return Ok(format!("{pfx}_map_get(&{sb}->{mf}, {ek})"));
                    }
                }
                if let Some(ib) = self.in_expr {
                    if let Some(imf) = self.names.input_maps.get(map) {
                        return Ok(format!("{pfx}_map_get(&{ib}->{imf}, {ek})"));
                    }
                }
                Err(format!("emit_c: unknown map or function `{map}`"))
            }
        }
    }

    fn emit_fn_call(&self, name: &str, fdef: &FnDef, key_expr: &str) -> Result<String, String> {
        if let Some(direct) = &fdef.direct {
            match direct.as_ref() {
                DirectFn::Div { divisor } if *divisor >= 1 => {
                    return Ok(format!("(({key_expr}) / {divisor}ULL)"));
                }
                DirectFn::Mod { divisor } if *divisor >= 1 => {
                    return Ok(format!("(({key_expr}) % {divisor}ULL)"));
                }
                DirectFn::Const { value } => {
                    return Ok(format!("{value}ULL"));
                }
                _ => {}
            }
        }
        if let Some(rest) = name.strip_prefix("div$") {
            if let Ok(d) = rest.parse::<u64>() {
                if d >= 1 {
                    return Ok(format!("(({key_expr}) / {d}ULL)"));
                }
            }
        }
        if let Some(rest) = name.strip_prefix("mod$") {
            if let Ok(d) = rest.parse::<u64>() {
                if d >= 1 {
                    return Ok(format!("(({key_expr}) % {d}ULL)"));
                }
            }
        }
        Err(format!(
            "emit_c: external/recursive function `{name}` is not supported in allocation-free C23 emit"
        ))
    }

    fn emit_c(&mut self, c: &C) -> Result<String, String> {
        match c {
            C::Lt { a, b } => Ok(format!("(({}) < ({}))", self.emit_e(a)?, self.emit_e(b)?)),
            C::Le { a, b } => Ok(format!("(({}) <= ({}))", self.emit_e(a)?, self.emit_e(b)?)),
            C::Eq { a, b } => Ok(format!("(({}) == ({}))", self.emit_e(a)?, self.emit_e(b)?)),
            C::Not { x } => Ok(format!("!({})", self.emit_c(x)?)),
            C::And { xs } => {
                if xs.is_empty() {
                    return Ok("true".to_string());
                }
                let v = self.fresh("and");
                self.lines.push(format!("bool {v} = true;"));
                for sub in xs {
                    let mut em = CEmitter::new(
                        self.m,
                        self.names,
                        self.p_expr,
                        self.in_expr,
                        self.st_expr,
                        self.flag_expr,
                        self.fail_stmt,
                        self.bound.clone(),
                    );
                    let cond = em.emit_c(sub)?;
                    self.lines.push(format!("if ({v}) {{"));
                    for l in em.lines {
                        self.lines.push(format!("  {l}"));
                    }
                    self.lines.push(format!("  {v} = {cond};"));
                    self.lines.push("}".to_string());
                }
                Ok(v)
            }
            C::Or { xs } => {
                if xs.is_empty() {
                    return Ok("false".to_string());
                }
                let v = self.fresh("or");
                self.lines.push(format!("bool {v} = false;"));
                for sub in xs {
                    let mut em = CEmitter::new(
                        self.m,
                        self.names,
                        self.p_expr,
                        self.in_expr,
                        self.st_expr,
                        self.flag_expr,
                        self.fail_stmt,
                        self.bound.clone(),
                    );
                    let cond = em.emit_c(sub)?;
                    self.lines.push(format!("if (!{v}) {{"));
                    for l in em.lines {
                        self.lines.push(format!("  {l}"));
                    }
                    self.lines.push(format!("  {v} = {cond};"));
                    self.lines.push("}".to_string());
                }
                Ok(v)
            }
            C::Flag { name } => {
                let fid = self
                    .names
                    .flags
                    .get(name)
                    .ok_or_else(|| format!("emit_c: unknown flag `{name}`"))?;
                let fb = self
                    .flag_expr
                    .ok_or_else(|| format!("emit_c: flag `{name}` unavailable here"))?;
                Ok(format!("{fb}.{fid}"))
            }
            C::All { .. } => Err("emit_c: quantified `all` is not supported".to_string()),
        }
    }
}

/// Emit standalone ISO C23 code for `machine` without embedded `check_laws` predicates.
pub fn emit_c(machine: &Machine, opts: &EmitCOptions) -> Result<EmitCResult, String> {
    emit_c_with_laws(machine, &[], opts)
}

/// Emit standalone, allocation-free ISO C23 code for `machine` and optional `laws`.
pub fn emit_c_with_laws(
    machine: &Machine,
    laws: &[Law],
    opts: &EmitCOptions,
) -> Result<EmitCResult, String> {
    if machine.history.is_some() {
        return Err("emit_c: history-log machines are not supported".to_string());
    }
    if machine.counts.as_ref().is_some_and(|c| !c.is_empty()) {
        return Err("emit_c: counted machines are not supported".to_string());
    }
    if machine.leasts.as_ref().is_some_and(|l| !l.is_empty()) {
        return Err("emit_c: least-query machines are not supported".to_string());
    }

    let prefix = to_prefix(opts.prefix.as_deref().unwrap_or(&machine.name));
    let macro_prefix = prefix.to_ascii_uppercase();
    let digest = machine_digest(machine);
    let map_cap = opts.map_capacity.max(1);
    let all_proven = !opts.provenance_laws.is_empty()
        && opts.provenance_laws.iter().all(|(_, p, c)| *p && *c);

    if !all_proven && !opts.allow_unproven && !opts.provenance_laws.is_empty() {
        return Err(format!(
            "emit_c: refusing to emit unproven machine `{}` (set allow_unproven or prove all laws)",
            machine.name
        ));
    }

    let mut used_p = BTreeSet::new();
    let mut used_in = BTreeSet::new();
    let mut used_st = BTreeSet::new();
    let mut used_fl = BTreeSet::new();
    let mut names = NameTable {
        prefix: prefix.clone(),
        params: IndexMap::new(),
        inputs: IndexMap::new(),
        input_maps: IndexMap::new(),
        scalars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: IndexMap::new(),
    };
    for p in &machine.params {
        names.params.insert(p.clone(), to_c_ident(p, &mut used_p));
    }
    for inp in &machine.inputs {
        names.inputs.insert(inp.clone(), to_c_ident(inp, &mut used_in));
    }
    if let Some(ims) = &machine.input_maps {
        for im in ims {
            names.input_maps.insert(im.clone(), to_c_ident(im, &mut used_in));
        }
    }
    for s in machine.state.keys() {
        names.scalars.insert(s.clone(), to_c_ident(s, &mut used_st));
    }
    if let Some(mps) = &machine.maps {
        for mp in mps.keys() {
            names.maps.insert(mp.clone(), to_c_ident(mp, &mut used_st));
        }
    }
    let empty_flags = IndexMap::new();
    let flag_map = machine.step.flags.as_ref().unwrap_or(&empty_flags);
    let flag_order = topo_sort_flags(flag_map)?;
    for f in &flag_order {
        names.flags.insert(f.clone(), to_c_ident(f, &mut used_fl));
    }

    let mut scan = FeatureScan {
        uses_pairing: false,
        uses_maps: !names.maps.is_empty() || !names.input_maps.is_empty(),
    };
    for e in machine.state.values() {
        scan_e(e, &mut scan);
    }
    for c in flag_map.values() {
        scan_c(c, &mut scan);
    }
    if let Some(st) = &machine.step.state {
        for e in st.values() {
            scan_e(e, &mut scan);
        }
    }
    if let Some(ms) = &machine.step.maps {
        for w in ms.values() {
            match w {
                MapUpdate::Each { value, .. } => scan_e(value, &mut scan),
                MapUpdate::Point { key, value } => {
                    scan_e(key, &mut scan);
                    scan_e(value, &mut scan);
                }
            }
        }
    }
    if let Some(pre) = &machine.pre {
        scan_c(pre, &mut scan);
    }
    if let Some(ass) = &machine.assume {
        scan_c(ass, &mut scan);
    }
    for l in laws {
        scan_c(&l.holds, &mut scan);
    }

    let mut out: Vec<String> = Vec::new();
    let guard = format!("GDP_EMIT_{macro_prefix}_H");
    out.push("/*".to_string());
    out.push(format!(" * Generated by gdp-wired {GDP_WIRED_VERSION} (emit_c.rs)"));
    out.push(format!(" * Rule:     {}", sanitize_comment(&machine.name)));
    out.push(format!(" * Digest:   {digest}"));
    out.push(format!(
        " * Laws:     {}",
        if all_proven { "ALL PROVEN & KERNEL-CHECKED" } else { "UNPROVEN / PARTIAL" }
    ));
    for (lname, proven, checked) in &opts.provenance_laws {
        let tag = if *proven && *checked { "PROVEN" } else { "UNPROVEN" };
        out.push(format!(" *   - [{tag}] {}", sanitize_comment(lname)));
    }
    out.push(" * Arith:    exact unsigned naturals in [0, 2^53 - 1], saturating sub, zero heap allocation".to_string());
    out.push(" */".to_string());
    out.push(format!("#ifndef {guard}"));
    out.push(format!("#define {guard}"));
    out.push(String::new());
    out.push("#include <stdbool.h>".to_string());
    out.push("#include <stddef.h>".to_string());
    out.push("#include <stdint.h>".to_string());
    out.push(String::new());
    out.push("#ifdef __cplusplus".to_string());
    out.push("extern \"C\" {".to_string());
    out.push("#endif".to_string());
    out.push(String::new());
    out.push(format!("#define {macro_prefix}_SAFE_MAX ((uint64_t)9007199254740991ULL)"));
    out.push(format!("static const char {macro_prefix}_DIGEST[] = \"{digest}\";"));
    out.push(format!(
        "static const bool {macro_prefix}_ALL_PROVEN = {};",
        if all_proven { "true" } else { "false" }
    ));
    out.push(String::new());

    out.push(format!("static inline bool {prefix}_safe_add(uint64_t a, uint64_t b, uint64_t *out) {{"));
    out.push(format!("  if (a > {macro_prefix}_SAFE_MAX || b > {macro_prefix}_SAFE_MAX) return false;"));
    out.push(format!("  if (a > {macro_prefix}_SAFE_MAX - b) return false;"));
    out.push("  *out = a + b; return true;".to_string());
    out.push("}".to_string());
    out.push(format!("static inline uint64_t {prefix}_sat_sub(uint64_t a, uint64_t b) {{ return a >= b ? (a - b) : 0ULL; }}"));
    out.push(format!("static inline bool {prefix}_safe_mul(uint64_t a, uint64_t b, uint64_t *out) {{"));
    out.push(format!("  if (a > {macro_prefix}_SAFE_MAX || b > {macro_prefix}_SAFE_MAX) return false;"));
    out.push("  if (a == 0ULL || b == 0ULL) { *out = 0ULL; return true; }".to_string());
    out.push(format!("  if (a > {macro_prefix}_SAFE_MAX / b) return false;"));
    out.push("  *out = a * b; return true;".to_string());
    out.push("}".to_string());
    out.push(format!("static inline uint64_t {prefix}_min_u64(uint64_t a, uint64_t b) {{ return a < b ? a : b; }}"));
    out.push(format!("static inline uint64_t {prefix}_max_u64(uint64_t a, uint64_t b) {{ return a > b ? a : b; }}"));
    out.push(String::new());

    if scan.uses_pairing {
        out.push(format!("static inline bool {prefix}_tri(uint64_t s, uint64_t *out) {{"));
        out.push(format!("  uint64_t s1 = 0; if (!{prefix}_safe_add(s, 1ULL, &s1)) return false;"));
        out.push("  uint64_t half = (s % 2ULL == 0ULL) ? (s / 2ULL) : s;".to_string());
        out.push("  uint64_t other = (s % 2ULL == 0ULL) ? s1 : (s1 / 2ULL);".to_string());
        out.push(format!("  return {prefix}_safe_mul(half, other, out);"));
        out.push("}".to_string());
        out.push(format!("static inline bool {prefix}_cpair(uint64_t a, uint64_t b, uint64_t *out) {{"));
        out.push(format!("  uint64_t s = 0, t = 0; if (!{prefix}_safe_add(a, b, &s)) return false;"));
        out.push(format!("  if (!{prefix}_tri(s, &t)) return false; return {prefix}_safe_add(t, b, out);"));
        out.push("}".to_string());
        out.push(format!("static inline uint64_t {prefix}_isqrt_u64(uint64_t x) {{"));
        out.push("  uint64_t lo = 0, hi = 134217728ULL;".to_string());
        out.push("  while (lo < hi) { uint64_t mid = lo + (hi - lo + 1ULL) / 2ULL; if (mid <= x / (mid ? mid : 1ULL)) lo = mid; else hi = mid - 1ULL; }".to_string());
        out.push("  return lo;".to_string());
        out.push("}".to_string());
        out.push(format!("static inline void {prefix}_cunpair(uint64_t z, uint64_t *a, uint64_t *b) {{"));
        out.push(format!("  uint64_t s = ({prefix}_isqrt_u64(8ULL * z + 1ULL) - 1ULL) / 2ULL, t = 0;"));
        out.push(format!("  while (s > 0 && {prefix}_tri(s, &t) && t > z) s--;"));
        out.push(format!("  while ({prefix}_tri(s + 1ULL, &t) && t <= z) s++;"));
        out.push(format!("  {prefix}_tri(s, &t); *b = z - t; *a = s - *b;"));
        out.push("}".to_string());
        out.push(format!("static inline uint64_t {prefix}_cunpair0(uint64_t z) {{ uint64_t a = 0, b = 0; {prefix}_cunpair(z, &a, &b); return a; }}"));
        out.push(format!("static inline uint64_t {prefix}_cunpair1(uint64_t z) {{ uint64_t a = 0, b = 0; {prefix}_cunpair(z, &a, &b); return b; }}"));
        out.push(String::new());
    }

    if scan.uses_maps {
        out.push(format!("#define {macro_prefix}_MAP_CAP {map_cap}u"));
        out.push(format!("typedef struct {prefix}_map {{ uint64_t keys[{macro_prefix}_MAP_CAP]; uint64_t vals[{macro_prefix}_MAP_CAP]; size_t len; uint64_t def; }} {prefix}_map_t;"));
        out.push(format!("static inline uint64_t {prefix}_map_get(const {prefix}_map_t *mp, uint64_t key) {{"));
        out.push("  for (size_t i = 0; i < mp->len; i++) if (mp->keys[i] == key) return mp->vals[i];".to_string());
        out.push("  return mp->def;".to_string());
        out.push("}".to_string());
        out.push(format!("static inline bool {prefix}_map_set({prefix}_map_t *mp, uint64_t key, uint64_t val) {{"));
        out.push("  for (size_t i = 0; i < mp->len; i++) if (mp->keys[i] == key) { mp->vals[i] = val; return true; }".to_string());
        out.push(format!("  if (mp->len >= {macro_prefix}_MAP_CAP) return false;"));
        out.push("  mp->keys[mp->len] = key; mp->vals[mp->len] = val; mp->len++; return true;".to_string());
        out.push("}".to_string());
        out.push(String::new());
    }

    out.push(format!("typedef struct {prefix}_params {{"));
    if names.params.is_empty() {
        out.push("  uint8_t _unused;".to_string());
    } else {
        for cid in names.params.values() {
            out.push(format!("  uint64_t {cid};"));
        }
    }
    out.push(format!("}} {prefix}_params_t;"));

    out.push(format!("typedef struct {prefix}_input {{"));
    if names.inputs.is_empty() && names.input_maps.is_empty() {
        out.push("  uint8_t _unused;".to_string());
    } else {
        for cid in names.inputs.values() {
            out.push(format!("  uint64_t {cid};"));
        }
        for cid in names.input_maps.values() {
            out.push(format!("  {prefix}_map_t {cid};"));
        }
    }
    out.push(format!("}} {prefix}_input_t;"));

    out.push(format!("typedef struct {prefix}_state {{"));
    if names.scalars.is_empty() && names.maps.is_empty() {
        out.push("  uint8_t _unused;".to_string());
    } else {
        for cid in names.scalars.values() {
            out.push(format!("  uint64_t {cid};"));
        }
        for cid in names.maps.values() {
            out.push(format!("  {prefix}_map_t {cid};"));
        }
    }
    out.push(format!("}} {prefix}_state_t;"));

    out.push(format!("typedef enum {prefix}_flag_id {{"));
    if flag_order.is_empty() {
        out.push(format!("  {macro_prefix}_FLAG_NONE = 0"));
    } else {
        for (i, raw) in flag_order.iter().enumerate() {
            let fid = names.flags[raw].to_ascii_uppercase();
            let comma = if i + 1 < flag_order.len() { "," } else { "" };
            out.push(format!("  {macro_prefix}_FLAG_{fid} = {i}{comma}"));
        }
    }
    out.push(format!("}} {prefix}_flag_id_t;"));

    out.push(format!("typedef struct {prefix}_flags {{"));
    if flag_order.is_empty() {
        out.push("  uint8_t _unused;".to_string());
    } else {
        for raw in &flag_order {
            out.push(format!("  bool {};", names.flags[raw]));
        }
    }
    out.push(format!("}} {prefix}_flags_t;"));

    out.push(format!("typedef struct {prefix}_step_result {{ {prefix}_state_t state; {prefix}_flags_t flags; bool ok; }} {prefix}_step_result_t;"));
    out.push(String::new());

    /* pre */
    out.push(format!("static inline bool {prefix}_pre(const {prefix}_params_t *p) {{"));
    out.push("  if (!p) return false;".to_string());
    for cid in names.params.values() {
        out.push(format!("  if (p->{cid} > {macro_prefix}_SAFE_MAX) return false;"));
    }
    if let Some(pre) = &machine.pre {
        let mut em = CEmitter::new(machine, &names, "p", None, None, None, "return false;", BTreeMap::new());
        let cond = em.emit_c(pre)?;
        for l in em.lines {
            out.push(format!("  {l}"));
        }
        out.push(format!("  return {cond};"));
    } else {
        out.push("  return true;".to_string());
    }
    out.push("}".to_string());

    /* init */
    out.push(format!("static inline bool {prefix}_init(const {prefix}_params_t *p, {prefix}_state_t *out_st) {{"));
    out.push(format!("  if (!p || !out_st || !{prefix}_pre(p)) return false;"));
    out.push(format!("  {prefix}_state_t st = {{0}};"));
    for (raw, expr) in &machine.state {
        let cid = &names.scalars[raw];
        let mut em = CEmitter::new(machine, &names, "p", None, None, None, "return false;", BTreeMap::new());
        let val = em.emit_e(expr)?;
        for l in em.lines {
            out.push(format!("  {l}"));
        }
        out.push(format!("  if ({val} > {macro_prefix}_SAFE_MAX) return false;"));
        out.push(format!("  st.{cid} = {val};"));
    }
    if let Some(mps) = &machine.maps {
        for (raw, def_val) in mps {
            let cid = &names.maps[raw];
            out.push(format!("  st.{cid}.len = 0; st.{cid}.def = {def_val}ULL;"));
        }
    }
    out.push("  *out_st = st; return true;".to_string());
    out.push("}".to_string());

    /* eval_flags */
    out.push(format!("static inline bool {prefix}_eval_flags(const {prefix}_params_t *p, const {prefix}_state_t *st, const {prefix}_input_t *in, {prefix}_flags_t *out_fl) {{"));
    out.push("  if (!p || !st || !in || !out_fl) return false;".to_string());
    out.push(format!("  {prefix}_flags_t fl = {{0}};"));
    for raw in &flag_order {
        let fid = &names.flags[raw];
        let mut em = CEmitter::new(machine, &names, "p", Some("in"), Some("st"), Some("fl"), "return false;", BTreeMap::new());
        let cond = em.emit_c(&flag_map[raw])?;
        for l in em.lines {
            out.push(format!("  {l}"));
        }
        out.push(format!("  fl.{fid} = {cond};"));
    }
    out.push("  *out_fl = fl; return true;".to_string());
    out.push("}".to_string());

    /* assume */
    out.push(format!("static inline bool {prefix}_assume(const {prefix}_params_t *p, const {prefix}_state_t *st, const {prefix}_input_t *in) {{"));
    out.push(format!("  if (!p || !st || !in || !{prefix}_pre(p)) return false;"));
    for cid in names.inputs.values() {
        out.push(format!("  if (in->{cid} > {macro_prefix}_SAFE_MAX) return false;"));
    }
    if let Some(ass) = &machine.assume {
        out.push(format!("  {prefix}_flags_t fl = {{0}}; if (!{prefix}_eval_flags(p, st, in, &fl)) return false; (void)fl;"));
        let mut em = CEmitter::new(machine, &names, "p", Some("in"), Some("st"), Some("fl"), "return false;", BTreeMap::new());
        let cond = em.emit_c(ass)?;
        for l in em.lines {
            out.push(format!("  {l}"));
        }
        out.push(format!("  return {cond};"));
    } else {
        out.push("  return true;".to_string());
    }
    out.push("}".to_string());

    /* step */
    out.push(format!("static inline {prefix}_step_result_t {prefix}_step(const {prefix}_params_t *p, const {prefix}_state_t *st, const {prefix}_input_t *in) {{"));
    out.push(format!("  {prefix}_step_result_t res = {{0}};"));
    out.push(format!("  if (!p || !st || !in || !{prefix}_assume(p, st, in)) return res;"));
    out.push(format!("  {prefix}_flags_t fl = {{0}}; if (!{prefix}_eval_flags(p, st, in, &fl)) return res;"));
    out.push(format!("  {prefix}_state_t next = *st;"));
    if let Some(st_updates) = &machine.step.state {
        for (raw, expr) in st_updates {
            if let Some(cid) = names.scalars.get(raw) {
                let mut em = CEmitter::new(machine, &names, "p", Some("in"), Some("st"), Some("fl"), "return res;", BTreeMap::new());
                let val = em.emit_e(expr)?;
                for l in em.lines {
                    out.push(format!("  {l}"));
                }
                out.push(format!("  if ({val} > {macro_prefix}_SAFE_MAX) return res;"));
                out.push(format!("  next.{cid} = {val};"));
            }
        }
    }
    if let Some(mp_updates) = &machine.step.maps {
        for (raw, w) in mp_updates {
            if let Some(mf) = names.maps.get(raw) {
                match w {
                    MapUpdate::Each { each, value } => {
                        out.push(format!("  for (size_t mi = 0; mi < st->{mf}.len; mi++) {{"));
                        out.push(format!("    uint64_t each_k = st->{mf}.keys[mi];"));
                        let mut b = BTreeMap::new();
                        b.insert(each.clone(), "each_k".to_string());
                        let mut em = CEmitter::new(machine, &names, "p", Some("in"), Some("st"), Some("fl"), "return res;", b);
                        let val = em.emit_e(value)?;
                        for l in em.lines {
                            out.push(format!("    {l}"));
                        }
                        out.push(format!("    if (!{prefix}_map_set(&next.{mf}, each_k, {val})) return res;"));
                        out.push("  }".to_string());
                        let mut bd = BTreeMap::new();
                        bd.insert(each.clone(), format!("{macro_prefix}_SAFE_MAX"));
                        let mut emd = CEmitter::new(machine, &names, "p", Some("in"), Some("st"), Some("fl"), "return res;", bd);
                        let dv = emd.emit_e(value)?;
                        for l in emd.lines {
                            out.push(format!("  {l}"));
                        }
                        out.push(format!("  next.{mf}.def = {dv};"));
                    }
                    MapUpdate::Point { key, value } => {
                        let mut emk = CEmitter::new(machine, &names, "p", Some("in"), Some("st"), Some("fl"), "return res;", BTreeMap::new());
                        let kv = emk.emit_e(key)?;
                        for l in emk.lines {
                            out.push(format!("  {l}"));
                        }
                        let mut emv = CEmitter::new(machine, &names, "p", Some("in"), Some("st"), Some("fl"), "return res;", BTreeMap::new());
                        let vv = emv.emit_e(value)?;
                        for l in emv.lines {
                            out.push(format!("  {l}"));
                        }
                        out.push(format!("  if ({kv} > {macro_prefix}_SAFE_MAX || {vv} > {macro_prefix}_SAFE_MAX) return res;"));
                        out.push(format!("  if (!{prefix}_map_set(&next.{mf}, {kv}, {vv})) return res;"));
                    }
                }
            }
        }
    }
    out.push("  res.ok = true; res.state = next; res.flags = fl; return res;".to_string());
    out.push("}".to_string());

    /* check_laws */
    out.push(format!("static inline bool {prefix}_check_laws(const {prefix}_params_t *p, const {prefix}_state_t *st) {{"));
    out.push("  if (!p || !st) return false; (void)p; (void)st;".to_string());
    for law in laws {
        if let Some(forall) = &law.forall {
            let mut b0 = BTreeMap::new();
            b0.insert(forall.clone(), format!("{macro_prefix}_SAFE_MAX"));
            let mut em0 = CEmitter::new(machine, &names, "p", None, Some("st"), None, "return false;", b0);
            let c0 = em0.emit_c(&law.holds)?;
            out.push("  {".to_string());
            for l in em0.lines {
                out.push(format!("    {l}"));
            }
            out.push(format!("    if (!({c0})) return false;"));
            out.push("  }".to_string());
            for mf in names.maps.values() {
                out.push(format!("  for (size_t li = 0; li < st->{mf}.len; li++) {{"));
                out.push(format!("    uint64_t law_k = st->{mf}.keys[li];"));
                let mut bk = BTreeMap::new();
                bk.insert(forall.clone(), "law_k".to_string());
                let mut emk = CEmitter::new(machine, &names, "p", None, Some("st"), None, "return false;", bk);
                let ck = emk.emit_c(&law.holds)?;
                for l in emk.lines {
                    out.push(format!("    {l}"));
                }
                out.push(format!("    if (!({ck})) return false;"));
                out.push("  }".to_string());
            }
        } else {
            let mut em = CEmitter::new(machine, &names, "p", None, Some("st"), None, "return false;", BTreeMap::new());
            let cond = em.emit_c(&law.holds)?;
            out.push("  {".to_string());
            for l in em.lines {
                out.push(format!("    {l}"));
            }
            out.push(format!("    if (!({cond})) return false;"));
            out.push("  }".to_string());
        }
    }
    out.push("  return true;".to_string());
    out.push("}".to_string());

    /* Fail-closed allocation-free PolicyShield */
    out.push(format!("typedef struct {prefix}_policy_shield {{ {prefix}_params_t params; {prefix}_state_t state; uint64_t step_count; bool proven; bool initialized; }} {prefix}_policy_shield_t;"));
    out.push(format!("static inline bool {prefix}_shield_init({prefix}_policy_shield_t *sh, const {prefix}_params_t *p) {{"));
    out.push(format!("  if (!sh || !p) return false; *sh = ({prefix}_policy_shield_t){{0}};"));
    out.push(format!("  if (!{macro_prefix}_ALL_PROVEN || !{prefix}_init(p, &sh->state)) return false;"));
    out.push("  sh->params = *p; sh->proven = true; sh->initialized = true; return true;".to_string());
    out.push("}".to_string());
    out.push(format!("static inline bool {prefix}_shield_flag_of(const {prefix}_flags_t *fl, {prefix}_flag_id_t flag_id) {{"));
    out.push("  (void)fl; switch (flag_id) {".to_string());
    for raw in &flag_order {
        let fid = &names.flags[raw];
        out.push(format!("    case {macro_prefix}_FLAG_{}: return fl->{fid};", fid.to_ascii_uppercase()));
    }
    out.push("    default: return false;".to_string());
    out.push("  }".to_string());
    out.push("}".to_string());
    out.push(format!("static inline bool {prefix}_shield_check(const {prefix}_policy_shield_t *sh, {prefix}_flag_id_t flag_id, const {prefix}_input_t *in) {{"));
    out.push(format!("  if (!sh || !sh->initialized || !sh->proven || !in || !{prefix}_assume(&sh->params, &sh->state, in)) return false;"));
    out.push(format!("  {prefix}_flags_t fl = {{0}}; if (!{prefix}_eval_flags(&sh->params, &sh->state, in, &fl)) return false;"));
    out.push(format!("  return {prefix}_shield_flag_of(&fl, flag_id);"));
    out.push("}".to_string());
    out.push(format!("static inline bool {prefix}_shield_enforce({prefix}_policy_shield_t *sh, {prefix}_flag_id_t flag_id, const {prefix}_input_t *in, int (*action)(void *), void *ctx, int *out_rc) {{"));
    out.push("  if (out_rc) *out_rc = -1;".to_string());
    out.push("  if (!sh || !sh->initialized || !sh->proven || !in) return false;".to_string());
    out.push(format!("  {prefix}_step_result_t r = {prefix}_step(&sh->params, &sh->state, in);"));
    out.push("  if (!r.ok) return false; sh->state = r.state; sh->step_count++;".to_string());
    out.push(format!("  if (!{prefix}_shield_flag_of(&r.flags, flag_id)) return false;"));
    out.push("  if (action) { int rc = action(ctx); if (out_rc) *out_rc = rc; return rc == 0; }".to_string());
    out.push("  if (out_rc) *out_rc = 0; return true;".to_string());
    out.push("}".to_string());
    out.push(String::new());
    out.push("#ifdef __cplusplus".to_string());
    out.push("}".to_string());
    out.push("#endif".to_string());
    out.push(format!("#endif /* {guard} */"));
    out.push(String::new());

    Ok(EmitCResult {
        source: out.join("\n"),
        digest,
        prefix,
        macro_prefix,
        all_proven,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{StepDef, eval_law, init_state, step_state};
    use gdp_wired_solver::prove_laws;
    use std::process::Command;

    fn budget_machine() -> (Machine, Vec<Law>) {
        let mut state = IndexMap::new();
        state.insert("used".to_string(), E::konst(0));
        let mut flags = IndexMap::new();
        flags.insert(
            "ok".to_string(),
            C::le(E::add(E::var("used"), E::var("amt")), E::var("cap")),
        );
        let mut step_state = IndexMap::new();
        step_state.insert(
            "used".to_string(),
            E::ite(
                C::flag("ok"),
                E::add(E::var("used"), E::var("amt")),
                E::var("used"),
            ),
        );
        let m = Machine {
            name: "budget_guard".to_string(),
            params: vec!["cap".to_string()],
            inputs: vec!["amt".to_string()],
            state,
            maps: None,
            input_maps: None,
            step: StepDef {
                flags: Some(flags),
                state: Some(step_state),
                maps: None,
            },
            pre: None,
            assume: None,
            history: None,
            sums: None,
            counts: None,
            fns: None,
            facts: None,
            leasts: None,
            bigint: None,
            primitive_failure: None,
            relations: None,
        };
        let laws = vec![Law::new(
            "under_cap",
            C::le(E::var("used"), E::var("cap")),
        )];
        (m, laws)
    }

    #[test]
    fn emits_deterministic_c23_with_provenance_and_refuses_unproven() {
        let (m, laws) = budget_machine();
        let v = prove_laws(&m, &laws, &mut gdp_wired_solver::ProveOptions::default());
        assert!(v.proven && v.checked);

        let opts = EmitCOptions::new().provenance_law("under_cap", v.proven, v.checked);
        let res = emit_c_with_laws(&m, &laws, &opts).expect("emit_c should succeed");
        assert!(res.all_proven);
        assert!(res.digest.starts_with("sha256:"));
        assert!(res.source.contains("BUDGET_GUARD_ALL_PROVEN = true"));
        assert!(res.source.contains("budget_guard_step("));
        assert!(res.source.contains("budget_guard_check_laws("));
        assert!(res.source.contains("budget_guard_shield_enforce("));
        assert_eq!(res.source, emit_c_with_laws(&m, &laws, &opts).unwrap().source);

        // Unproven must be refused unless allow_unproven is enabled
        let bad_opts = EmitCOptions::new().provenance_law("under_cap", false, false);
        assert!(emit_c_with_laws(&m, &laws, &bad_opts).is_err());
        let allowed = emit_c_with_laws(&m, &laws, &bad_opts.allow_unproven(true)).unwrap();
        assert!(!allowed.all_proven);
    }

    #[test]
    fn emitted_c23_compiles_and_matches_rust_interpreter() {
        let compiler = ["ftlc", "clang", "gcc"].into_iter().find(|c| {
            Command::new(c)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        });
        let Some(cc) = compiler else { return };

        let (m, laws) = budget_machine();
        let v = prove_laws(&m, &laws, &mut gdp_wired_solver::ProveOptions::default());
        assert!(v.proven && v.checked);
        let opts = EmitCOptions::new().provenance_law("under_cap", v.proven, v.checked);
        let emitted = emit_c_with_laws(&m, &laws, &opts).unwrap();

        let dir = std::env::temp_dir().join(format!("gdp_emit_c_rs_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        std::fs::write(dir.join("budget_guard.h"), &emitted.source).unwrap();

        let amts = [10u64, 25, 40, 30, 5, 15, 100, 0, 10];
        let mut params = std::collections::BTreeMap::new();
        params.insert("cap".to_string(), 60u64);
        let mut st = init_state(&m, &params).unwrap();
        let mut expected = Vec::new();
        for &amt in &amts {
            let req = gdp_wired_ir::Request::from_scalars([("amt", amt)]);
            let (next_st, fl) = step_state(&m, &params, &st, &req).unwrap();
            assert!(eval_law(&laws[0], &params, &next_st, &m).unwrap());
            let ok = fl.get("?ok").copied().unwrap_or(0) != 0;
            st = next_st;
            expected.push(format!("{} {}", if ok { 1 } else { 0 }, st.scalars["used"]));
        }

        let driver = r#"
#include <stdio.h>
#include "budget_guard.h"
int main(void) {
  budget_guard_params_t p = { .cap = 60ULL };
  budget_guard_state_t st;
  if (!budget_guard_init(&p, &st)) return 2;
  const uint64_t amts[] = {10, 25, 40, 30, 5, 15, 100, 0, 10};
  for (size_t i = 0; i < sizeof(amts)/sizeof(amts[0]); i++) {
    budget_guard_input_t in = { .amt = amts[i] };
    budget_guard_step_result_t r = budget_guard_step(&p, &st, &in);
    if (!r.ok) return 3;
    st = r.state;
    if (!budget_guard_check_laws(&p, &st)) return 4;
    printf("%d %llu\n", r.flags.ok ? 1 : 0, (unsigned long long)st.used);
  }
  return 0;
}
"#;
        let driver_path = dir.join("driver.c");
        let bin_path = dir.join("driver");
        std::fs::write(&driver_path, driver).unwrap();

        let mut cmd = Command::new(cc);
        if cc != "ftlc" {
            let supports_c23 = Command::new(cc)
                .args(["-std=c23", "-x", "c", "-fsyntax-only", "/dev/null"])
                .output()
                .is_ok_and(|o| o.status.success());
            cmd.arg(if supports_c23 { "-std=c23" } else { "-std=c2x" });
        }
        let status = cmd
            .args(["-O3", "-Wall", "-Wextra", "-Werror"])
            .arg(format!("-I{}", dir.display()))
            .arg(&driver_path)
            .arg("-o")
            .arg(&bin_path)
            .status()
            .expect("compile emitted C23");
        assert!(status.success(), "{cc} failed to compile emitted C23");

        let run = Command::new(&bin_path).output().expect("run emitted C23");
        assert!(run.status.success());
        let actual: Vec<String> = String::from_utf8_lossy(&run.stdout)
            .lines()
            .map(ToString::to_string)
            .collect();
        assert_eq!(actual, expected);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
