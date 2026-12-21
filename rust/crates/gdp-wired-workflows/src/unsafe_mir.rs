//! Stage-2 Stable `rustc --emit=mir` Safety Verifier with Single-Allocation Raw Pointer
//! Verification (`gdp-wired/unsafe_mir`).
//!
//! Unlike Stage-1 syntax extraction (`unsafe_safety`), Stage-2 invokes the real stable `rustc`
//! frontend (`rustc --crate-type=lib --edition=2021 --emit=mir -o - -`), ensuring full type
//! checking and borrow checking have already succeeded before symbolic verification runs.
//!
//! On the emitted MIR, [`check_mir_text`] performs path-sensitive single-allocation symbolic
//! execution tracking `(alloc_id, offset, alloc_len)` across safe slices/arrays, `as_ptr` /
//! `as_mut_ptr`, `ptr::add` / `ptr::sub`, raw pointer dereferences (`*p`, `ptr::read`,
//! `ptr::write`), `slice::get_unchecked` / `get_unchecked_mut`, `ptr::copy_nonoverlapping`
//! (both bounds AND same-allocation disjointness), and `slice::from_raw_parts` /
//! `from_raw_parts_mut`. Every obligation is emitted as a quantifier-free [`Goal`] and verified
//! by `gdp-wired-kernel` via [`prove_qf_goal`].
//!
//! Unsupported constructs fail closed in [`MirSafetyReport::refusals`]: raw pointer parameters,
//! user `transmute`, inline `asm!`, integer-to-pointer casts, deref/offset/reconstruction on
//! untracked pointers, back-edge loops containing `unsafe`/raw-pointer operations, and CFG path
//! explosion beyond the bounded exploration budget.

use crate::authz::prove_qf_goal;
use crate::unsafe_safety::SiteStatus;
use gdp_wired_ir::{C, E, Goal, Verdict};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::process::{Command, Stdio};

/// Maximum number of acyclic CFG paths explored per MIR function before failing closed.
const MAX_EXPLORED_PATHS: usize = 64;

/// Category of a Stage-2 MIR safety obligation site.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum MirSiteKind {
    /// `slice::get_unchecked` / `get_unchecked_mut`: `idx < slice_len`.
    SliceGetUnchecked,
    /// `ptr::add(n)` / `ptr::sub(n)`: `0 <= offset' <= alloc_len`.
    RawPtrOffsetInBounds,
    /// `*ptr` / `ptr::read` / `ptr::write`: `offset < alloc_len`.
    RawPtrDerefInBounds,
    /// `ptr::copy_nonoverlapping(src, dst, n)`: `src_off + n <= src_len && dst_off + n <= dst_len`.
    CopyNonOverlappingBounds,
    /// `ptr::copy_nonoverlapping(src, dst, n)` when `src.alloc_id == dst.alloc_id`:
    /// `src_off + n <= dst_off || dst_off + n <= src_off`.
    CopyNonOverlappingDisjoint,
    /// `slice::from_raw_parts` / `from_raw_parts_mut`: `offset + len <= alloc_len`.
    SliceFromRawPartsBounds,
    /// Explicit verification of a `rustc`-emitted overflow or division-by-zero `assert`.
    MirAssertNoOverflow,
}

/// A single Stage-2 MIR safety obligation site with its exact `gdp_wired_ir::Goal`.
///
/// Refuting `obligation_goal` in `gdp-wired-kernel` proves the fault is unreachable along the
/// explored MIR path under all inputs satisfying the tracked type domains and branch conditions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirSafetySite {
    pub id: String,
    pub kind: MirSiteKind,
    pub function: String,
    pub block: String,
    pub obligation_goal: Goal,
    pub description: String,
}

/// Verification outcome for a single [`MirSafetySite`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirSiteResult {
    pub site: MirSafetySite,
    pub status: SiteStatus,
    pub verdict: Option<Verdict>,
}

/// Complete Stage-2 MIR verification report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirSafetyReport {
    pub functions_analyzed: Vec<String>,
    pub results: Vec<MirSiteResult>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
    pub compile_errors: Vec<String>,
    pub all_proven: bool,
}

/// Options controlling Stage-2 MIR verification.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirCheckOptions {
    /// When `true`, also emit [`MirSiteKind::MirAssertNoOverflow`] obligations for `rustc`
    /// overflow assertions (`AddWithOverflow` / `SubWithOverflow`). Defaults to `false` because
    /// debug overflow assertions panic rather than causing UB and are assumed non-panicking along
    /// the `success` CFG edge.
    pub check_overflow_asserts: bool,
}

/// Explicit, auditable assumptions of the Stage-2 stable `rustc --emit=mir` safety verifier.
pub fn mir_safety_assumptions() -> Vec<String> {
    vec![
        "Rust source is compiled by stable `rustc --crate-type=lib --edition=2021 --emit=mir`; type checking, lifetime checking, and borrow checking must succeed before MIR verification runs.".into(),
        "Each safe slice/array parameter (`&[T]`, `&mut [T]`, `&[T; N]`, `&mut [T; N]`, `[T; N]`) is modeled with a distinct allocation ID (`alloc_id`); for `copy_nonoverlapping` between pointers with distinct `alloc_id`s, disjointness is guaranteed by `rustc`'s borrow checker (exclusive `&mut` aliasing rule), while same-allocation `copy_nonoverlapping` explicitly proves interval disjointness in `gdp-wired-kernel`.".into(),
        "Pointer provenance and offsets are modeled via single-allocation `(alloc_id, offset, alloc_len)` linear arithmetic in exact non-negative QF_LIA over `gdp-wired-kernel`; cross-allocation pointer arithmetic, raw pointer parameters, integer-to-pointer provenance casts, user `transmute`, inline `asm!`, and loops containing raw-pointer/unsafe ops are refused fail-closed.".into(),
        "Type alignment, value validity, initialization, ZST layout, and `Drop` semantics are relied upon from `rustc`'s type system and auto-inserted debug alignment/null pointer checks rather than re-derived in QF_LIA.".into(),
        "Integer indices and slice lengths are modeled as exact non-negative integers (`>= 0`, with explicit `<= u*::MAX` bounds for `u8`/`u16`/`u32` and `bool <= 1`); `rustc` panic assertions on `SubWithOverflow`/`AddWithOverflow` refine the `success` branch with non-underflow/non-overflow facts.".into(),
    ]
}

/// Invoke stable `rustc --crate-type=lib --edition=2021 --emit=mir -o - -` on `source` via stdin.
///
/// Fails closed on any compilation, type, or borrow-checker error by returning `Err(stderr_lines)`.
pub fn emit_mir_for_rust_source(source: &str) -> Result<String, Vec<String>> {
    let mut child = Command::new("rustc")
        .args([
            "--crate-type=lib",
            "--edition=2021",
            "--emit=mir",
            "-o",
            "-",
            "-",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| vec![format!("failed to invoke rustc: {err}")])?;

    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(source.as_bytes());
    }

    let output = child
        .wait_with_output()
        .map_err(|err| vec![format!("failed waiting for rustc: {err}")])?;

    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let mut lines: Vec<String> = stderr
            .lines()
            .map(str::trim_end)
            .filter(|l| !l.is_empty())
            .map(ToString::to_string)
            .collect();
        if lines.is_empty() {
            lines.push(format!(
                "rustc exited with status {:?} without stderr output",
                output.status.code()
            ));
        }
        Err(lines)
    }
}

// =================================================================================================
// MIR Text Parser
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MirType {
    Slice,
    Array { len: u64 },
    UInt { width: u8 },
    Bool,
    RawPtr,
    SafeRef,
    Tuple,
    Other,
}

#[derive(Clone, Debug)]
struct MirBlock {
    stmts: Vec<String>,
    terminator: String,
}

#[derive(Clone, Debug)]
struct MirFn {
    name: String,
    params: Vec<(usize, String)>,
    local_types: BTreeMap<usize, String>,
    debug_names: BTreeMap<usize, String>,
    blocks: BTreeMap<String, MirBlock>,
    entry_block: Option<String>,
}

/// Update brace depth across a line, ignoring `{` and `}` inside double-quoted string literals.
fn scan_brace_delta(line: &str) -> i32 {
    let mut delta = 0i32;
    let mut chars = line.chars().peekable();
    let mut in_str = false;
    while let Some(c) = chars.next() {
        if in_str {
            if c == '\\' {
                let _ = chars.next();
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '/' if chars.peek() == Some(&'/') => break,
            '{' => delta += 1,
            '}' => delta -= 1,
            _ => {}
        }
    }
    delta
}

/// Split top-level comma-separated items while respecting `()`, `[]`, `<>`, and string literals.
fn split_top_level_commas(s: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    let mut brace = 0i32;
    let mut in_str = false;
    let mut chars = s.chars().peekable();

    while let Some(c) = chars.next() {
        if in_str {
            cur.push(c);
            if c == '\\' {
                if let Some(n) = chars.next() {
                    cur.push(n);
                }
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => {
                in_str = true;
                cur.push(c);
            }
            '(' => {
                paren += 1;
                cur.push(c);
            }
            ')' => {
                paren -= 1;
                cur.push(c);
            }
            '[' => {
                bracket += 1;
                cur.push(c);
            }
            ']' => {
                bracket -= 1;
                cur.push(c);
            }
            '{' => {
                brace += 1;
                cur.push(c);
            }
            '}' => {
                brace -= 1;
                cur.push(c);
            }
            '<' => {
                angle += 1;
                cur.push(c);
            }
            '>' => {
                if cur.ends_with('-') {
                    // `->` arrow, not a closing angle bracket.
                    cur.push(c);
                } else {
                    if angle > 0 {
                        angle -= 1;
                    }
                    cur.push(c);
                }
            }
            ',' if paren == 0 && bracket == 0 && angle == 0 && brace == 0 => {
                let t = cur.trim();
                if !t.is_empty() {
                    parts.push(t.to_string());
                }
                cur.clear();
            }
            _ => cur.push(c),
        }
    }
    let t = cur.trim();
    if !t.is_empty() {
        parts.push(t.to_string());
    }
    parts
}

/// Strip lifetime tokens like `'a ` or `'static ` from a Rust MIR type string.
fn strip_lifetimes(ty: &str) -> String {
    let mut out = String::with_capacity(ty.len());
    let chars: Vec<char> = ty.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        if chars[i] == '\'' {
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            while i < chars.len() && chars[i].is_ascii_whitespace() {
                i += 1;
            }
            continue;
        }
        out.push(chars[i]);
        i += 1;
    }
    out.trim().to_string()
}

fn classify_mir_type(raw_ty: &str) -> MirType {
    let ty = strip_lifetimes(raw_ty);
    let t = ty.as_str();
    if t.starts_with("*const ") || t.starts_with("*mut ") {
        return MirType::RawPtr;
    }
    if t == "bool" {
        return MirType::Bool;
    }
    match t {
        "u8" => return MirType::UInt { width: 8 },
        "u16" => return MirType::UInt { width: 16 },
        "u32" => return MirType::UInt { width: 32 },
        "u64" | "usize" => return MirType::UInt { width: 64 },
        _ => {}
    }
    if t.starts_with('(') && t.ends_with(')') {
        return MirType::Tuple;
    }

    // Check `[T; N]`, `&[T; N]`, `&mut [T; N]`, `&[T]`, `&mut [T]`.
    let inner_ref = t
        .strip_prefix("&mut ")
        .or_else(|| t.strip_prefix('&'))
        .map(str::trim);

    if let Some(target) = inner_ref {
        if target.starts_with('[') && target.ends_with(']') {
            let inside = &target[1..target.len() - 1];
            if let Some(len) = parse_array_len_inside_brackets(inside) {
                return MirType::Array { len };
            }
            return MirType::Slice;
        }
        return MirType::SafeRef;
    }

    if t.starts_with('[') && t.ends_with(']') {
        let inside = &t[1..t.len() - 1];
        if let Some(len) = parse_array_len_inside_brackets(inside) {
            return MirType::Array { len };
        }
    }

    MirType::Other
}

fn parse_array_len_inside_brackets(inside: &str) -> Option<u64> {
    let mut depth = 0i32;
    let mut split_idx = None;
    for (idx, c) in inside.char_indices() {
        match c {
            '[' | '(' | '<' => depth += 1,
            ']' | ')' | '>' => depth -= 1,
            ';' if depth == 0 => split_idx = Some(idx),
            _ => {}
        }
    }
    let idx = split_idx?;
    let len_str = inside[idx + 1..].trim().replace('_', "");
    len_str.parse::<u64>().ok()
}

fn parse_local_index(tok: &str) -> Option<usize> {
    let s = tok.trim();
    let rest = s.strip_prefix('_')?;
    if rest.is_empty() || !rest.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    rest.parse::<usize>().ok()
}

fn parse_fn_header(header: &str) -> Option<(String, Vec<(usize, String)>)> {
    let h = header.trim();
    let after_fn = h
        .strip_prefix("pub fn ")
        .or_else(|| h.strip_prefix("fn "))?;

    // Find the parameter list `(` at angle-bracket depth 0.
    let mut angle = 0i32;
    let mut open_paren = None;
    for (i, c) in after_fn.char_indices() {
        match c {
            '<' => angle += 1,
            '>' => {
                if angle > 0 {
                    angle -= 1;
                }
            }
            '(' if angle == 0 => {
                open_paren = Some(i);
                break;
            }
            _ => {}
        }
    }
    let open = open_paren?;
    let fn_name = after_fn[..open].trim().to_string();

    // Find matching closing `)`.
    let mut depth = 0i32;
    let mut close_paren = None;
    for (i, c) in after_fn[open..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    close_paren = Some(open + i);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close_paren?;
    let param_str = &after_fn[open + 1..close];
    let mut params = Vec::new();
    for item in split_top_level_commas(param_str) {
        if let Some((lhs, rhs)) = item.split_once(':') {
            if let Some(idx) = parse_local_index(lhs) {
                params.push((idx, rhs.trim().to_string()));
            }
        }
    }
    Some((fn_name, params))
}

fn parse_mir_functions(mir: &str) -> Vec<MirFn> {
    let lines: Vec<&str> = mir.lines().collect();
    let mut fns = Vec::new();
    let mut i = 0usize;

    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            i += 1;
            continue;
        }

        // Skip `const ...` and `static ...` items cleanly (single-line or block).
        if trimmed.starts_with("const ") || trimmed.starts_with("static ") {
            if trimmed.ends_with(';') {
                i += 1;
                continue;
            }
            let mut depth = scan_brace_delta(trimmed);
            i += 1;
            while i < lines.len() && depth > 0 {
                depth += scan_brace_delta(lines[i]);
                i += 1;
            }
            continue;
        }

        if trimmed.starts_with("fn ") || trimmed.starts_with("pub fn ") {
            let mut fn_lines = Vec::new();
            let mut depth = scan_brace_delta(trimmed);
            fn_lines.push(lines[i]);
            i += 1;
            while i < lines.len() && depth > 0 {
                depth += scan_brace_delta(lines[i]);
                fn_lines.push(lines[i]);
                i += 1;
            }
            if let Some(mfn) = parse_single_mir_fn(&fn_lines) {
                fns.push(mfn);
            }
            continue;
        }

        // Skip any other top-level braced item.
        let mut depth = scan_brace_delta(trimmed);
        i += 1;
        while i < lines.len() && depth > 0 {
            depth += scan_brace_delta(lines[i]);
            i += 1;
        }
    }

    fns
}

fn parse_single_mir_fn(lines: &[&str]) -> Option<MirFn> {
    if lines.is_empty() {
        return None;
    }
    let (name, params) = parse_fn_header(lines[0])?;
    let mut local_types: BTreeMap<usize, String> = BTreeMap::new();
    for (idx, ty) in &params {
        local_types.insert(*idx, ty.clone());
    }
    let mut debug_names: BTreeMap<usize, String> = BTreeMap::new();
    let mut blocks: BTreeMap<String, MirBlock> = BTreeMap::new();
    let mut entry_block: Option<String> = None;

    let mut i = 1usize;
    let body_end = lines.len().saturating_sub(1);

    while i < body_end {
        let trimmed = lines[i].trim();
        if trimmed.is_empty() || trimmed.starts_with("//") || trimmed == "}" {
            i += 1;
            continue;
        }

        // Scope header lines (`scope 1 {`).
        if trimmed.starts_with("scope ") && trimmed.ends_with('{') {
            i += 1;
            continue;
        }

        // `debug var => _k;`
        if let Some(rest) = trimmed.strip_prefix("debug ") {
            if let Some((var_name, rhs)) = rest.split_once("=>") {
                let rhs_clean = rhs.trim().trim_end_matches(';').trim();
                if let Some(idx) = parse_local_index(rhs_clean) {
                    debug_names.entry(idx).or_insert_with(|| var_name.trim().to_string());
                }
            }
            i += 1;
            continue;
        }

        // `let [mut] _k: <Type>;`
        if let Some(rest) = trimmed.strip_prefix("let ") {
            let rest = rest.trim().strip_prefix("mut ").unwrap_or(rest.trim());
            if let Some((lhs, rhs)) = rest.split_once(':') {
                if let Some(idx) = parse_local_index(lhs) {
                    let ty = rhs.trim().trim_end_matches(';').trim().to_string();
                    local_types.insert(idx, ty);
                }
            }
            i += 1;
            continue;
        }

        // Basic block header: `bbN: {` or `bbN (cleanup): {`
        if trimmed.starts_with("bb") && trimmed.contains(':') && trimmed.ends_with('{') {
            let colon_pos = trimmed.find(':').unwrap();
            let raw_label = trimmed[..colon_pos].trim();
            let label = raw_label
                .split_whitespace()
                .next()
                .unwrap_or(raw_label)
                .to_string();
            if entry_block.is_none() {
                entry_block = Some(label.clone());
            }

            let mut items: Vec<String> = Vec::new();
            let mut acc = String::new();
            let mut block_depth = scan_brace_delta(trimmed);
            i += 1;
            while i < body_end && block_depth > 0 {
                let l = lines[i].trim();
                let next_depth = block_depth + scan_brace_delta(l);
                if next_depth == 0 && l == "}" {
                    block_depth = 0;
                    i += 1;
                    break;
                }
                if !l.is_empty() && !l.starts_with("//") {
                    if !acc.is_empty() {
                        acc.push(' ');
                    }
                    acc.push_str(l);
                    if acc.ends_with(';') {
                        let stmt = acc.trim_end_matches(';').trim().to_string();
                        if !stmt.is_empty() {
                            items.push(stmt);
                        }
                        acc.clear();
                    }
                }
                block_depth = next_depth;
                i += 1;
            }
            if !acc.trim().is_empty() {
                items.push(acc.trim().trim_end_matches(';').trim().to_string());
            }

            let terminator = items.pop().unwrap_or_default();
            blocks.insert(
                label,
                MirBlock {
                    stmts: items,
                    terminator,
                },
            );
            continue;
        }

        i += 1;
    }

    Some(MirFn {
        name,
        params,
        local_types,
        debug_names,
        blocks,
        entry_block,
    })
}

// =================================================================================================
// Single-Allocation Path-Sensitive Symbolic Executor
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CheckedBinOp {
    Add,
    Sub,
}

#[derive(Clone, Debug)]
struct PtrVal {
    alloc_id: usize,
    offset: E,
    len: E,
}

#[derive(Clone, Debug)]
enum SymVal {
    Int(E),
    Bool(C),
    Slice {
        alloc_id: usize,
        len: E,
    },
    Ptr(PtrVal),
    SafeRef,
    CheckedOp {
        op: CheckedBinOp,
        lhs: E,
        rhs: E,
        width: u8,
        asserted_ok: bool,
    },
}

#[derive(Clone, Debug)]
struct PathState {
    vals: BTreeMap<usize, SymVal>,
    path_hyps: Vec<C>,
}

struct MirFnExecutor<'a> {
    mfn: &'a MirFn,
    opts: &'a MirCheckOptions,
    domain_hyps: Vec<C>,
    local_kinds: BTreeMap<usize, MirType>,
    sites: &'a mut Vec<MirSafetySite>,
    refusals: &'a mut Vec<String>,
    site_counter: &'a mut usize,
    fresh_counter: usize,
    alloc_counter: usize,
    explored_paths: usize,
}

impl<'a> MirFnExecutor<'a> {
    fn new(
        mfn: &'a MirFn,
        opts: &'a MirCheckOptions,
        sites: &'a mut Vec<MirSafetySite>,
        refusals: &'a mut Vec<String>,
        site_counter: &'a mut usize,
    ) -> Self {
        let mut local_kinds = BTreeMap::new();
        for (&idx, ty) in &mfn.local_types {
            local_kinds.insert(idx, classify_mir_type(ty));
        }
        Self {
            mfn,
            opts,
            domain_hyps: Vec::new(),
            local_kinds,
            sites,
            refusals,
            site_counter,
            fresh_counter: 0,
            alloc_counter: 0,
            explored_paths: 0,
        }
    }

    fn fresh_var(&mut self, prefix: &str) -> String {
        self.fresh_counter += 1;
        format!("mir_{prefix}_{}", self.fresh_counter)
    }

    fn fresh_alloc(&mut self) -> usize {
        self.alloc_counter += 1;
        self.alloc_counter
    }

    fn add_refusal(&mut self, msg: impl Into<String>) {
        let m = msg.into();
        if !self.refusals.contains(&m) {
            self.refusals.push(m);
        }
    }

    fn emit_site(
        &mut self,
        block: &str,
        kind: MirSiteKind,
        state: &PathState,
        fault_cond: C,
        description: String,
    ) {
        *self.site_counter += 1;
        let clean_fn = self
            .mfn
            .name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect::<String>();
        let id = format!("mir_{clean_fn}_{block}_{}", *self.site_counter);
        let mut hyps = self.domain_hyps.clone();
        hyps.extend(state.path_hyps.clone());
        hyps.push(fault_cond);
        let goal = Goal::new(id.clone(), hyps);
        self.sites.push(MirSafetySite {
            id,
            kind,
            function: self.mfn.name.clone(),
            block: block.to_string(),
            obligation_goal: goal,
            description,
        });
    }

    fn param_ir_name(&self, idx: usize, used: &mut BTreeSet<String>) -> String {
        if let Some(dbg) = self.mfn.debug_names.get(&idx) {
            let clean: String = dbg
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
                .collect();
            if !clean.is_empty() && used.insert(clean.clone()) {
                return clean;
            }
        }
        let fallback = format!("arg{idx}");
        used.insert(fallback.clone());
        fallback
    }

    fn run(&mut self) {
        let mut init_vals = BTreeMap::new();
        let mut used_names = BTreeSet::new();

        for (idx, ty_str) in &self.mfn.params {
            let kind = classify_mir_type(ty_str);
            let pname = self.param_ir_name(*idx, &mut used_names);
            match kind {
                MirType::Slice => {
                    let alloc_id = self.fresh_alloc();
                    let len_name = format!("{pname}_len");
                    used_names.insert(len_name.clone());
                    init_vals.insert(
                        *idx,
                        SymVal::Slice {
                            alloc_id,
                            len: E::var(len_name),
                        },
                    );
                }
                MirType::Array { len } => {
                    let alloc_id = self.fresh_alloc();
                    init_vals.insert(
                        *idx,
                        SymVal::Slice {
                            alloc_id,
                            len: E::konst(len),
                        },
                    );
                }
                MirType::UInt { width } => {
                    if let Some(max_val) = uint_upper_bound(width) {
                        self.domain_hyps
                            .push(C::le(E::var(&pname), E::konst(max_val)));
                    }
                    init_vals.insert(*idx, SymVal::Int(E::var(pname)));
                }
                MirType::Bool => {
                    self.domain_hyps.push(C::le(E::var(&pname), E::konst(1)));
                    init_vals.insert(*idx, SymVal::Bool(C::eq(E::var(pname), E::konst(1))));
                }
                MirType::RawPtr => {
                    self.add_refusal(format!(
                        "function `{}` takes raw pointer parameter `{pname}` (`{ty_str}`) with unknown allocation/provenance",
                        self.mfn.name
                    ));
                }
                MirType::SafeRef => {
                    init_vals.insert(*idx, SymVal::SafeRef);
                }
                MirType::Tuple | MirType::Other => {}
            }
        }

        let Some(entry) = self.mfn.entry_block.clone() else {
            return;
        };

        let init_state = PathState {
            vals: init_vals,
            path_hyps: Vec::new(),
        };
        let mut active_stack = Vec::new();
        self.explore_block(&entry, init_state, &mut active_stack);
    }

    fn block_is_rustc_ptr_ub_check(block: &MirBlock) -> bool {
        let t = block.terminator.trim();
        t.starts_with("assert(")
            && (t.contains("misaligned pointer dereference")
                || t.contains("null pointer dereference occurred"))
    }

    fn cycle_contains_unsafe_ops(&self, header: &str, active_stack: &[String]) -> bool {
        let start_pos = active_stack
            .iter()
            .position(|b| b == header)
            .unwrap_or(0);
        for lbl in &active_stack[start_pos..] {
            if let Some(bb) = self.mfn.blocks.get(lbl) {
                for st in &bb.stmts {
                    if st.contains("(*_")
                        || st.contains("(Transmute)")
                        || st.contains("PointerFromExposedProvenance")
                        || st.contains("IntToPtr")
                    {
                        return true;
                    }
                }
                let term = bb.terminator.as_str();
                if term.starts_with("asm!(")
                    || term.contains("::as_ptr(")
                    || term.contains("::as_mut_ptr(")
                    || term.contains("ptr::")
                    || term.contains("::get_unchecked")
                    || term.contains("::from_raw_parts")
                    || term.contains("::copy_nonoverlapping")
                    || term.contains("::transmute")
                {
                    return true;
                }
            }
        }
        false
    }

    fn explore_block(&mut self, label: &str, mut state: PathState, active_stack: &mut Vec<String>) {
        if active_stack.iter().any(|b| b == label) {
            let from = active_stack.last().cloned().unwrap_or_default();
            if self.cycle_contains_unsafe_ops(label, active_stack) {
                self.add_refusal(format!(
                    "function `{}` contains a loop (back-edge `{from}` -> `{label}`) with unsafe/raw-pointer operations; unbounded loops are refused fail-closed",
                    self.mfn.name
                ));
            }
            return;
        }

        let mfn = self.mfn;
        let Some(block) = mfn.blocks.get(label) else {
            return;
        };

        active_stack.push(label.to_string());

        let is_auto_ptr_check = Self::block_is_rustc_ptr_ub_check(block);

        for stmt in &block.stmts {
            self.exec_stmt(label, stmt, &mut state, is_auto_ptr_check);
        }

        self.exec_terminator(label, &block.terminator, state, active_stack, is_auto_ptr_check);

        active_stack.pop();
    }

    fn exec_stmt(
        &mut self,
        block: &str,
        stmt: &str,
        state: &mut PathState,
        is_auto_ptr_check: bool,
    ) {
        let s = stmt.trim();
        if s.is_empty()
            || s == "nop"
            || s.starts_with("StorageLive(")
            || s.starts_with("StorageDead(")
            || s.starts_with("FakeRead(")
            || s.starts_with("AscribeUserType(")
            || s.starts_with("Retag(")
            || s.starts_with("PlaceMention(")
        {
            return;
        }

        let Some((lhs_raw, rhs_raw)) = split_assignment(s) else {
            return;
        };
        let lhs = lhs_raw.trim();
        let rhs = rhs_raw.trim();

        // Check for raw pointer write: `(*_p) = ...`
        if let Some(deref_idx) = parse_deref_local(lhs) {
            self.check_deref_local(block, deref_idx, "write", state);
            return;
        }

        let Some(dest_idx) = parse_local_index(lhs) else {
            return;
        };

        // Ignore `rustc`'s own alignment/null pointer check computations inside auto-check blocks.
        if is_auto_ptr_check {
            return;
        }

        // Detect disallowed casts outside auto-inserted pointer check blocks.
        if rhs.contains("(Transmute)") {
            self.add_refusal(format!(
                "function `{}` performs unsupported `transmute` in `{block}`",
                self.mfn.name
            ));
            state.vals.remove(&dest_idx);
            return;
        }
        if rhs.contains("(PointerFromExposedProvenance)")
            || rhs.contains("(IntToPtr)")
            || rhs.contains("(WithExposedProvenance)")
        {
            self.add_refusal(format!(
                "function `{}` casts integer to raw pointer in `{block}` (unknown provenance)",
                self.mfn.name
            ));
            state.vals.remove(&dest_idx);
            return;
        }

        // Reborrow `&(*_x)` or `&mut (*_x)` (slice/array alias or raw pointer deref!).
        if let Some(inner_ref) = rhs
            .strip_prefix("&mut ")
            .or_else(|| rhs.strip_prefix('&'))
        {
            if let Some(inner_idx) = parse_deref_local(inner_ref.trim()) {
                match state.vals.get(&inner_idx).cloned() {
                    Some(SymVal::Slice { alloc_id, len }) => {
                        state.vals.insert(dest_idx, SymVal::Slice { alloc_id, len });
                    }
                    Some(SymVal::Ptr(p)) => {
                        self.emit_site(
                            block,
                            MirSiteKind::RawPtrDerefInBounds,
                            state,
                            C::le(p.len.clone(), p.offset.clone()),
                            format!(
                                "raw pointer reborrow `(*_{inner_idx})` in `{}` ({block}) must satisfy offset < alloc_len",
                                self.mfn.name
                            ),
                        );
                        state.vals.insert(dest_idx, SymVal::SafeRef);
                    }
                    Some(SymVal::SafeRef) => {
                        state.vals.insert(dest_idx, SymVal::SafeRef);
                    }
                    _ => {
                        if matches!(self.local_kinds.get(&inner_idx), Some(MirType::RawPtr)) {
                            self.add_refusal(format!(
                                "function `{}` dereferences untracked raw pointer `_{inner_idx}` in `{block}`",
                                self.mfn.name
                            ));
                        }
                        state.vals.remove(&dest_idx);
                    }
                }
                return;
            }
        }

        // `PtrMetadata(copy _x)` / `PtrMetadata(move _x)` -> slice length!
        if let Some(arg) = strip_call_wrapper(rhs, "PtrMetadata") {
            if let Some(SymVal::Slice { len, .. }) = self.eval_operand(arg, state) {
                state.vals.insert(dest_idx, SymVal::Int(len));
            } else {
                let v = self.fresh_var("meta");
                state.vals.insert(dest_idx, SymVal::Int(E::var(v)));
            }
            return;
        }

        // Unsize coercion: `copy _1 as &[u8] (PointerCoercion(Unsize, Implicit))`
        if rhs.contains("PointerCoercion(Unsize") {
            if let Some((op_part, _)) = rhs.split_once(" as ") {
                if let Some(val) = self.eval_operand(op_part.trim(), state) {
                    state.vals.insert(dest_idx, val);
                    return;
                }
            }
            // Fall back to promoted constant array type if known (e.g. `&[u8; 0]`).
            if let Some(MirType::Array { len }) = self.local_kinds.get(&dest_idx).copied() {
                let alloc_id = self.fresh_alloc();
                state.vals.insert(
                    dest_idx,
                    SymVal::Slice {
                        alloc_id,
                        len: E::konst(len),
                    },
                );
            }
            return;
        }

        // Integer-to-integer casts: `copy _x as usize (IntToInt)`
        if rhs.contains("(IntToInt)") {
            if let Some((op_part, _)) = rhs.split_once(" as ") {
                if let Some(SymVal::Int(e)) = self.eval_operand(op_part.trim(), state) {
                    state.vals.insert(dest_idx, SymVal::Int(e));
                    return;
                }
            }
            state.vals.remove(&dest_idx);
            return;
        }

        // Unary `Not(op)`
        if let Some(arg) = strip_call_wrapper(rhs, "Not") {
            if let Some(SymVal::Bool(c)) = self.eval_operand(arg, state) {
                state.vals.insert(dest_idx, SymVal::Bool(C::not(c)));
            } else {
                state.vals.remove(&dest_idx);
            }
            return;
        }

        // Binary operators: `Lt`, `Le`, `Gt`, `Ge`, `Eq`, `Ne`, `Add`, `Sub`,
        // `AddWithOverflow`, `SubWithOverflow`.
        if let Some((op_name, arg_a, arg_b)) = parse_binary_rvalue(rhs) {
            match op_name {
                "Lt" | "Le" | "Gt" | "Ge" | "Eq" | "Ne" => {
                    let va = self.eval_operand(arg_a, state);
                    let vb = self.eval_operand(arg_b, state);
                    if let (Some(SymVal::Int(ea)), Some(SymVal::Int(eb))) = (&va, &vb) {
                        let cond = match op_name {
                            "Lt" => C::lt(ea.clone(), eb.clone()),
                            "Le" => C::le(ea.clone(), eb.clone()),
                            "Gt" => C::lt(eb.clone(), ea.clone()),
                            "Ge" => C::le(eb.clone(), ea.clone()),
                            "Eq" => C::eq(ea.clone(), eb.clone()),
                            "Ne" => C::not(C::eq(ea.clone(), eb.clone())),
                            _ => unreachable!(),
                        };
                        state.vals.insert(dest_idx, SymVal::Bool(cond));
                    } else if let (Some(SymVal::Bool(ca)), Some(SymVal::Bool(cb))) = (va, vb) {
                        if op_name == "Eq" {
                            let eq = C::or(vec![
                                C::and(vec![ca.clone(), cb.clone()]),
                                C::and(vec![C::not(ca), C::not(cb)]),
                            ]);
                            state.vals.insert(dest_idx, SymVal::Bool(eq));
                        } else if op_name == "Ne" {
                            let ne = C::or(vec![
                                C::and(vec![ca.clone(), C::not(cb.clone())]),
                                C::and(vec![C::not(ca), cb]),
                            ]);
                            state.vals.insert(dest_idx, SymVal::Bool(ne));
                        } else {
                            state.vals.remove(&dest_idx);
                        }
                    } else {
                        state.vals.remove(&dest_idx);
                    }
                    return;
                }
                "Add" | "Sub" => {
                    let va = self.eval_operand_as_int(arg_a, state);
                    let vb = self.eval_operand_as_int(arg_b, state);
                    if let (Some(ea), Some(eb)) = (va, vb) {
                        let res = if op_name == "Add" {
                            E::add(ea, eb)
                        } else {
                            E::sub(ea, eb)
                        };
                        state.vals.insert(dest_idx, SymVal::Int(res));
                    } else {
                        state.vals.remove(&dest_idx);
                    }
                    return;
                }
                "AddWithOverflow" | "SubWithOverflow" => {
                    let va = self.eval_operand_as_int(arg_a, state);
                    let vb = self.eval_operand_as_int(arg_b, state);
                    if let (Some(ea), Some(eb)) = (va, vb) {
                        let width = self.checked_tuple_width(dest_idx);
                        let op = if op_name == "AddWithOverflow" {
                            CheckedBinOp::Add
                        } else {
                            CheckedBinOp::Sub
                        };
                        state.vals.insert(
                            dest_idx,
                            SymVal::CheckedOp {
                                op,
                                lhs: ea,
                                rhs: eb,
                                width,
                                asserted_ok: false,
                            },
                        );
                    } else {
                        state.vals.remove(&dest_idx);
                    }
                    return;
                }
                _ => {
                    state.vals.remove(&dest_idx);
                    return;
                }
            }
        }

        // Field projection from checked arithmetic tuple: `move (_8.0: usize)` or `copy (_8.0: usize)`.
        if let Some((base_idx, field_idx)) = parse_tuple_field_operand(rhs) {
            if let Some(SymVal::CheckedOp {
                op,
                lhs: ea,
                rhs: eb,
                ..
            }) = state.vals.get(&base_idx).cloned()
            {
                if field_idx == 0 {
                    let e = match op {
                        CheckedBinOp::Add => E::add(ea, eb),
                        CheckedBinOp::Sub => E::sub(ea, eb),
                    };
                    state.vals.insert(dest_idx, SymVal::Int(e));
                    return;
                } else if field_idx == 1 {
                    let ovf = match op {
                        CheckedBinOp::Sub => C::lt(ea, eb),
                        CheckedBinOp::Add => C::false_c(),
                    };
                    state.vals.insert(dest_idx, SymVal::Bool(ovf));
                    return;
                }
            }
        }

        // Deref read: `copy (*_5)` / `move (*_5)`
        if let Some(deref_idx) = parse_deref_operand(rhs) {
            self.check_deref_local(block, deref_idx, "read", state);
            if matches!(self.local_kinds.get(&dest_idx), Some(MirType::UInt { .. })) {
                let v = self.fresh_var("load");
                state.vals.insert(dest_idx, SymVal::Int(E::var(v)));
            } else {
                state.vals.remove(&dest_idx);
            }
            return;
        }

        // Promoted constant slice/array: `const foo::promoted[0]`
        if rhs.starts_with("const ") && rhs.contains("::promoted[") {
            if let Some(MirType::Array { len }) = self.local_kinds.get(&dest_idx).copied() {
                let alloc_id = self.fresh_alloc();
                state.vals.insert(
                    dest_idx,
                    SymVal::Slice {
                        alloc_id,
                        len: E::konst(len),
                    },
                );
                return;
            }
        }

        // Simple operand copy/move/const: `_0 = copy _10;` or `_0 = const 0_u32;`
        if let Some(val) = self.eval_operand(rhs, state) {
            state.vals.insert(dest_idx, val);
        } else {
            state.vals.remove(&dest_idx);
        }
    }

    fn checked_tuple_width(&self, local_idx: usize) -> u8 {
        if let Some(ty) = self.mfn.local_types.get(&local_idx) {
            let trimmed = ty.trim().trim_start_matches('(');
            if let Some((first, _)) = trimmed.split_once(',') {
                if let MirType::UInt { width } = classify_mir_type(first.trim()) {
                    return width;
                }
            }
        }
        64
    }

    fn check_deref_local(
        &mut self,
        block: &str,
        deref_idx: usize,
        access: &str,
        state: &PathState,
    ) {
        match state.vals.get(&deref_idx) {
            Some(SymVal::Ptr(p)) => {
                self.emit_site(
                    block,
                    MirSiteKind::RawPtrDerefInBounds,
                    state,
                    C::le(p.len.clone(), p.offset.clone()),
                    format!(
                        "raw pointer {access} `(*_{deref_idx})` in `{}` ({block}) must satisfy offset < alloc_len",
                        self.mfn.name
                    ),
                );
            }
            Some(SymVal::SafeRef) | Some(SymVal::Slice { .. }) => {
                // Safe reference or slice dereference — verified by rustc's type/borrow checker.
            }
            _ => {
                if matches!(self.local_kinds.get(&deref_idx), Some(MirType::RawPtr)) {
                    self.add_refusal(format!(
                        "function `{}` performs raw pointer {access} on untracked pointer `_{deref_idx}` in `{block}`",
                        self.mfn.name
                    ));
                }
            }
        }
    }

    fn exec_terminator(
        &mut self,
        block: &str,
        term: &str,
        mut state: PathState,
        active_stack: &mut Vec<String>,
        is_auto_ptr_check: bool,
    ) {
        let t = term.trim();
        if t.is_empty() || t == "return" || t == "unreachable" || t == "resume" {
            self.explored_paths += 1;
            return;
        }

        // Inline assembly terminator -> refuse fail-closed!
        if t.starts_with("asm!(") {
            self.add_refusal(format!(
                "function `{}` contains inline assembly (`asm!`) in `{block}`",
                self.mfn.name
            ));
            self.explored_paths += 1;
            return;
        }

        // `goto -> bbN`
        if let Some(target) = t.strip_prefix("goto ->") {
            let target = target.trim();
            self.explore_block(target, state, active_stack);
            return;
        }

        // `drop(_x) -> [return: bbN, ...]`
        if t.starts_with("drop(") {
            if let Some(next_bb) = extract_target_label(t, "return:") {
                self.explore_block(&next_bb, state, active_stack);
            } else {
                self.explored_paths += 1;
            }
            return;
        }

        // `assert(<cond>, "<msg>", ...) -> [success: bbN, ...]`
        if t.starts_with("assert(") {
            let Some(next_bb) = extract_target_label(t, "success:") else {
                self.explored_paths += 1;
                return;
            };
            if is_auto_ptr_check {
                self.explore_block(&next_bb, state, active_stack);
                return;
            }

            if let Some(cond_expr) = extract_first_call_arg(t, "assert") {
                let cond_trim = cond_expr.trim();
                let (negated, inner) = if let Some(rest) = cond_trim.strip_prefix('!') {
                    (true, rest.trim())
                } else {
                    (false, cond_trim)
                };

                if let Some((tuple_idx, 1)) = parse_tuple_field_operand(inner) {
                    if let Some(SymVal::CheckedOp {
                        op,
                        lhs,
                        rhs,
                        width,
                        asserted_ok,
                    }) = state.vals.get(&tuple_idx).cloned()
                    {
                        if negated {
                            if self.opts.check_overflow_asserts {
                                match op {
                                    CheckedBinOp::Sub => {
                                        self.emit_site(
                                            block,
                                            MirSiteKind::MirAssertNoOverflow,
                                            &state,
                                            C::lt(lhs.clone(), rhs.clone()),
                                            format!(
                                                "MIR subtraction overflow assertion in `{}` ({block})",
                                                self.mfn.name
                                            ),
                                        );
                                    }
                                    CheckedBinOp::Add => {
                                        if let Some(max_v) = uint_upper_bound(width) {
                                            self.emit_site(
                                                block,
                                                MirSiteKind::MirAssertNoOverflow,
                                                &state,
                                                C::lt(E::konst(max_v), E::add(lhs.clone(), rhs.clone())),
                                                format!(
                                                    "MIR addition overflow assertion in `{}` ({block})",
                                                    self.mfn.name
                                                ),
                                            );
                                        }
                                    }
                                }
                            }
                            if op == CheckedBinOp::Sub {
                                state.path_hyps.push(C::le(rhs.clone(), lhs.clone()));
                            }
                            let _ = asserted_ok;
                            state.vals.insert(
                                tuple_idx,
                                SymVal::CheckedOp {
                                    op,
                                    lhs,
                                    rhs,
                                    width,
                                    asserted_ok: true,
                                },
                            );
                        }
                    }
                } else if let Some(SymVal::Bool(c)) = self.eval_operand(inner, &state) {
                    state
                        .path_hyps
                        .push(if negated { C::not(c) } else { c });
                }
            }

            self.explore_block(&next_bb, state, active_stack);
            return;
        }

        // `switchInt(move _b) -> [0: bb4, otherwise: bb1]`
        if t.starts_with("switchInt(") {
            if let Some((scrutinee_str, arms)) = parse_switch_int(t) {
                let scrutinee = self.eval_operand(&scrutinee_str, &state);
                let has_zero = arms
                    .iter()
                    .any(|(k, _)| matches!(k.as_str(), "0" | "false"));
                let has_one = arms
                    .iter()
                    .any(|(k, _)| matches!(k.as_str(), "1" | "true"));
                let explicit_ints: Vec<u64> = arms
                    .iter()
                    .filter_map(|(k, _)| parse_switch_int_key(k))
                    .collect();

                for (arm_key, target_bb) in arms {
                    if self.explored_paths >= MAX_EXPLORED_PATHS {
                        self.add_refusal(format!(
                            "function `{}` exceeded Stage-2 MIR path exploration limit ({MAX_EXPLORED_PATHS})",
                            self.mfn.name
                        ));
                        return;
                    }
                    let mut branch_state = state.clone();
                    match &scrutinee {
                        Some(SymVal::Bool(cond)) => {
                            if matches!(arm_key.as_str(), "0" | "false") {
                                branch_state.path_hyps.push(C::not(cond.clone()));
                            } else if matches!(arm_key.as_str(), "1" | "true") {
                                branch_state.path_hyps.push(cond.clone());
                            } else if arm_key == "otherwise" {
                                if has_zero && !has_one {
                                    branch_state.path_hyps.push(cond.clone());
                                } else if has_one && !has_zero {
                                    branch_state.path_hyps.push(C::not(cond.clone()));
                                }
                            }
                        }
                        Some(SymVal::Int(e)) => {
                            if let Some(v) = parse_switch_int_key(&arm_key) {
                                branch_state.path_hyps.push(C::eq(e.clone(), E::konst(v)));
                            } else if arm_key == "otherwise" && !explicit_ints.is_empty() {
                                for v in &explicit_ints {
                                    branch_state
                                        .path_hyps
                                        .push(C::not(C::eq(e.clone(), E::konst(*v))));
                                }
                            }
                        }
                        _ => {}
                    }
                    self.explore_block(&target_bb, branch_state, active_stack);
                }
                return;
            }
        }

        // Call terminator: `_dest = callee(args...) -> [return: bbN, unwind ...]`
        if let Some(call) = parse_call_terminator(t) {
            self.exec_call(block, &call, &mut state);
            if let Some(next_bb) = call.return_bb {
                self.explore_block(&next_bb, state, active_stack);
            } else {
                self.explored_paths += 1;
            }
            return;
        }

        self.explored_paths += 1;
    }

    fn exec_call(&mut self, block: &str, call: &MirCall, state: &mut PathState) {
        let callee = normalize_callee(&call.callee);
        let dest = call.dest;

        // Disallowed transmute calls.
        if callee.ends_with("::transmute") || callee.ends_with("::transmute_copy") {
            self.add_refusal(format!(
                "function `{}` calls unsupported `{callee}` in `{block}`",
                self.mfn.name
            ));
            if let Some(d) = dest {
                state.vals.remove(&d);
            }
            return;
        }

        // Disallowed exposed-provenance integer-to-pointer calls.
        if callee.contains("from_exposed_addr") || callee.contains("with_exposed_provenance") {
            self.add_refusal(format!(
                "function `{}` constructs pointer from exposed provenance via `{callee}` in `{block}`",
                self.mfn.name
            ));
            if let Some(d) = dest {
                state.vals.remove(&d);
            }
            return;
        }

        // `slice::as_ptr` / `slice::as_mut_ptr`
        if (callee.ends_with("::as_ptr") || callee.ends_with("::as_mut_ptr"))
            && call.args.len() == 1
        {
            if let Some(d) = dest {
                if let Some(SymVal::Slice { alloc_id, len }) =
                    self.eval_operand(&call.args[0], state)
                {
                    state.vals.insert(
                        d,
                        SymVal::Ptr(PtrVal {
                            alloc_id,
                            offset: E::konst(0),
                            len,
                        }),
                    );
                } else {
                    state.vals.remove(&d);
                }
            }
            return;
        }

        // `ptr::const_ptr::add` / `ptr::mut_ptr::add`
        if (callee.contains("const_ptr::") || callee.contains("mut_ptr::"))
            && callee.ends_with("::add")
            && call.args.len() == 2
        {
            let ptr_val = self.eval_operand(&call.args[0], state);
            let n_expr = self.eval_operand_as_int_or_fresh(&call.args[1], state, "off");
            if let Some(SymVal::Ptr(p)) = ptr_val {
                let new_off = E::add(p.offset.clone(), n_expr);
                self.emit_site(
                    block,
                    MirSiteKind::RawPtrOffsetInBounds,
                    state,
                    C::lt(p.len.clone(), new_off.clone()),
                    format!(
                        "`ptr::add` in `{}` ({block}) must stay within allocation (`offset + n <= alloc_len`)",
                        self.mfn.name
                    ),
                );
                if let Some(d) = dest {
                    state.vals.insert(
                        d,
                        SymVal::Ptr(PtrVal {
                            alloc_id: p.alloc_id,
                            offset: new_off,
                            len: p.len,
                        }),
                    );
                }
            } else {
                self.add_refusal(format!(
                    "function `{}` calls `ptr::add` on untracked raw pointer in `{block}`",
                    self.mfn.name
                ));
                if let Some(d) = dest {
                    state.vals.remove(&d);
                }
            }
            return;
        }

        // `ptr::const_ptr::sub` / `ptr::mut_ptr::sub`
        if (callee.contains("const_ptr::") || callee.contains("mut_ptr::"))
            && callee.ends_with("::sub")
            && call.args.len() == 2
        {
            let ptr_val = self.eval_operand(&call.args[0], state);
            let n_expr = self.eval_operand_as_int_or_fresh(&call.args[1], state, "off");
            if let Some(SymVal::Ptr(p)) = ptr_val {
                self.emit_site(
                    block,
                    MirSiteKind::RawPtrOffsetInBounds,
                    state,
                    C::lt(p.offset.clone(), n_expr.clone()),
                    format!(
                        "`ptr::sub` in `{}` ({block}) must stay within allocation (`n <= offset`)",
                        self.mfn.name
                    ),
                );
                if let Some(d) = dest {
                    state.vals.insert(
                        d,
                        SymVal::Ptr(PtrVal {
                            alloc_id: p.alloc_id,
                            offset: E::sub(p.offset, n_expr),
                            len: p.len,
                        }),
                    );
                }
            } else {
                self.add_refusal(format!(
                    "function `{}` calls `ptr::sub` on untracked raw pointer in `{block}`",
                    self.mfn.name
                ));
                if let Some(d) = dest {
                    state.vals.remove(&d);
                }
            }
            return;
        }

        // Signed / byte pointer offset methods -> fail closed.
        if (callee.contains("const_ptr::") || callee.contains("mut_ptr::"))
            && (callee.ends_with("::offset")
                || callee.ends_with("::byte_add")
                || callee.ends_with("::byte_sub")
                || callee.ends_with("::byte_offset"))
        {
            self.add_refusal(format!(
                "function `{}` calls unsupported pointer offset `{callee}` in `{block}`",
                self.mfn.name
            ));
            if let Some(d) = dest {
                state.vals.remove(&d);
            }
            return;
        }

        // `ptr::read` / `ptr::read_unaligned` / `ptr::read_volatile`
        if (callee.ends_with("::ptr::read")
            || callee.ends_with("::ptr::read_unaligned")
            || callee.ends_with("::ptr::read_volatile"))
            && call.args.len() == 1
        {
            if let Some(SymVal::Ptr(p)) = self.eval_operand(&call.args[0], state) {
                self.emit_site(
                    block,
                    MirSiteKind::RawPtrDerefInBounds,
                    state,
                    C::le(p.len.clone(), p.offset.clone()),
                    format!(
                        "`{callee}` in `{}` ({block}) must satisfy `offset < alloc_len`",
                        self.mfn.name
                    ),
                );
            } else {
                self.add_refusal(format!(
                    "function `{}` calls `{callee}` on untracked raw pointer in `{block}`",
                    self.mfn.name
                ));
            }
            if let Some(d) = dest {
                if matches!(self.local_kinds.get(&d), Some(MirType::UInt { .. })) {
                    let v = self.fresh_var("read");
                    state.vals.insert(d, SymVal::Int(E::var(v)));
                } else {
                    state.vals.remove(&d);
                }
            }
            return;
        }

        // `ptr::write` / `ptr::write_unaligned` / `ptr::write_volatile`
        if (callee.ends_with("::ptr::write")
            || callee.ends_with("::ptr::write_unaligned")
            || callee.ends_with("::ptr::write_volatile"))
            && call.args.len() == 2
        {
            if let Some(SymVal::Ptr(p)) = self.eval_operand(&call.args[0], state) {
                self.emit_site(
                    block,
                    MirSiteKind::RawPtrDerefInBounds,
                    state,
                    C::le(p.len.clone(), p.offset.clone()),
                    format!(
                        "`{callee}` in `{}` ({block}) must satisfy `offset < alloc_len`",
                        self.mfn.name
                    ),
                );
            } else {
                self.add_refusal(format!(
                    "function `{}` calls `{callee}` on untracked raw pointer in `{block}`",
                    self.mfn.name
                ));
            }
            return;
        }

        // `ptr::copy_nonoverlapping(src, dst, count)`
        if callee.ends_with("::copy_nonoverlapping") && call.args.len() == 3 {
            let src_val = self.eval_operand(&call.args[0], state);
            let dst_val = self.eval_operand(&call.args[1], state);
            let count = self.eval_operand_as_int_or_fresh(&call.args[2], state, "cnt");

            match (src_val, dst_val) {
                (Some(SymVal::Ptr(src)), Some(SymVal::Ptr(dst))) => {
                    let src_end = E::add(src.offset.clone(), count.clone());
                    let dst_end = E::add(dst.offset.clone(), count);
                    let bounds_fault = C::or(vec![
                        C::lt(src.len.clone(), src_end.clone()),
                        C::lt(dst.len.clone(), dst_end.clone()),
                    ]);
                    self.emit_site(
                        block,
                        MirSiteKind::CopyNonOverlappingBounds,
                        state,
                        bounds_fault,
                        format!(
                            "`copy_nonoverlapping` in `{}` ({block}) must satisfy `src_off + count <= src_len && dst_off + count <= dst_len`",
                            self.mfn.name
                        ),
                    );
                    if src.alloc_id == dst.alloc_id {
                        let overlap_fault = C::and(vec![
                            C::lt(dst.offset.clone(), src_end),
                            C::lt(src.offset.clone(), dst_end),
                        ]);
                        self.emit_site(
                            block,
                            MirSiteKind::CopyNonOverlappingDisjoint,
                            state,
                            overlap_fault,
                            format!(
                                "same-allocation `copy_nonoverlapping` in `{}` ({block}) must satisfy `src_off + count <= dst_off || dst_off + count <= src_off`",
                                self.mfn.name
                            ),
                        );
                    }
                }
                _ => {
                    self.add_refusal(format!(
                        "function `{}` calls `copy_nonoverlapping` with untracked raw pointer(s) in `{block}`",
                        self.mfn.name
                    ));
                }
            }
            return;
        }

        // `slice::from_raw_parts` / `slice::from_raw_parts_mut`
        if (callee.ends_with("::from_raw_parts") || callee.ends_with("::from_raw_parts_mut"))
            && call.args.len() == 2
        {
            let ptr_val = self.eval_operand(&call.args[0], state);
            let len_expr = self.eval_operand_as_int_or_fresh(&call.args[1], state, "rawlen");
            if let Some(SymVal::Ptr(p)) = ptr_val {
                let end = E::add(p.offset.clone(), len_expr.clone());
                self.emit_site(
                    block,
                    MirSiteKind::SliceFromRawPartsBounds,
                    state,
                    C::lt(p.len.clone(), end),
                    format!(
                        "`{callee}` in `{}` ({block}) must satisfy `offset + len <= alloc_len`",
                        self.mfn.name
                    ),
                );
                if let Some(d) = dest {
                    state.vals.insert(
                        d,
                        SymVal::Slice {
                            alloc_id: p.alloc_id,
                            len: len_expr,
                        },
                    );
                }
            } else {
                self.add_refusal(format!(
                    "function `{}` calls `{callee}` on untracked raw pointer in `{block}`",
                    self.mfn.name
                ));
                if let Some(d) = dest {
                    state.vals.remove(&d);
                }
            }
            return;
        }

        // `slice::get_unchecked` / `slice::get_unchecked_mut`
        if (callee.ends_with("::get_unchecked") || callee.ends_with("::get_unchecked_mut"))
            && call.args.len() == 2
        {
            let slice_val = self.eval_operand(&call.args[0], state);
            let idx_val = self.eval_operand(&call.args[1], state);
            match (slice_val, idx_val) {
                (Some(SymVal::Slice { len, .. }), Some(SymVal::Int(idx))) => {
                    self.emit_site(
                        block,
                        MirSiteKind::SliceGetUnchecked,
                        state,
                        C::le(len, idx),
                        format!(
                            "`{callee}` in `{}` ({block}) must satisfy `idx < slice_len`",
                            self.mfn.name
                        ),
                    );
                    if let Some(d) = dest {
                        state.vals.insert(d, SymVal::SafeRef);
                    }
                }
                _ => {
                    self.add_refusal(format!(
                        "function `{}` calls `{callee}` with unsupported slice or non-scalar index in `{block}`",
                        self.mfn.name
                    ));
                    if let Some(d) = dest {
                        state.vals.remove(&d);
                    }
                }
            }
            return;
        }

        // Unsupported unsafe `ptr::` intrinsics -> refuse fail-closed!
        if callee.ends_with("::ptr::copy")
            || callee.ends_with("::ptr::swap")
            || callee.ends_with("::ptr::swap_nonoverlapping")
            || callee.ends_with("::ptr::replace")
            || callee.ends_with("::ptr::drop_in_place")
        {
            self.add_refusal(format!(
                "function `{}` calls unsupported raw-pointer operation `{callee}` in `{block}`",
                self.mfn.name
            ));
            if let Some(d) = dest {
                state.vals.remove(&d);
            }
            return;
        }

        // Slice `.len()` call (handy for synthetic MIR or uninlined calls).
        if callee.ends_with("::len") && call.args.len() == 1 {
            if let Some(d) = dest {
                if let Some(SymVal::Slice { len, .. }) = self.eval_operand(&call.args[0], state) {
                    state.vals.insert(d, SymVal::Int(len));
                    return;
                }
            }
        }

        // Other calls: assign fresh unconstrained value for integer outputs; drop raw pointer tracking.
        if let Some(d) = dest {
            match self.local_kinds.get(&d).cloned() {
                Some(MirType::UInt { width }) => {
                    let v = self.fresh_var("call");
                    if let Some(max_v) = uint_upper_bound(width) {
                        self.domain_hyps.push(C::le(E::var(&v), E::konst(max_v)));
                    }
                    state.vals.insert(d, SymVal::Int(E::var(v)));
                }
                _ => {
                    state.vals.remove(&d);
                }
            }
        }
    }

    fn eval_operand(&self, raw: &str, state: &PathState) -> Option<SymVal> {
        let s = raw.trim();
        let inner = s
            .strip_prefix("copy ")
            .or_else(|| s.strip_prefix("move "))
            .unwrap_or(s)
            .trim();

        if let Some(c) = inner.strip_prefix("const ") {
            return parse_mir_const(c.trim());
        }

        if let Some(idx) = parse_local_index(inner) {
            return state.vals.get(&idx).cloned();
        }

        if let Some((base_idx, field_idx)) = parse_tuple_field_operand(s) {
            if let Some(SymVal::CheckedOp { op, lhs, rhs, .. }) = state.vals.get(&base_idx) {
                if field_idx == 0 {
                    let e = match op {
                        CheckedBinOp::Add => E::add(lhs.clone(), rhs.clone()),
                        CheckedBinOp::Sub => E::sub(lhs.clone(), rhs.clone()),
                    };
                    return Some(SymVal::Int(e));
                }
            }
        }

        None
    }

    fn eval_operand_as_int(&self, raw: &str, state: &PathState) -> Option<E> {
        match self.eval_operand(raw, state) {
            Some(SymVal::Int(e)) => Some(e),
            _ => None,
        }
    }

    fn eval_operand_as_int_or_fresh(
        &mut self,
        raw: &str,
        state: &PathState,
        prefix: &str,
    ) -> E {
        if let Some(e) = self.eval_operand_as_int(raw, state) {
            e
        } else {
            E::var(self.fresh_var(prefix))
        }
    }
}

// =================================================================================================
// MIR Syntax Helpers
// =================================================================================================

fn uint_upper_bound(width: u8) -> Option<u64> {
    match width {
        8 => Some(u8::MAX as u64),
        16 => Some(u16::MAX as u64),
        32 => Some(u32::MAX as u64),
        _ => None,
    }
}

fn split_assignment(stmt: &str) -> Option<(&str, &str)> {
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    let mut in_str = false;
    let bytes = stmt.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'(' => paren += 1,
            b')' => paren -= 1,
            b'[' => bracket += 1,
            b']' => bracket -= 1,
            b'<' => angle += 1,
            b'>' => {
                if i > 0 && bytes[i - 1] != b'-' && angle > 0 {
                    angle -= 1;
                }
            }
            b'=' if paren == 0 && bracket == 0 && angle == 0 => {
                let prev = if i > 0 { bytes[i - 1] } else { 0 };
                let next = if i + 1 < bytes.len() { bytes[i + 1] } else { 0 };
                if prev != b'=' && prev != b'!' && prev != b'<' && prev != b'>' && next != b'=' && next != b'>' {
                    return Some((&stmt[..i], &stmt[i + 1..]));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn parse_deref_local(s: &str) -> Option<usize> {
    let t = s.trim();
    let inner = t
        .strip_prefix('(')
        .and_then(|x| x.strip_suffix(')'))
        .unwrap_or(t)
        .trim();
    let ptr_tok = inner.strip_prefix('*')?.trim();
    parse_local_index(ptr_tok)
}

fn parse_deref_operand(rhs: &str) -> Option<usize> {
    let s = rhs.trim();
    let inner = s
        .strip_prefix("copy ")
        .or_else(|| s.strip_prefix("move "))
        .unwrap_or(s)
        .trim();
    parse_deref_local(inner)
}

fn parse_tuple_field_operand(s: &str) -> Option<(usize, usize)> {
    let t = s.trim();
    let inner = t
        .strip_prefix("copy ")
        .or_else(|| t.strip_prefix("move "))
        .unwrap_or(t)
        .trim();
    let unwrapped = inner
        .strip_prefix('(')
        .and_then(|x| x.strip_suffix(')'))
        .unwrap_or(inner)
        .trim();
    let before_type = unwrapped.split(':').next()?.trim();
    let (local_part, field_part) = before_type.split_once('.')?;
    let local_idx = parse_local_index(local_part)?;
    let field_idx = field_part.trim().parse::<usize>().ok()?;
    Some((local_idx, field_idx))
}

fn strip_call_wrapper<'a>(s: &'a str, name: &str) -> Option<&'a str> {
    let rest = s.trim().strip_prefix(name)?.trim();
    rest.strip_prefix('(')?.strip_suffix(')')
}

fn parse_binary_rvalue(rhs: &str) -> Option<(&str, &str, &str)> {
    let s = rhs.trim();
    let open = s.find('(')?;
    if !s.ends_with(')') {
        return None;
    }
    let op = s[..open].trim();
    if !matches!(
        op,
        "Lt" | "Le"
            | "Gt"
            | "Ge"
            | "Eq"
            | "Ne"
            | "Add"
            | "Sub"
            | "AddWithOverflow"
            | "SubWithOverflow"
    ) {
        return None;
    }
    let inner = &s[open + 1..s.len() - 1];
    // Split on the top-level comma inside `Op(a, b)`.
    let mut paren = 0i32;
    for (idx, c) in inner.char_indices() {
        match c {
            '(' => paren += 1,
            ')' => paren -= 1,
            ',' if paren == 0 => {
                return Some((op, inner[..idx].trim(), inner[idx + 1..].trim()));
            }
            _ => {}
        }
    }
    None
}

fn parse_mir_const(raw: &str) -> Option<SymVal> {
    let s = raw.trim();
    if s == "true" {
        return Some(SymVal::Bool(C::true_c()));
    }
    if s == "false" {
        return Some(SymVal::Bool(C::false_c()));
    }
    if s.starts_with('-') {
        return None;
    }
    // Strip integer type suffix like `_usize`, `_u32`, `usize`, `u8`, etc.
    let num_part = if let Some(pos) = s.find(['u', 'i']) {
        let suffix = &s[pos..];
        if matches!(
            suffix,
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
        ) {
            s[..pos].trim_end_matches('_')
        } else {
            return None;
        }
    } else {
        s
    };
    let clean = num_part.replace('_', "");
    if clean.is_empty() || !clean.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let val = clean.parse::<u64>().ok()?;
    Some(SymVal::Int(E::konst(val)))
}

fn extract_target_label(terminator: &str, key: &str) -> Option<String> {
    let pos = terminator.find(key)?;
    let rest = terminator[pos + key.len()..].trim();
    let label: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if label.is_empty() {
        None
    } else {
        Some(label)
    }
}

fn extract_first_call_arg(s: &str, name: &str) -> Option<String> {
    let rest = s.trim().strip_prefix(name)?.trim().strip_prefix('(')?;
    let mut paren = 0i32;
    let mut in_str = false;
    let mut chars = rest.char_indices().peekable();
    while let Some((idx, c)) = chars.next() {
        if in_str {
            if c == '\\' {
                let _ = chars.next();
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '(' => paren += 1,
            ')' => {
                if paren == 0 {
                    return Some(rest[..idx].trim().to_string());
                }
                paren -= 1;
            }
            ',' if paren == 0 => {
                return Some(rest[..idx].trim().to_string());
            }
            _ => {}
        }
    }
    None
}

fn parse_switch_int(term: &str) -> Option<(String, Vec<(String, String)>)> {
    let (head, tail) = term.split_once("->")?;
    let scrutinee = strip_call_wrapper(head.trim(), "switchInt")?.trim().to_string();
    let bracketed = tail.trim().strip_prefix('[')?.strip_suffix(']')?;
    let mut arms = Vec::new();
    for entry in split_top_level_commas(bracketed) {
        if let Some((k, v)) = entry.split_once(':') {
            let key = k.trim().to_string();
            let target = v.trim().to_string();
            if !target.is_empty() {
                arms.push((key, target));
            }
        }
    }
    Some((scrutinee, arms))
}

fn parse_switch_int_key(k: &str) -> Option<u64> {
    let t = k.trim();
    if t == "otherwise" {
        return None;
    }
    if t == "false" {
        return Some(0);
    }
    if t == "true" {
        return Some(1);
    }
    if let Some(SymVal::Int(E::Const { value })) = parse_mir_const(t) {
        return Some(value);
    }
    t.replace('_', "").parse::<u64>().ok()
}

struct MirCall {
    dest: Option<usize>,
    callee: String,
    args: Vec<String>,
    return_bb: Option<String>,
}

fn split_top_level_arrow(s: &str) -> Option<(&str, &str)> {
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    let mut in_str = false;
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'(' => paren += 1,
            b')' => paren -= 1,
            b'[' => bracket += 1,
            b']' => bracket -= 1,
            b'<' => angle += 1,
            b'>' => {
                if i > 0 && bytes[i - 1] != b'-' && angle > 0 {
                    angle -= 1;
                }
            }
            b'-' if bytes[i + 1] == b'>' && paren == 0 && bracket == 0 && angle == 0 => {
                return Some((&s[..i], &s[i + 2..]));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn parse_call_terminator(term: &str) -> Option<MirCall> {
    let (call_part, target_part) = split_top_level_arrow(term)?;
    let (dest, expr_part) = if let Some((lhs, rhs)) = split_assignment(call_part.trim()) {
        (parse_local_index(lhs.trim()), rhs.trim())
    } else {
        (None, call_part.trim())
    };

    // Find argument list `(` at angle-bracket depth 0.
    let mut angle = 0i32;
    let mut open_paren = None;
    for (i, c) in expr_part.char_indices() {
        match c {
            '<' => angle += 1,
            '>' => {
                if angle > 0 {
                    angle -= 1;
                }
            }
            '(' if angle == 0 => {
                open_paren = Some(i);
                break;
            }
            _ => {}
        }
    }
    let open = open_paren?;
    if !expr_part.ends_with(')') {
        return None;
    }
    let callee = expr_part[..open].trim().to_string();
    let args_str = &expr_part[open + 1..expr_part.len() - 1];
    let args = split_top_level_commas(args_str);

    let t_trim = target_part.trim();
    let return_bb = if let Some(lbl) = extract_target_label(t_trim, "return:") {
        Some(lbl)
    } else if t_trim.starts_with("bb") {
        let lbl: String = t_trim
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if lbl.is_empty() { None } else { Some(lbl) }
    } else {
        None
    };

    Some(MirCall {
        dest,
        callee,
        args,
        return_bb,
    })
}

/// Strip generic parameter lists (`::<...>`, `<impl ...>`) from a MIR callee path so we can match
/// canonical Rust std/core paths cleanly.
fn normalize_callee(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0usize;
    let mut angle = 0i32;

    while i < chars.len() {
        if chars[i] == '<' {
            // Strip `::<...>` or `<impl ...>::` cleanly.
            angle += 1;
            i += 1;
            continue;
        }
        if chars[i] == '>' && angle > 0 {
            angle -= 1;
            i += 1;
            continue;
        }
        if angle == 0 {
            out.push(chars[i]);
        }
        i += 1;
    }

    // Collapse repeated `::::` left behind by stripping `<impl ...>` segments and trim trailing `::`.
    while out.contains("::::") {
        out = out.replace("::::", "::");
    }
    out.trim().trim_matches(':').to_string()
}

// =================================================================================================
// Public Entry Points
// =================================================================================================

/// Pure in-memory Stage-2 MIR parser, path-sensitive single-allocation symbolic executor, and
/// `gdp-wired-kernel` (`prove_qf_goal`) verifier with explicit [`MirCheckOptions`].
pub fn check_mir_text_with_options(mir: &str, opts: &MirCheckOptions) -> MirSafetyReport {
    let assumptions = mir_safety_assumptions();
    let parsed_fns = parse_mir_functions(mir);

    let mut functions_analyzed = Vec::with_capacity(parsed_fns.len());
    let mut sites = Vec::new();
    let mut refusals = Vec::new();
    let mut site_counter = 0usize;

    for mfn in &parsed_fns {
        functions_analyzed.push(mfn.name.clone());
        let mut exec = MirFnExecutor::new(mfn, opts, &mut sites, &mut refusals, &mut site_counter);
        exec.run();
    }

    // Deduplicate refusals deterministically while preserving order.
    let mut seen_refusals = BTreeSet::new();
    refusals.retain(|r| seen_refusals.insert(r.clone()));

    let mut results = Vec::with_capacity(sites.len());
    for site in sites {
        let verdict = prove_qf_goal(&site.obligation_goal);
        let status = if verdict.proven && verdict.checked {
            SiteStatus::Proven
        } else if verdict.stuck.as_deref() == Some("sat") {
            SiteStatus::Broken
        } else if verdict.stuck.as_deref() == Some("refused") {
            SiteStatus::Refused
        } else {
            SiteStatus::Unproven
        };
        results.push(MirSiteResult {
            site,
            status,
            verdict: Some(verdict),
        });
    }

    let all_proven =
        refusals.is_empty() && results.iter().all(|r| r.status == SiteStatus::Proven);

    MirSafetyReport {
        functions_analyzed,
        results,
        refusals,
        assumptions,
        compile_errors: Vec::new(),
        all_proven,
    }
}

/// Pure in-memory Stage-2 MIR parser, single-allocation symbolic executor, and
/// `gdp-wired-kernel` (`prove_qf_goal`) verifier using default [`MirCheckOptions`].
pub fn check_mir_text(mir: &str) -> MirSafetyReport {
    check_mir_text_with_options(mir, &MirCheckOptions::default())
}

/// End-to-end Stage-2 verifier with explicit [`MirCheckOptions`]: invokes stable `rustc --emit=mir`
/// on `source`, fails closed on any compilation/borrow-check error, and otherwise verifies the
/// emitted MIR with [`check_mir_text_with_options`].
pub fn check_rust_mir_safety_with_options(
    source: &str,
    opts: &MirCheckOptions,
) -> MirSafetyReport {
    match emit_mir_for_rust_source(source) {
        Ok(mir) => check_mir_text_with_options(&mir, opts),
        Err(compile_errors) => MirSafetyReport {
            functions_analyzed: Vec::new(),
            results: Vec::new(),
            refusals: Vec::new(),
            assumptions: mir_safety_assumptions(),
            compile_errors,
            all_proven: false,
        },
    }
}

/// End-to-end Stage-2 verifier: invokes stable `rustc --emit=mir` on `source`, fails closed on
/// any compilation/borrow-check error, and otherwise verifies the emitted MIR with
/// [`check_mir_text`].
pub fn check_rust_mir_safety(source: &str) -> MirSafetyReport {
    check_rust_mir_safety_with_options(source, &MirCheckOptions::default())
}
