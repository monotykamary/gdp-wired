//! Transitive Effect Inference & Purity / Allocation-Budget Auditing through Stable
//! `rustc --emit=mir` (`gdp-wired/effect_mir`).
//!
//! Compiles Rust source via [`crate::unsafe_mir::emit_mir_for_rust_source`] (stable
//! `rustc --crate-type=lib --edition=2021 --emit=mir -o - -`), extracts source-level metadata
//! (`extern` foreign function blocks, `static` / `static mut` declarations, `unsafe fn`
//! signatures, and `/// effects:` / `/// forbid_effects:` / `/// no_alloc` / `/// budget:`
//! doc-comment policies) via `syn 2`, parses the emitted MIR call graph, and computes an
//! iterative fixed-point transitive closure over a fail-closed [`EffectKind`] lattice with
//! shortest concrete call-chain [`EffectWitness`]es and a canonical SHA-256 `effect_digest`.

use crate::emit_rs::sha256_hex;
use crate::unsafe_mir::emit_mir_for_rust_source;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use syn::visit::Visit;

// =================================================================================================
// Public Types & Effect Lattice
// =================================================================================================

/// Shared fail-closed effect lattice inferred from stable `rustc --emit=mir`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum EffectKind {
    /// Filesystem I/O (`std::fs`, `File`, `Path` metadata / `read_dir` / `exists`).
    Fs,
    /// Networking (`std::net`, `TcpStream`, `UdpSocket`, `TcpListener`, `ToSocketAddrs`).
    Net,
    /// Heap allocation (`alloc::*`, `exchange_malloc`, `Box::new`, `Vec::push`/`reserve`/`with_capacity`,
    /// `String::from`/`push_str`/`to_string`, `format!`, `BTreeMap`, `HashMap`).
    Alloc,
    /// Nondeterminism: clocks, randomness, env, process, thread, `HashMap` `RandomState`
    /// (`std::time`, `std::env`, `std::process`, `std::thread`, `rand::`).
    Nondet,
    /// Foreign Function Interface (`extern "C"` / foreign blocks / `libc::*` calls).
    Ffi,
    /// Unsafe operations: raw pointer deref/cast/offset, `Transmute`, inline `asm!`, `unsafe fn` calls.
    UnsafeOp,
    /// Global or synchronized mutable state (`static mut`, `Atomic*`, `Mutex`/`RwLock`/`OnceLock`/`LazyLock`, `thread_local!`).
    GlobalState,
    /// Runtime panics (`core::panicking::*`, `assert(...)` terminators, `unwrap`/`expect`/`panic!`).
    Panic,
    /// Standard I/O streams (`std::io::_print`, `_eprint`, `stdin`/`stdout`/`stderr`).
    IoStd,
    /// Fail-closed default: opaque external call not in the curated pure `core`/`std` allowlist,
    /// `dyn Trait` dynamic dispatch, generic trait dispatch, or function-pointer call.
    UnknownCall,
}

impl EffectKind {
    /// All effect variants in canonical lattice order.
    pub const ALL: [EffectKind; 10] = [
        EffectKind::Fs,
        EffectKind::Net,
        EffectKind::Alloc,
        EffectKind::Nondet,
        EffectKind::Ffi,
        EffectKind::UnsafeOp,
        EffectKind::GlobalState,
        EffectKind::Panic,
        EffectKind::IoStd,
        EffectKind::UnknownCall,
    ];

    /// Canonical lowercase identifier for this effect kind.
    pub fn as_str(&self) -> &'static str {
        match self {
            EffectKind::Fs => "fs",
            EffectKind::Net => "net",
            EffectKind::Alloc => "alloc",
            EffectKind::Nondet => "nondet",
            EffectKind::Ffi => "ffi",
            EffectKind::UnsafeOp => "unsafe",
            EffectKind::GlobalState => "global_state",
            EffectKind::Panic => "panic",
            EffectKind::IoStd => "io_std",
            EffectKind::UnknownCall => "unknown",
        }
    }

    /// Parse an effect kind from a name or common alias (case-insensitive).
    pub fn from_str_name(s: &str) -> Option<Self> {
        let norm = s.trim().to_ascii_lowercase();
        match norm.as_str() {
            "fs" | "filesystem" => Some(EffectKind::Fs),
            "net" | "network" | "networking" => Some(EffectKind::Net),
            "alloc" | "heap" | "heap_alloc" => Some(EffectKind::Alloc),
            "nondet" | "nondeterministic" | "non_det" => Some(EffectKind::Nondet),
            "ffi" | "foreign" => Some(EffectKind::Ffi),
            "unsafe" | "unsafe_op" | "unsafeop" => Some(EffectKind::UnsafeOp),
            "global_state" | "global" | "globalstate" | "static" => Some(EffectKind::GlobalState),
            "panic" | "panicking" => Some(EffectKind::Panic),
            "io_std" | "stdio" | "iostd" | "std_io" => Some(EffectKind::IoStd),
            "unknown" | "unknown_call" | "unknowncall" => Some(EffectKind::UnknownCall),
            _ => None,
        }
    }

    /// Whether this effect breaks determinism under `EffectPolicy::require_deterministic`.
    pub fn breaks_determinism(self) -> bool {
        matches!(
            self,
            EffectKind::Nondet
                | EffectKind::Fs
                | EffectKind::Net
                | EffectKind::Ffi
                | EffectKind::GlobalState
                | EffectKind::UnknownCall
        )
    }
}

impl fmt::Display for EffectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Shortest concrete call-chain witness explaining why a function inferred an [`EffectKind`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectWitness {
    pub effect: EffectKind,
    pub callee: String,
    pub call_chain: Vec<String>,
    pub block: String,
    pub reason: String,
}

/// Policy and budget rules enforced across analyzed MIR functions.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectPolicy {
    /// If `Some`, any transitive effect outside `allowed` is a violation (unless exempted by
    /// `allow_panic` for [`EffectKind::Panic`]).
    pub allowed: Option<BTreeSet<EffectKind>>,
    /// Explicit blocklist of forbidden effects.
    pub forbidden: BTreeSet<EffectKind>,
    /// Convenience override: when enforcing `/// effects: pure` or an allowlist, strict `pure`
    /// forbids [`EffectKind::Panic`] too unless `allow_panic` is `true` or `Panic` is explicitly
    /// listed in the allowlist.
    pub allow_panic: bool,
    /// Forbids [`EffectKind::Alloc`].
    pub require_no_alloc: bool,
    /// Forbids `Nondet`, `Fs`, `Net`, `Ffi`, `GlobalState`, and `UnknownCall`.
    pub require_deterministic: bool,
    /// Forbids [`EffectKind::Ffi`].
    pub require_no_ffi: bool,
}

impl EffectPolicy {
    /// Require every analyzed function to be strictly pure (zero effects, including no panics).
    pub fn strict_pure() -> Self {
        Self {
            allowed: Some(BTreeSet::new()),
            ..Self::default()
        }
    }

    /// Require every analyzed function to be free of heap allocations (`EffectKind::Alloc`).
    pub fn no_alloc() -> Self {
        Self {
            require_no_alloc: true,
            ..Self::default()
        }
    }

    /// Require every analyzed function to be deterministic.
    pub fn deterministic() -> Self {
        Self {
            require_deterministic: true,
            ..Self::default()
        }
    }

    /// Require every analyzed function to perform no FFI calls.
    pub fn no_ffi() -> Self {
        Self {
            require_no_ffi: true,
            ..Self::default()
        }
    }
}

/// A policy or doc-comment effect violation found on a specific function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectViolation {
    pub function: String,
    pub effect: EffectKind,
    pub source: String,
    pub witness: Option<EffectWitness>,
    pub message: String,
}

/// Inferred direct and transitive effects, witnesses, annotations, and digest for one function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnEffectSummary {
    pub name: String,
    pub direct_effects: BTreeSet<EffectKind>,
    pub transitive_effects: BTreeSet<EffectKind>,
    pub callees: Vec<String>,
    pub witnesses: Vec<EffectWitness>,
    pub declared_allowed: Option<BTreeSet<EffectKind>>,
    pub declared_forbidden: BTreeSet<EffectKind>,
    pub is_pure: bool,
    pub is_no_alloc: bool,
    pub is_deterministic: bool,
    pub effect_digest: String,
}

/// Complete MIR effect-inference and policy-auditing report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirEffectReport {
    pub functions: BTreeMap<String, FnEffectSummary>,
    pub violations: Vec<EffectViolation>,
    pub compile_errors: Vec<String>,
    pub assumptions: Vec<String>,
    pub all_clean: bool,
}

/// Explicit, auditable assumptions of the stable `rustc --emit=mir` effect inference engine.
pub fn effect_mir_assumptions() -> Vec<String> {
    vec![
        "Rust source is compiled via stable `rustc --crate-type=lib --edition=2021 --emit=mir`; any syntax, type, or borrow-checker error fails closed in `compile_errors` with `all_clean = false`.".into(),
        "Call classification is fail-closed: any unrecognized external symbol, indirect function-pointer call, `dyn Trait` vtable dispatch, or opaque generic trait call is conservatively classified as `EffectKind::UnknownCall`.".into(),
        "A curated allowlist of known-pure `core::`/`std::` primitives and combinators (wrapping/saturating/checked arithmetic, non-panicking slice/str/Option/Result inspection, `mem::swap`/`replace`/`take`/`size_of`, pure `cmp::min`/`max`, `Duration` constructors, and formatting argument staging) is treated as effect-free, while higher-order local closures (`{closure@...}`) passed to combinators are linked into the call graph so closure effects propagate soundly.".into(),
        "Foreign `extern` blocks, `unsafe fn` declarations, `static`/`static mut` items, and doc-comment policies (`/// effects:`, `/// forbid_effects:`, `/// no_alloc`, `/// budget: max_heap_allocs = 0`) are extracted via `syn 2` when analyzing Rust source; in MIR-only mode (`analyze_mir_effects`), foreign symbols without `libc::` prefixes fail closed as `UnknownCall`.".into(),
        "Compiler-synthesized alignment/null-pointer UB debug checks (`misaligned pointer dereference` / `null pointer dereference occurred`) and compiler-internal `BoxDerefTransmute` (`vec![]` lowering) are distinguished from user `UnsafeOp`/`Panic` effects, while all overflow, bounds, division, `unwrap`/`expect`, and explicit `panic!` checks are tracked as `EffectKind::Panic`.".into(),
        "Transitive effect closure is computed to an exact fixed point over local crate call edges (handling direct and mutual recursion), retaining a shortest concrete call-chain `EffectWitness` per `(function, effect)` and hashing the sorted transitive effect set with SHA-256 into `effect_digest` for incremental proof invalidation.".into(),
    ]
}

// =================================================================================================
// Public Entry Points
// =================================================================================================

/// Compile `source` with stable `rustc --emit=mir` and infer transitive effects with the default
/// [`EffectPolicy`] (enforcing any per-function doc-comment effect annotations).
pub fn analyze_rust_effects(source: &str) -> MirEffectReport {
    analyze_rust_effects_with_policy(source, &EffectPolicy::default())
}

/// Compile `source` with stable `rustc --emit=mir`, extract `syn 2` metadata/annotations, and
/// audit all functions against both doc-comment policies and `policy`.
pub fn analyze_rust_effects_with_policy(source: &str, policy: &EffectPolicy) -> MirEffectReport {
    let source_meta = extract_source_metadata(source);
    match emit_mir_for_rust_source(source) {
        Ok(mir) => analyze_mir_with_metadata(&mir, &source_meta, policy),
        Err(compile_errors) => MirEffectReport {
            functions: BTreeMap::new(),
            violations: Vec::new(),
            compile_errors,
            assumptions: effect_mir_assumptions(),
            all_clean: false,
        },
    }
}

/// Analyze raw MIR text directly against `policy` without invoking `rustc`.
pub fn analyze_mir_effects(mir_text: &str, policy: &EffectPolicy) -> MirEffectReport {
    analyze_mir_with_metadata(mir_text, &SourceMetadata::default(), policy)
}

// =================================================================================================
// `syn 2` Source Metadata & Doc-Comment Policy Extractor
// =================================================================================================

#[derive(Clone, Debug, Default)]
struct FnDocAnnotation {
    declared_allowed: Option<BTreeSet<EffectKind>>,
    declared_forbidden: BTreeSet<EffectKind>,
}

impl FnDocAnnotation {
    fn is_empty(&self) -> bool {
        self.declared_allowed.is_none() && self.declared_forbidden.is_empty()
    }
}

#[derive(Clone, Debug, Default)]
struct SourceMetadata {
    extern_fns: BTreeSet<String>,
    unsafe_fns: BTreeSet<String>,
    static_muts: BTreeSet<String>,
    statics: BTreeSet<String>,
    /// Keyed by exact qualified path (`mod::fn`, `Type::method`) and unambiguous short name (`fn`).
    fn_annotations: BTreeMap<String, FnDocAnnotation>,
    /// Tracks how many free/mod functions share a short name so we only alias unique names.
    short_fn_counts: BTreeMap<String, usize>,
    short_fn_annotations: BTreeMap<String, FnDocAnnotation>,
    short_unsafe_fns: BTreeSet<String>,
}

struct MetadataVisitor {
    mod_path: Vec<String>,
    meta: SourceMetadata,
}

impl MetadataVisitor {
    fn qualified(&self, name: &str) -> String {
        if self.mod_path.is_empty() {
            name.to_string()
        } else {
            format!("{}::{name}", self.mod_path.join("::"))
        }
    }
}

impl<'ast> Visit<'ast> for MetadataVisitor {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        self.mod_path.push(node.ident.to_string());
        syn::visit::visit_item_mod(self, node);
        self.mod_path.pop();
    }

    fn visit_item_foreign_mod(&mut self, node: &'ast syn::ItemForeignMod) {
        for item in &node.items {
            if let syn::ForeignItem::Fn(ffn) = item {
                let short = ffn.sig.ident.to_string();
                let qual = self.qualified(&short);
                self.meta.extern_fns.insert(short);
                self.meta.extern_fns.insert(qual);
            }
        }
    }

    fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
        let short = node.ident.to_string();
        let qual = self.qualified(&short);
        self.meta.statics.insert(short.clone());
        self.meta.statics.insert(qual.clone());
        if matches!(node.mutability, syn::StaticMutability::Mut(_)) {
            self.meta.static_muts.insert(short);
            self.meta.static_muts.insert(qual);
        }
        syn::visit::visit_item_static(self, node);
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        let short = node.sig.ident.to_string();
        let qual = self.qualified(&short);
        *self.meta.short_fn_counts.entry(short.clone()).or_insert(0) += 1;
        if node.sig.unsafety.is_some() {
            self.meta.unsafe_fns.insert(qual.clone());
            self.meta.short_unsafe_fns.insert(short.clone());
        }
        let ann = parse_doc_annotations(&node.attrs);
        if !ann.is_empty() {
            self.meta.fn_annotations.insert(qual, ann.clone());
            self.meta.short_fn_annotations.insert(short, ann);
        }
        syn::visit::visit_item_fn(self, node);
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let self_ty = extract_syn_type_base(&node.self_ty);
        for item in &node.items {
            if let syn::ImplItem::Fn(m) = item {
                let method = m.sig.ident.to_string();
                let key = if let Some(ref ty) = self_ty {
                    format!("{ty}::{method}")
                } else {
                    method.clone()
                };
                if m.sig.unsafety.is_some() {
                    self.meta.unsafe_fns.insert(key.clone());
                }
                let ann = parse_doc_annotations(&m.attrs);
                if !ann.is_empty() {
                    self.meta.fn_annotations.insert(key, ann);
                }
            }
        }
        syn::visit::visit_item_impl(self, node);
    }
}

fn extract_syn_type_base(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(tp) => tp.path.segments.last().map(|s| s.ident.to_string()),
        syn::Type::Reference(tr) => extract_syn_type_base(&tr.elem),
        syn::Type::Group(tg) => extract_syn_type_base(&tg.elem),
        _ => None,
    }
}

fn extract_source_metadata(source: &str) -> SourceMetadata {
    let Ok(file) = syn::parse_file(source) else {
        return SourceMetadata::default();
    };
    let mut visitor = MetadataVisitor {
        mod_path: Vec::new(),
        meta: SourceMetadata::default(),
    };
    visitor.visit_file(&file);

    // Promote unambiguous short-name annotations & unsafe fn markers (matching rustc's MIR shortening).
    let counts = visitor.meta.short_fn_counts.clone();
    for (short, ann) in visitor.meta.short_fn_annotations.clone() {
        if counts.get(&short).copied().unwrap_or(0) == 1 {
            visitor.meta.fn_annotations.entry(short).or_insert(ann);
        }
    }
    for short in visitor.meta.short_unsafe_fns.clone() {
        if counts.get(&short).copied().unwrap_or(0) == 1 {
            visitor.meta.unsafe_fns.insert(short);
        }
    }
    visitor.meta
}

fn parse_doc_annotations(attrs: &[syn::Attribute]) -> FnDocAnnotation {
    let mut ann = FnDocAnnotation::default();
    for attr in attrs {
        if !attr.path().is_ident("doc") {
            continue;
        }
        let syn::Meta::NameValue(nv) = &attr.meta else {
            continue;
        };
        let syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(lit_str),
            ..
        }) = &nv.value
        else {
            continue;
        };
        for raw_line in lit_str.value().lines() {
            parse_doc_annotation_line(raw_line, &mut ann);
        }
    }
    ann
}

fn parse_doc_annotation_line(raw_line: &str, ann: &mut FnDocAnnotation) {
    let mut line = raw_line.trim();
    if let Some(rest) = line.strip_prefix("- ").or_else(|| line.strip_prefix("* ")) {
        line = rest.trim();
    }
    if line.is_empty() {
        return;
    }

    let lower = line.to_ascii_lowercase();

    // `/// no_alloc` or `/// no_alloc: true`
    if lower == "no_alloc"
        || lower == "no-alloc"
        || lower.starts_with("no_alloc:")
        || lower.starts_with("no_alloc=")
        || lower.starts_with("no_alloc ")
    {
        let disabled = lower.contains("false") || lower.contains("off") || lower.contains("= 0");
        if !disabled {
            ann.declared_forbidden.insert(EffectKind::Alloc);
        }
        return;
    }

    let Some((key_raw, val_raw)) = line.split_once(':') else {
        return;
    };
    let key = key_raw.trim().to_ascii_lowercase();
    let val = val_raw.trim();

    match key.as_str() {
        "effects" | "effect" => {
            let allowed = ann.declared_allowed.get_or_insert_with(BTreeSet::new);
            for raw_tok in val.split([',', ';']) {
                for tok in raw_tok.split_whitespace() {
                    let clean = tok
                        .trim_matches(|c: char| matches!(c, '.' | ';' | '(' | ')' | '`' | '"'));
                    if clean.is_empty() {
                        continue;
                    }
                    match clean.to_ascii_lowercase().as_str() {
                        "pure" | "none" | "total" => {}
                        "pure_panicking" | "pure+panic" => {
                            allowed.insert(EffectKind::Panic);
                        }
                        "no_alloc" | "no-alloc" => {
                            ann.declared_forbidden.insert(EffectKind::Alloc);
                        }
                        other => {
                            if let Some(eff) = EffectKind::from_str_name(other) {
                                allowed.insert(eff);
                            }
                        }
                    }
                }
            }
        }
        "forbid_effects" | "forbid_effect" | "forbid" => {
            for raw_tok in val.split([',', ';']) {
                for tok in raw_tok.split_whitespace() {
                    let clean = tok
                        .trim_matches(|c: char| matches!(c, '.' | ';' | '(' | ')' | '`' | '"'));
                    if clean.is_empty() {
                        continue;
                    }
                    match clean.to_ascii_lowercase().as_str() {
                        "all" | "any" => {
                            for eff in EffectKind::ALL {
                                ann.declared_forbidden.insert(eff);
                            }
                        }
                        other => {
                            if let Some(eff) = EffectKind::from_str_name(other) {
                                ann.declared_forbidden.insert(eff);
                            }
                        }
                    }
                }
            }
        }
        "budget" => {
            for clause in val.split([',', ';']) {
                let clause = clause.trim();
                if let Some((bkey, bval)) = clause.split_once('=') {
                    let bk = bkey.trim().to_ascii_lowercase();
                    let bv = bval.trim().trim_matches(|c: char| matches!(c, '.' | '`'));
                    if matches!(
                        bk.as_str(),
                        "max_heap_allocs" | "heap_allocs" | "max_allocs" | "allocs"
                    ) {
                        if let Ok(0) = bv.parse::<u64>() {
                            ann.declared_forbidden.insert(EffectKind::Alloc);
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

// =================================================================================================
// MIR Text Parser
// =================================================================================================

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
    block_order: Vec<String>,
    blocks: BTreeMap<String, MirBlock>,
}

#[derive(Clone, Debug)]
struct ParsedMir {
    fns: Vec<MirFn>,
    /// Maps MIR `allocN` IDs to their declared `static` item name (from `allocN (static: NAME, ...)`).
    alloc_statics: BTreeMap<String, String>,
}

/// Update brace depth across a line, ignoring `{` and `}` inside double-quoted strings and comments.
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

/// Split top-level comma-separated items while respecting `()`, `[]`, `{}`, `<>`, and strings.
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
    let after_fn = h.strip_prefix("pub fn ").or_else(|| h.strip_prefix("fn "))?;

    // Find the parameter list `(` at angle-bracket and brace depth 0.
    let mut angle = 0i32;
    let mut brace = 0i32;
    let mut open_paren = None;
    for (i, c) in after_fn.char_indices() {
        match c {
            '<' => angle += 1,
            '>' => {
                if angle > 0 {
                    angle -= 1;
                }
            }
            '{' => brace += 1,
            '}' => {
                if brace > 0 {
                    brace -= 1;
                }
            }
            '(' if angle == 0 && brace == 0 => {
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

fn parse_alloc_static_header(line: &str) -> Option<(String, String)> {
    // Format: `alloc1 (static: COUNTER, size: 8, align: 8) {`
    let rest = line.strip_prefix("alloc")?;
    let digits_len = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if digits_len == 0 {
        return None;
    }
    let alloc_id = format!("alloc{}", &rest[..digits_len]);
    let after_static = rest[digits_len..].split_once("(static:")?.1;
    let static_name = after_static.split([',', ')']).next()?.trim();
    if static_name.is_empty() {
        None
    } else {
        Some((alloc_id, static_name.to_string()))
    }
}

fn parse_mir_text(mir: &str) -> ParsedMir {
    let lines: Vec<&str> = mir.lines().collect();
    let mut fns = Vec::new();
    let mut alloc_statics = BTreeMap::new();
    let mut i = 0usize;

    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            i += 1;
            continue;
        }

        // Capture `allocN (static: NAME, ...)` metadata blocks.
        if trimmed.starts_with("alloc") {
            if let Some((alloc_id, static_name)) = parse_alloc_static_header(trimmed) {
                alloc_statics.insert(alloc_id, static_name);
            }
            let mut depth = scan_brace_delta(trimmed);
            i += 1;
            while i < lines.len() && depth > 0 {
                depth += scan_brace_delta(lines[i]);
                i += 1;
            }
            continue;
        }

        // Skip `const ...` and `static ...` items cleanly.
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

        // Skip any other top-level braced item (e.g. promoted constants like `TL::{constant#0}: ... = {`).
        let mut depth = scan_brace_delta(trimmed);
        i += 1;
        while i < lines.len() && depth > 0 {
            depth += scan_brace_delta(lines[i]);
            i += 1;
        }
    }

    ParsedMir { fns, alloc_statics }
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
    let mut block_order: Vec<String> = Vec::new();
    let mut blocks: BTreeMap<String, MirBlock> = BTreeMap::new();

    let mut i = 1usize;
    let body_end = lines.len().saturating_sub(1);

    while i < body_end {
        let trimmed = lines[i].trim();
        if trimmed.is_empty() || trimmed.starts_with("//") || trimmed == "}" {
            i += 1;
            continue;
        }

        if (trimmed.starts_with("scope ") && trimmed.ends_with('{'))
            || trimmed.starts_with("debug ")
        {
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
            block_order.push(label.clone());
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
        block_order,
        blocks,
    })
}

// =================================================================================================
// MIR Expression & Terminator Parsing Helpers
// =================================================================================================

struct MirCall {
    dest_place: Option<String>,
    dest_local: Option<usize>,
    callee: String,
    args: Vec<String>,
}

fn split_assignment(stmt: &str) -> Option<(&str, &str)> {
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    let mut brace = 0i32;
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
            b'{' => brace += 1,
            b'}' => brace -= 1,
            b'<' => angle += 1,
            b'>' => {
                if i > 0 && bytes[i - 1] != b'-' && angle > 0 {
                    angle -= 1;
                }
            }
            b'=' if paren == 0 && bracket == 0 && angle == 0 && brace == 0 => {
                let prev = if i > 0 { bytes[i - 1] } else { 0 };
                let next = if i + 1 < bytes.len() { bytes[i + 1] } else { 0 };
                if prev != b'='
                    && prev != b'!'
                    && prev != b'<'
                    && prev != b'>'
                    && next != b'='
                    && next != b'>'
                {
                    return Some((&stmt[..i], &stmt[i + 1..]));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn split_top_level_arrow(s: &str) -> Option<(&str, &str)> {
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    let mut brace = 0i32;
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
            b'{' => brace += 1,
            b'}' => brace -= 1,
            b'<' => angle += 1,
            b'>' => {
                if i > 0 && bytes[i - 1] != b'-' && angle > 0 {
                    angle -= 1;
                }
            }
            b'-' if bytes[i + 1] == b'>'
                && paren == 0
                && bracket == 0
                && angle == 0
                && brace == 0 =>
            {
                return Some((&s[..i], &s[i + 2..]));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn parse_call_terminator(term: &str) -> Option<MirCall> {
    let (call_part, _target_part) = split_top_level_arrow(term)?;
    let (dest_place, dest_local, expr_part) =
        if let Some((lhs, rhs)) = split_assignment(call_part.trim()) {
            let lhs_trim = lhs.trim();
            (
                Some(lhs_trim.to_string()),
                parse_local_index(lhs_trim),
                rhs.trim(),
            )
        } else {
            (None, None, call_part.trim())
        };

    // Find argument list `(` at angle-bracket and brace depth 0.
    let mut angle = 0i32;
    let mut brace = 0i32;
    let mut open_paren = None;
    for (i, c) in expr_part.char_indices() {
        match c {
            '<' => angle += 1,
            '>' => {
                if angle > 0 {
                    angle -= 1;
                }
            }
            '{' => brace += 1,
            '}' => {
                if brace > 0 {
                    brace -= 1;
                }
            }
            '(' if angle == 0 && brace == 0 => {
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
    if callee.is_empty() {
        return None;
    }
    let args_str = &expr_part[open + 1..expr_part.len() - 1];
    let args = split_top_level_commas(args_str);

    Some(MirCall {
        dest_place,
        dest_local,
        callee,
        args,
    })
}

/// Strip turbofish generic arguments (`::<...>`) and `<impl ...>` segments from a MIR callee path,
/// while preserving outer `<Self as Trait>::method` structure when calling `split_ufcs_callee`.
fn strip_all_generics(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0usize;
    let mut angle = 0i32;
    while i < chars.len() {
        if chars[i] == '<' {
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
    while out.contains("::::") {
        out = out.replace("::::", "::");
    }
    out.trim().trim_matches(':').to_string()
}

/// Parse `<SelfTy as TraitPath>::method` (stripping trailing turbofish on `method`).
fn parse_ufcs_callee(raw: &str) -> Option<(String, String, String)> {
    let trimmed = raw.trim();
    if !trimmed.starts_with('<') {
        return None;
    }
    let mut angle = 0i32;
    let mut close_idx = None;
    for (i, c) in trimmed.char_indices() {
        match c {
            '<' => angle += 1,
            '>' => {
                angle -= 1;
                if angle == 0 {
                    close_idx = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close_idx?;
    let inside = &trimmed[1..close];
    let after = trimmed[close + 1..].strip_prefix("::")?;
    let method = strip_all_generics(after);

    // Split `inside` on top-level ` as `.
    let mut depth = 0i32;
    let mut brace = 0i32;
    let bytes = inside.as_bytes();
    let mut as_pos = None;
    let mut i = 0usize;
    while i + 4 <= bytes.len() {
        match bytes[i] {
            b'<' | b'(' | b'[' => depth += 1,
            b'>' | b')' | b']' => {
                if depth > 0 {
                    depth -= 1;
                }
            }
            b'{' => brace += 1,
            b'}' => {
                if brace > 0 {
                    brace -= 1;
                }
            }
            b' ' if depth == 0 && brace == 0 && &bytes[i..i + 4] == b" as " => {
                as_pos = Some(i);
                break;
            }
            _ => {}
        }
        i += 1;
    }
    let pos = as_pos?;
    let self_ty = inside[..pos].trim().to_string();
    let trait_path = strip_all_generics(inside[pos + 4..].trim());
    Some((self_ty, trait_path, method))
}

/// Strip leading `&`, `&mut `, lifetimes, and trailing generics to obtain a base type identifier
/// (e.g. `&'a mut Foo<u64>` -> `Foo`, `std::vec::Vec<u8>` -> `std::vec::Vec`).
fn extract_base_type_path(raw_ty: &str) -> String {
    let mut s = raw_ty.trim();
    loop {
        if let Some(rest) = s.strip_prefix("&mut ") {
            s = rest.trim();
        } else if let Some(rest) = s.strip_prefix('&') {
            s = rest.trim();
            if s.starts_with('\'') {
                let end = s
                    .find(|c: char| c.is_whitespace())
                    .unwrap_or(s.len());
                s = s[end..].trim();
                if let Some(rest_mut) = s.strip_prefix("mut ") {
                    s = rest_mut.trim();
                }
            }
        } else {
            break;
        }
    }
    strip_all_generics(s)
}

fn short_type_name(base_path: &str) -> &str {
    base_path.rsplit("::").next().unwrap_or(base_path)
}

fn is_raw_ptr_type(ty: &str) -> bool {
    let t = ty.trim();
    t.starts_with("*const ") || t.starts_with("*mut ")
}

fn is_raw_ptr_local(mfn: &MirFn, idx: usize) -> bool {
    mfn.local_types
        .get(&idx)
        .map(|ty| is_raw_ptr_type(ty))
        .unwrap_or(false)
}

/// Extract all `{closure@...}` type strings occurring anywhere in `text` (outside string literals).
fn extract_closure_tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if text[i..].starts_with("{closure@") {
            let mut depth = 0i32;
            let start = i;
            while i < bytes.len() {
                if bytes[i] == b'{' {
                    depth += 1;
                } else if bytes[i] == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        out.push(text[start..=i].to_string());
                        i += 1;
                        break;
                    }
                }
                i += 1;
            }
            continue;
        }
        i += 1;
    }
    out
}

/// Find all `(*_<digits>)` local indices appearing outside string literals in `text`.
fn extract_deref_local_indices(text: &str) -> Vec<usize> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut in_str = false;
    while i + 3 < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if bytes[i] == b'(' && bytes[i + 1] == b'*' && bytes[i + 2] == b'_' {
            let start = i + 3;
            let mut end = start;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if end > start && end < bytes.len() && bytes[end] == b')' {
                if let Ok(idx) = text[start..end].parse::<usize>() {
                    out.push(idx);
                }
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Find all `const {alloc<digits>:` references outside string literals in `text`.
fn extract_const_alloc_ids(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if text[i..].starts_with("const {alloc") {
            let start = i + "const {".len();
            let mut end = start + "alloc".len();
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if end > start + "alloc".len() && end < bytes.len() && bytes[end] == b':' {
                out.push(text[start..end].to_string());
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Check if `text` contains a `&raw mut <STATIC>` or `&raw const <STATIC>` addressing a static
/// identifier (not a MIR local `_n` or deref `(*_n)`).
fn extract_raw_static_refs(text: &str, meta: &SourceMetadata) -> Vec<String> {
    let mut out = Vec::new();
    for needle in ["&raw mut ", "&raw const "] {
        let mut search = text;
        while let Some(pos) = search.find(needle) {
            let after = search[pos + needle.len()..].trim_start();
            let ident: String = after
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == ':')
                .collect();
            if !ident.is_empty()
                && !ident.starts_with('_')
                && (meta.static_muts.contains(&ident)
                    || meta.statics.contains(&ident)
                    || ident.chars().all(|c| c.is_ascii_uppercase() || c == '_' || c.is_ascii_digit() || c == ':'))
            {
                out.push(ident);
            }
            search = &search[pos + needle.len()..];
        }
    }
    out
}

fn block_is_rustc_ptr_ub_check(block: &MirBlock) -> bool {
    let t = block.terminator.trim();
    t.starts_with("assert(")
        && (t.contains("misaligned pointer dereference")
            || t.contains("null pointer dereference occurred"))
}

fn stmt_is_rustc_auto_ptr_check_cast(stmt: &str) -> bool {
    let s = stmt.trim();
    s.ends_with("as *const () (PtrToPtr)") || s.ends_with("as usize (Transmute)")
}

fn extract_assert_message(term: &str) -> String {
    let mut in_str = false;
    let mut start = None;
    let mut chars = term.char_indices().peekable();
    while let Some((idx, c)) = chars.next() {
        if in_str {
            if c == '\\' {
                let _ = chars.next();
            } else if c == '"' {
                if let Some(st) = start {
                    return term[st + 1..idx].to_string();
                }
            }
        } else if c == '"' {
            in_str = true;
            start = Some(idx);
        }
    }
    "runtime assertion".to_string()
}

// =================================================================================================
// Curated Effectful & Known-Pure `core` / `std` / `alloc` Classification
// =================================================================================================

fn is_primitive_or_pure_core_self(self_ty: &str) -> bool {
    let s = self_ty.trim();
    let inner = s
        .strip_prefix("&mut ")
        .or_else(|| s.strip_prefix('&'))
        .map(str::trim)
        .unwrap_or(s);
    if matches!(
        inner,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
            | "bool"
            | "char"
            | "str"
            | "()"
    ) {
        return true;
    }
    let base = extract_base_type_path(inner);
    let short = short_type_name(&base);
    matches!(
        short,
        "Option"
            | "Result"
            | "ControlFlow"
            | "Ordering"
            | "Duration"
            | "Range"
            | "RangeInclusive"
            | "RangeFrom"
            | "RangeTo"
            | "RangeFull"
            | "Iter"
            | "IterMut"
            | "Copied"
            | "Map"
            | "Filter"
            | "FilterMap"
            | "Enumerate"
            | "Zip"
            | "Take"
            | "Skip"
            | "Chain"
            | "Rev"
            | "StepBy"
            | "Chars"
            | "Bytes"
            | "NonZero"
            | "NonZeroU8"
            | "NonZeroU16"
            | "NonZeroU32"
            | "NonZeroU64"
            | "NonZeroU128"
            | "NonZeroUsize"
            | "NonZeroI8"
            | "NonZeroI16"
            | "NonZeroI32"
            | "NonZeroI64"
            | "NonZeroI128"
            | "NonZeroIsize"
            | "Wrapping"
            | "Saturating"
    )
}

fn is_allocating_collection_type(ty: &str) -> bool {
    ty.contains("Vec<")
        || ty.contains("String")
        || ty.contains("Box<")
        || ty.contains("BTreeMap<")
        || ty.contains("BTreeSet<")
        || ty.contains("HashMap<")
        || ty.contains("HashSet<")
        || ty.contains("VecDeque<")
        || ty.contains("BinaryHeap<")
        || ty.contains("LinkedList<")
        || ty.contains("PathBuf")
        || ty.contains("OsString")
        || ty.contains("CString")
}

/// Classify a curated effectful `std`/`alloc`/`core`/`libc`/`rand` call.
/// Returns `Some(effects)` if recognized as effectful, `None` otherwise.
fn classify_std_effectful_call(
    raw_callee: &str,
    stripped_callee: &str,
    dest_ty: Option<&str>,
) -> Option<Vec<(EffectKind, String)>> {
    let mut effects: Vec<(EffectKind, String)> = Vec::new();

    // 1. Handle UFCS `<SelfTy as Trait>::method` first so allocating/effectful impls are never
    //    misclassified as pure trait methods!
    if let Some((self_ty, trait_path, method)) = parse_ufcs_callee(raw_callee) {
        let self_base = extract_base_type_path(&self_ty);
        let self_short = short_type_name(&self_base);
        let trait_short = short_type_name(&trait_path);

        // `ToSocketAddrs::to_socket_addrs` -> Net
        if trait_short == "ToSocketAddrs" {
            effects.push((EffectKind::Net, format!("network address resolution via `{raw_callee}`")));
            return Some(effects);
        }

        // `ToString::to_string` -> Alloc
        if trait_short == "ToString" && method == "to_string" {
            effects.push((EffectKind::Alloc, format!("heap string allocation via `{raw_callee}`")));
            return Some(effects);
        }

        // `ToOwned::to_owned` on slice/str/Path/OsStr -> Alloc
        if trait_short == "ToOwned"
            && method == "to_owned"
            && (self_ty.contains("str")
                || self_ty.contains('[')
                || self_short == "Path"
                || self_short == "OsStr"
                || self_short == "CStr")
        {
            effects.push((EffectKind::Alloc, format!("heap allocation via `{raw_callee}`")));
            return Some(effects);
        }

        // `From::from` / `Into::into` into allocating types -> Alloc (+ Nondet for HashMap/HashSet)
        if matches!(trait_short, "From" | "TryFrom")
            && matches!(method.as_str(), "from" | "try_from")
        {
            if matches!(
                self_short,
                "String"
                    | "Vec"
                    | "Box"
                    | "BTreeMap"
                    | "BTreeSet"
                    | "VecDeque"
                    | "BinaryHeap"
                    | "LinkedList"
                    | "PathBuf"
                    | "OsString"
                    | "CString"
                    | "Rc"
                    | "Arc"
            ) {
                effects.push((EffectKind::Alloc, format!("heap allocation via `{raw_callee}`")));
                return Some(effects);
            }
            if matches!(self_short, "HashMap" | "HashSet") {
                effects.push((EffectKind::Alloc, format!("heap allocation via `{raw_callee}`")));
                effects.push((
                    EffectKind::Nondet,
                    format!("`RandomState` hashing via `{raw_callee}`"),
                ));
                return Some(effects);
            }
        }

        // `Clone::clone` on heap-owning collections -> Alloc
        if trait_short == "Clone"
            && matches!(method.as_str(), "clone" | "clone_from")
            && matches!(
                self_short,
                "String"
                    | "Vec"
                    | "Box"
                    | "BTreeMap"
                    | "BTreeSet"
                    | "HashMap"
                    | "HashSet"
                    | "VecDeque"
                    | "BinaryHeap"
                    | "LinkedList"
                    | "PathBuf"
                    | "OsString"
                    | "CString"
            )
        {
            effects.push((EffectKind::Alloc, format!("heap clone allocation via `{raw_callee}`")));
            return Some(effects);
        }

        // `Index::index` / `IndexMut::index_mut` on slices/vecs/strings -> Panic
        if matches!(trait_short, "Index" | "IndexMut")
            && matches!(method.as_str(), "index" | "index_mut")
            && (self_ty.starts_with('[')
                || matches!(self_short, "Vec" | "String" | "str" | "VecDeque"))
        {
            effects.push((EffectKind::Panic, format!("panicking indexing via `{raw_callee}`")));
            return Some(effects);
        }

        // `Deref::deref` / `DerefMut::deref_mut` on `LazyLock` / lock guards -> GlobalState
        if matches!(trait_short, "Deref" | "DerefMut")
            && matches!(
                self_short,
                "LazyLock" | "MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard"
            )
        {
            effects.push((
                EffectKind::GlobalState,
                format!("synchronized/lazy global state deref via `{raw_callee}`"),
            ));
            return Some(effects);
        }

        // `std::io::Read` / `Write` / `Seek` / `BufRead` on `File`, `TcpStream`, `Stdin`, `Stdout`, `Stderr`
        if matches!(trait_short, "Read" | "Write" | "Seek" | "BufRead") {
            if matches!(self_short, "File" | "BufReader" | "BufWriter") {
                effects.push((EffectKind::Fs, format!("file I/O via `{raw_callee}`")));
                return Some(effects);
            }
            if matches!(self_short, "TcpStream" | "UnixStream") {
                effects.push((EffectKind::Net, format!("network I/O via `{raw_callee}`")));
                return Some(effects);
            }
            if matches!(
                self_short,
                "Stdin" | "Stdout" | "Stderr" | "StdinLock" | "StdoutLock" | "StderrLock"
            ) {
                effects.push((EffectKind::IoStd, format!("standard stream I/O via `{raw_callee}`")));
                return Some(effects);
            }
        }

        // `Iterator::collect` into heap collections -> Alloc (+ Nondet for HashMap/HashSet)
        if trait_short == "Iterator" && method == "collect" {
            if let Some(dty) = dest_ty {
                if is_allocating_collection_type(dty) {
                    effects.push((
                        EffectKind::Alloc,
                        format!("heap allocation via `{raw_callee}` into `{dty}`"),
                    ));
                    if dty.contains("HashMap<") || dty.contains("HashSet<") {
                        effects.push((
                            EffectKind::Nondet,
                            format!("`RandomState` hashing via `{raw_callee}` into `{dty}`"),
                        ));
                    }
                    return Some(effects);
                }
            }
        }

        // `Extend::extend` on heap collections -> Alloc
        if trait_short == "Extend"
            && method == "extend"
            && matches!(
                self_short,
                "String"
                    | "Vec"
                    | "BTreeMap"
                    | "BTreeSet"
                    | "HashMap"
                    | "HashSet"
                    | "VecDeque"
                    | "BinaryHeap"
                    | "LinkedList"
            )
        {
            effects.push((EffectKind::Alloc, format!("heap extension via `{raw_callee}`")));
            return Some(effects);
        }

        // `Default::default` on `RandomState` / `HashMap` / `HashSet` -> Nondet
        if trait_short == "Default"
            && method == "default"
            && matches!(self_short, "RandomState" | "HashMap" | "HashSet")
        {
            effects.push((
                EffectKind::Nondet,
                format!("randomized hash state via `{raw_callee}`"),
            ));
            return Some(effects);
        }
    }

    let c = stripped_callee;
    let last_seg = c.rsplit("::").next().unwrap_or(c);
    let prefix_type = c
        .rsplit_once("::")
        .map(|(p, _)| p.rsplit("::").next().unwrap_or(p));

    // 2. FFI (`libc::*`, `winapi::*`, `windows_sys::*`)
    if c.starts_with("libc::")
        || c.contains("::libc::")
        || c.starts_with("winapi::")
        || c.starts_with("windows_sys::")
    {
        effects.push((EffectKind::Ffi, format!("FFI library call `{c}`")));
        return Some(effects);
    }

    // 3. Filesystem (`std::fs::*`, `File::*`, `OpenOptions::*`, `Path::metadata`/`read_dir`/...)
    if c.starts_with("std::fs::")
        || c.starts_with("fs::")
        || matches!(
            prefix_type,
            Some("File" | "OpenOptions" | "DirBuilder" | "ReadDir" | "DirEntry")
        )
    {
        effects.push((EffectKind::Fs, format!("filesystem operation `{c}`")));
        return Some(effects);
    }
    if prefix_type == Some("Path")
        && matches!(
            last_seg,
            "metadata"
                | "symlink_metadata"
                | "read_dir"
                | "read_link"
                | "canonicalize"
                | "exists"
                | "try_exists"
                | "is_file"
                | "is_dir"
                | "is_symlink"
        )
    {
        effects.push((EffectKind::Fs, format!("filesystem query `{c}`")));
        return Some(effects);
    }
    // Shortened `std::fs` free functions emitted by rustc MIR pretty-printer.
    if !c.contains("::")
        && matches!(
            c,
            "read_to_string"
                | "remove_file"
                | "remove_dir"
                | "remove_dir_all"
                | "create_dir"
                | "create_dir_all"
                | "hard_link"
                | "soft_link"
                | "symlink_metadata"
                | "read_link"
                | "canonicalize"
                | "set_permissions"
                | "rename"
        )
    {
        effects.push((EffectKind::Fs, format!("filesystem call `{c}`")));
        return Some(effects);
    }

    // 4. Networking (`std::net::*`, `TcpStream::*`, `TcpListener::*`, `UdpSocket::*`, Unix sockets)
    if c.starts_with("std::net::")
        || c.starts_with("net::")
        || c.starts_with("std::os::unix::net::")
        || matches!(
            prefix_type,
            Some(
                "TcpStream"
                    | "TcpListener"
                    | "UdpSocket"
                    | "ToSocketAddrs"
                    | "UnixStream"
                    | "UnixListener"
                    | "UnixDatagram"
            )
        )
    {
        effects.push((EffectKind::Net, format!("networking operation `{c}`")));
        return Some(effects);
    }

    // 5. Standard I/O (`std::io::_print`, `_eprint`, `stdin`, `stdout`, `stderr`)
    if matches!(
        c,
        "std::io::_print"
            | "std::io::_eprint"
            | "io::_print"
            | "io::_eprint"
            | "_print"
            | "_eprint"
            | "std::io::stdin"
            | "std::io::stdout"
            | "std::io::stderr"
            | "io::stdin"
            | "io::stdout"
            | "io::stderr"
            | "stdin"
            | "stdout"
            | "stderr"
    ) || matches!(
        prefix_type,
        Some("Stdin" | "Stdout" | "Stderr" | "StdinLock" | "StdoutLock" | "StderrLock")
    ) {
        effects.push((EffectKind::IoStd, format!("standard I/O call `{c}`")));
        return Some(effects);
    }

    // 6. Panic (`core::panicking::*`, `std::rt::panic_fmt`, `unwrap`, `expect`, panicking slice ops)
    if c.starts_with("core::panicking::")
        || c.starts_with("std::panicking::")
        || c.starts_with("panicking::")
        || matches!(
            c,
            "std::rt::panic_fmt"
                | "core::rt::panic_fmt"
                | "std::rt::begin_panic"
                | "std::panic::panic_any"
                | "std::panic::resume_unwind"
                | "panic_fmt"
                | "begin_panic"
        )
    {
        effects.push((EffectKind::Panic, format!("panic call `{c}`")));
        return Some(effects);
    }
    if matches!(prefix_type, Some("Option" | "Result"))
        && matches!(last_seg, "unwrap" | "expect" | "unwrap_err" | "expect_err")
    {
        effects.push((EffectKind::Panic, format!("panicking unwrap/expect `{c}`")));
        return Some(effects);
    }
    if (c.starts_with("core::slice::") || c.starts_with("std::slice::") || c.starts_with("core::str::") || c.starts_with("std::str::"))
        && matches!(
            last_seg,
            "split_at"
                | "split_at_mut"
                | "swap"
                | "copy_from_slice"
                | "clone_from_slice"
                | "chunks"
                | "chunks_mut"
                | "chunks_exact"
                | "chunks_exact_mut"
                | "rchunks"
                | "rchunks_mut"
                | "windows"
                | "rotate_left"
                | "rotate_right"
                | "repeat"
        )
    {
        if last_seg == "repeat" {
            effects.push((EffectKind::Alloc, format!("heap allocation `{c}`")));
        } else {
            effects.push((EffectKind::Panic, format!("panicking slice/str operation `{c}`")));
        }
        return Some(effects);
    }
    if (c.starts_with("core::num::") || c.starts_with("std::num::"))
        && matches!(
            last_seg,
            "strict_add"
                | "strict_sub"
                | "strict_mul"
                | "strict_div"
                | "strict_rem"
                | "strict_shl"
                | "strict_shr"
                | "strict_neg"
                | "strict_pow"
                | "strict_abs"
                | "div_euclid"
                | "rem_euclid"
                | "div_ceil"
                | "ilog"
                | "ilog2"
                | "ilog10"
                | "next_multiple_of"
                | "next_power_of_two"
                | "pow"
                | "clamp"
        )
    {
        effects.push((EffectKind::Panic, format!("panicking arithmetic `{c}`")));
        return Some(effects);
    }

    // 7. Global state & synchronization primitives (`Atomic*`, `Mutex`, `RwLock`, `OnceLock`, `LazyLock`, `LocalKey`)
    if c.starts_with("core::sync::atomic::")
        || c.starts_with("std::sync::atomic::")
        || c.starts_with("std::thread::local_impl::")
        || matches!(
            prefix_type,
            Some(
                "Atomic"
                    | "AtomicBool"
                    | "AtomicI8"
                    | "AtomicI16"
                    | "AtomicI32"
                    | "AtomicI64"
                    | "AtomicIsize"
                    | "AtomicU8"
                    | "AtomicU16"
                    | "AtomicU32"
                    | "AtomicU64"
                    | "AtomicUsize"
                    | "AtomicPtr"
                    | "Mutex"
                    | "RwLock"
                    | "OnceLock"
                    | "LazyLock"
                    | "Once"
                    | "Barrier"
                    | "Condvar"
                    | "LocalKey"
            )
        )
        || matches!(c, "fence" | "compiler_fence")
    {
        effects.push((EffectKind::GlobalState, format!("global/synchronized state op `{c}`")));
        return Some(effects);
    }

    // 8. Low-level raw allocators (`std::alloc::alloc`, `alloc::alloc::exchange_malloc`, etc.)
    if matches!(
        c,
        "std::alloc::alloc"
            | "alloc::alloc::alloc"
            | "std::alloc::alloc_zeroed"
            | "alloc::alloc::alloc_zeroed"
            | "std::alloc::realloc"
            | "alloc::alloc::realloc"
            | "std::alloc::dealloc"
            | "alloc::alloc::dealloc"
    ) {
        effects.push((EffectKind::Alloc, format!("raw heap allocation `{c}`")));
        effects.push((EffectKind::UnsafeOp, format!("unsafe raw allocator call `{c}`")));
        return Some(effects);
    }
    if c.contains("exchange_malloc")
        || c.starts_with("alloc::alloc::")
        || c.starts_with("std::alloc::Global::")
        || c.starts_with("alloc::raw_vec::")
        || c == "std::boxed::box_assume_init_into_vec_unsafe"
        || c == "alloc::boxed::box_assume_init_into_vec_unsafe"
        || c == "alloc::slice::hack::into_vec"
        || c == "std::slice::hack::into_vec"
        || c == "alloc::vec::from_elem"
        || c == "std::vec::from_elem"
        || c == "alloc::fmt::format"
        || c == "std::fmt::format"
    {
        effects.push((EffectKind::Alloc, format!("heap allocation `{c}`")));
        return Some(effects);
    }
    // Shortened `format(Arguments)` emitted by `format!` macro in rustc 1.99.
    if c == "format" && dest_ty.map(|d| d.contains("String")).unwrap_or(true) {
        effects.push((EffectKind::Alloc, "heap allocation via `format!`".into()));
        return Some(effects);
    }

    // 9. Heap-allocating container methods (`Box`, `Vec`, `String`, `BTreeMap`, `BTreeSet`, `HashMap`, `HashSet`, ...)
    if prefix_type == Some("Box") {
        match last_seg {
            "new" | "new_uninit" | "new_zeroed" | "new_uninit_slice" | "try_new" | "pin" => {
                effects.push((EffectKind::Alloc, format!("heap allocation `{c}`")));
                return Some(effects);
            }
            "from_raw" | "into_raw" | "assume_init" => {
                effects.push((EffectKind::UnsafeOp, format!("raw-pointer Box op `{c}`")));
                return Some(effects);
            }
            _ => {}
        }
    }
    if prefix_type == Some("Vec") {
        match last_seg {
            "push"
            | "push_within_capacity"
            | "reserve"
            | "reserve_exact"
            | "try_reserve"
            | "try_reserve_exact"
            | "with_capacity"
            | "resize"
            | "resize_with"
            | "extend_from_slice"
            | "insert"
            | "append"
            | "splice"
            | "into_boxed_slice"
            | "shrink_to_fit"
            | "shrink_to"
            | "split_off" => {
                effects.push((EffectKind::Alloc, format!("heap vector allocation `{c}`")));
                if matches!(last_seg, "insert" | "split_off") {
                    effects.push((EffectKind::Panic, format!("panicking vector op `{c}`")));
                }
                return Some(effects);
            }
            "remove" | "swap_remove" => {
                effects.push((EffectKind::Panic, format!("panicking vector op `{c}`")));
                return Some(effects);
            }
            "from_raw_parts" => {
                effects.push((EffectKind::UnsafeOp, format!("unsafe raw-parts Vec op `{c}`")));
                return Some(effects);
            }
            _ => {}
        }
    }
    if prefix_type == Some("String") {
        match last_seg {
            "from"
            | "push"
            | "push_str"
            | "with_capacity"
            | "reserve"
            | "reserve_exact"
            | "try_reserve"
            | "insert"
            | "insert_str"
            | "into_boxed_str"
            | "shrink_to_fit"
            | "shrink_to"
            | "split_off" => {
                effects.push((EffectKind::Alloc, format!("heap string allocation `{c}`")));
                return Some(effects);
            }
            "from_utf8_unchecked" | "from_raw_parts" => {
                effects.push((EffectKind::UnsafeOp, format!("unsafe String op `{c}`")));
                return Some(effects);
            }
            _ => {}
        }
    }
    if (c.starts_with("core::slice::") || c.starts_with("std::slice::") || c.starts_with("alloc::slice::"))
        && last_seg == "to_vec"
    {
        effects.push((EffectKind::Alloc, format!("heap slice-to-Vec copy `{c}`")));
        return Some(effects);
    }
    if (c.starts_with("core::str::") || c.starts_with("std::str::") || c.starts_with("alloc::str::"))
        && matches!(last_seg, "to_lowercase" | "to_uppercase" | "replace" | "replacen")
    {
        effects.push((EffectKind::Alloc, format!("heap string transformation `{c}`")));
        return Some(effects);
    }
    if matches!(prefix_type, Some("BTreeMap" | "BTreeSet"))
        && matches!(last_seg, "insert" | "entry" | "append" | "replace" | "split_off")
    {
        effects.push((EffectKind::Alloc, format!("heap BTree allocation `{c}`")));
        return Some(effects);
    }
    if matches!(prefix_type, Some("HashMap" | "HashSet")) {
        match last_seg {
            "new" => {
                effects.push((
                    EffectKind::Nondet,
                    format!("`RandomState` seeding in `{c}`"),
                ));
                return Some(effects);
            }
            "with_capacity" => {
                effects.push((EffectKind::Alloc, format!("heap hash table allocation `{c}`")));
                effects.push((
                    EffectKind::Nondet,
                    format!("`RandomState` seeding in `{c}`"),
                ));
                return Some(effects);
            }
            "insert" | "reserve" | "try_reserve" | "entry" | "replace" | "shrink_to_fit"
            | "shrink_to" => {
                effects.push((EffectKind::Alloc, format!("heap hash table allocation `{c}`")));
                return Some(effects);
            }
            _ => {}
        }
    }
    if matches!(prefix_type, Some("VecDeque" | "BinaryHeap" | "LinkedList"))
        && matches!(
            last_seg,
            "push"
                | "push_back"
                | "push_front"
                | "with_capacity"
                | "reserve"
                | "reserve_exact"
                | "insert"
                | "resize"
                | "append"
        )
    {
        effects.push((EffectKind::Alloc, format!("heap collection allocation `{c}`")));
        return Some(effects);
    }
    if matches!(prefix_type, Some("Rc" | "Arc"))
        && matches!(last_seg, "new" | "new_cyclic" | "new_uninit" | "pin")
    {
        effects.push((EffectKind::Alloc, format!("heap refcounted allocation `{c}`")));
        return Some(effects);
    }
    if prefix_type == Some("PathBuf")
        && matches!(last_seg, "from" | "push" | "with_capacity" | "reserve")
    {
        effects.push((EffectKind::Alloc, format!("heap PathBuf allocation `{c}`")));
        return Some(effects);
    }
    if prefix_type == Some("Path") && matches!(last_seg, "join" | "to_path_buf" | "with_extension" | "with_file_name") {
        effects.push((EffectKind::Alloc, format!("heap PathBuf allocation `{c}`")));
        return Some(effects);
    }

    // 10. Nondeterminism: clocks, randomness, env, process, thread
    if matches!(prefix_type, Some("SystemTime" | "Instant"))
        && matches!(last_seg, "now" | "elapsed")
    {
        effects.push((EffectKind::Nondet, format!("system clock read `{c}`")));
        return Some(effects);
    }
    if c.starts_with("std::env::")
        || c.starts_with("env::")
        || c.starts_with("std::process::")
        || c.starts_with("process::")
        || c.starts_with("std::thread::")
        || c.starts_with("thread::")
        || c.starts_with("rand::")
        || c.starts_with("getrandom::")
        || matches!(
            prefix_type,
            Some("Command" | "Child" | "RandomState" | "JoinHandle" | "Builder")
        )
    {
        effects.push((EffectKind::Nondet, format!("nondeterministic runtime call `{c}`")));
        return Some(effects);
    }
    // Shortened `std::env` / `std::process` / `std::thread` free functions emitted by rustc MIR.
    if !c.contains("::")
        && matches!(
            c,
            "var"
                | "var_os"
                | "vars"
                | "vars_os"
                | "args"
                | "args_os"
                | "current_dir"
                | "current_exe"
                | "temp_dir"
                | "set_var"
                | "remove_var"
                | "set_current_dir"
                | "exit"
                | "abort"
                | "id"
                | "spawn"
                | "sleep"
                | "yield_now"
                | "park"
                | "park_timeout"
                | "current"
                | "available_parallelism"
        )
    {
        effects.push((EffectKind::Nondet, format!("nondeterministic std call `{c}`")));
        return Some(effects);
    }

    // 11. Unsafe `core`/`std` helpers (`ptr::*`, `mem::transmute`, `get_unchecked`, `from_raw_parts`, etc.)
    if c.starts_with("core::ptr::")
        || c.starts_with("std::ptr::")
        || matches!(
            last_seg,
            "transmute"
                | "transmute_copy"
                | "get_unchecked"
                | "get_unchecked_mut"
                | "from_raw_parts"
                | "from_raw_parts_mut"
                | "unreachable_unchecked"
                | "from_utf8_unchecked"
                | "assume_init"
                | "assume_init_read"
                | "assume_init_ref"
                | "assume_init_mut"
        )
        || matches!(
            c,
            "core::mem::zeroed"
                | "std::mem::zeroed"
                | "core::mem::uninitialized"
                | "std::mem::uninitialized"
        )
    {
        effects.push((EffectKind::UnsafeOp, format!("unsafe core/std operation `{c}`")));
        return Some(effects);
    }

    None
}

/// Curated known-pure `core::`/`std::` allowlist.
/// Everything not in this allowlist (and not resolved locally/effectfully) fails closed as `UnknownCall`.
fn is_known_pure_std_call(raw_callee: &str, stripped_callee: &str) -> bool {
    // 1. UFCS trait calls on verified-pure core/std types.
    if let Some((self_ty, trait_path, method)) = parse_ufcs_callee(raw_callee) {
        let self_base = extract_base_type_path(&self_ty);
        let self_short = short_type_name(&self_base);
        let trait_short = short_type_name(&trait_path);

        // `Deref` on existing std smart pointers/buffers does not allocate or perform I/O.
        if matches!(trait_short, "Deref" | "DerefMut")
            && matches!(
                self_short,
                "Vec" | "String" | "Box" | "PathBuf" | "OsString" | "CString" | "Arc" | "Rc"
            )
        {
            return true;
        }

        // `IntoIterator::into_iter` on slices, arrays, and borrowed std buffers (`&[T]`, `&mut [T]`,
        // `[T; N]`, `&Vec<T>`, `&mut Vec<T>`) is pure.
        if trait_short == "IntoIterator" && method == "into_iter" {
            let trimmed_self = self_ty.trim();
            let inner = trimmed_self
                .strip_prefix("&mut ")
                .or_else(|| trimmed_self.strip_prefix('&'))
                .map(str::trim)
                .unwrap_or(trimmed_self);
            if (inner.starts_with('[') && inner.ends_with(']'))
                || (trimmed_self.starts_with('&') && matches!(self_short, "Vec" | "VecDeque"))
            {
                return true;
            }
        }

        // `?` operator (`Try::branch`, `FromResidual::from_residual`) on `Option`/`Result`/`ControlFlow`.
        if matches!(trait_short, "Try" | "FromResidual")
            && matches!(self_short, "Option" | "Result" | "ControlFlow")
        {
            return true;
        }

        // Pure core/primitive trait ops (`From`, `Into`, `TryFrom`, `TryInto`, `Eq`, `PartialEq`,
        // `Ord`, `PartialOrd`, `Clone`, `Default`, `Bit*`, `Add`/`Sub`/etc. on known primitives).
        if is_primitive_or_pure_core_self(&self_ty) {
            if matches!(
                trait_short,
                "From"
                    | "Into"
                    | "TryFrom"
                    | "TryInto"
                    | "PartialEq"
                    | "Eq"
                    | "PartialOrd"
                    | "Ord"
                    | "Clone"
                    | "Default"
                    | "AsRef"
                    | "AsMut"
                    | "IntoIterator"
            ) {
                return true;
            }
            if trait_short == "Iterator"
                && matches!(
                    method.as_str(),
                    "next"
                        | "copied"
                        | "map"
                        | "filter"
                        | "filter_map"
                        | "enumerate"
                        | "zip"
                        | "take"
                        | "skip"
                        | "chain"
                        | "rev"
                        | "step_by"
                        | "fold"
                        | "try_fold"
                        | "count"
                        | "any"
                        | "all"
                        | "find"
                        | "position"
                        | "sum"
                        | "product"
                        | "min"
                        | "max"
                        | "last"
                        | "nth"
                        | "size_hint"
                )
            {
                return true;
            }
        }
        return false;
    }

    let c = stripped_callee;
    let last_seg = c.rsplit("::").next().unwrap_or(c);
    let prefix_type = c
        .rsplit_once("::")
        .map(|(p, _)| p.rsplit("::").next().unwrap_or(p));

    // 2. Pure numeric methods (`core::num::<impl u64>::wrapping_add`, `saturating_*`, `checked_*`, ...)
    if c.starts_with("core::num::") || c.starts_with("std::num::") {
        return last_seg.starts_with("wrapping_")
            || last_seg.starts_with("saturating_")
            || last_seg.starts_with("checked_")
            || last_seg.starts_with("overflowing_")
            || last_seg.starts_with("carrying_")
            || last_seg.starts_with("borrowing_")
            || last_seg.starts_with("to_")
            || last_seg.starts_with("from_")
            || matches!(
                last_seg,
                "abs_diff"
                    | "count_ones"
                    | "count_zeros"
                    | "leading_zeros"
                    | "leading_ones"
                    | "trailing_zeros"
                    | "trailing_ones"
                    | "rotate_left"
                    | "rotate_right"
                    | "swap_bytes"
                    | "reverse_bits"
                    | "is_power_of_two"
                    | "is_multiple_of"
                    | "midpoint"
                    | "min"
                    | "max"
                    | "abs"
                    | "signum"
                    | "is_positive"
                    | "is_negative"
                    | "is_nan"
                    | "is_infinite"
                    | "is_finite"
                    | "is_normal"
                    | "is_subnormal"
                    | "is_sign_positive"
                    | "is_sign_negative"
                    | "copysign"
                    | "floor"
                    | "ceil"
                    | "round"
                    | "trunc"
                    | "fract"
                    | "sqrt"
                    | "sin"
                    | "cos"
                    | "tan"
                    | "exp"
                    | "ln"
                    | "log2"
                    | "log10"
                    | "powi"
                    | "powf"
                    | "mul_add"
                    | "recip"
            );
    }

    // 3. Pure slice & str inspection methods (non-panicking, non-allocating, non-unsafe)
    if c.starts_with("core::slice::") || c.starts_with("std::slice::") {
        return matches!(
            last_seg,
            "len"
                | "is_empty"
                | "first"
                | "first_mut"
                | "last"
                | "last_mut"
                | "get"
                | "get_mut"
                | "split_first"
                | "split_first_mut"
                | "split_last"
                | "split_last_mut"
                | "split_at_checked"
                | "split_at_mut_checked"
                | "iter"
                | "iter_mut"
                | "as_ptr"
                | "as_mut_ptr"
                | "as_ptr_range"
                | "contains"
                | "starts_with"
                | "ends_with"
                | "binary_search"
                | "binary_search_by"
                | "binary_search_by_key"
                | "is_sorted"
                | "eq"
        );
    }
    if c.starts_with("core::str::") || c.starts_with("std::str::") {
        return matches!(
            last_seg,
            "len"
                | "is_empty"
                | "as_bytes"
                | "as_ptr"
                | "bytes"
                | "chars"
                | "char_indices"
                | "get"
                | "is_char_boundary"
                | "starts_with"
                | "ends_with"
                | "contains"
                | "trim"
                | "trim_start"
                | "trim_end"
                | "strip_prefix"
                | "strip_suffix"
                | "split_once"
                | "rsplit_once"
                | "eq_ignore_ascii_case"
                | "is_ascii"
                | "from_utf8"
        );
    }

    // 4. Pure `Option` / `Result` combinators (excluding panicking `unwrap`/`expect`)
    if prefix_type == Some("Option") {
        return matches!(
            last_seg,
            "is_some"
                | "is_none"
                | "as_ref"
                | "as_mut"
                | "as_deref"
                | "as_deref_mut"
                | "copied"
                | "unwrap_or"
                | "unwrap_or_default"
                | "unwrap_or_else"
                | "map"
                | "map_or"
                | "map_or_else"
                | "and"
                | "and_then"
                | "or"
                | "or_else"
                | "xor"
                | "filter"
                | "take"
                | "replace"
                | "ok_or"
                | "ok_or_else"
                | "zip"
                | "flatten"
                | "iter"
                | "inspect"
        );
    }
    if prefix_type == Some("Result") {
        return matches!(
            last_seg,
            "is_ok"
                | "is_err"
                | "ok"
                | "err"
                | "as_ref"
                | "as_mut"
                | "as_deref"
                | "as_deref_mut"
                | "copied"
                | "unwrap_or"
                | "unwrap_or_default"
                | "unwrap_or_else"
                | "map"
                | "map_or"
                | "map_or_else"
                | "map_err"
                | "and"
                | "and_then"
                | "or"
                | "or_else"
                | "transpose"
                | "flatten"
                | "inspect"
                | "inspect_err"
        );
    }

    // 5. Pure `core::mem` / `std::mem`, `core::cmp` / `std::cmp`, `core::hint` / `std::hint`
    if c.starts_with("core::mem::") || c.starts_with("std::mem::") {
        return matches!(
            last_seg,
            "swap"
                | "replace"
                | "take"
                | "size_of"
                | "size_of_val"
                | "align_of"
                | "align_of_val"
                | "needs_drop"
                | "drop"
                | "forget"
                | "discriminant"
        );
    }
    if c.starts_with("core::cmp::") || c.starts_with("std::cmp::") {
        return matches!(last_seg, "min" | "max" | "min_by" | "max_by" | "min_by_key" | "max_by_key");
    }
    if matches!(
        c,
        "must_use"
            | "std::hint::must_use"
            | "core::hint::must_use"
            | "std::hint::black_box"
            | "core::hint::black_box"
            | "std::hint::spin_loop"
            | "core::hint::spin_loop"
            | "std::hint::cold_path"
            | "core::hint::cold_path"
    ) {
        return true;
    }

    // 6. Formatting argument staging (actual output/alloc/panic happens in `_print`/`format`/`panic_fmt`)
    if c.starts_with("core::fmt::rt::")
        || c.starts_with("std::fmt::rt::")
        || matches!(prefix_type, Some("Arguments"))
    {
        return true;
    }

    // 7. Pure value constructors/accessors on std types that perform zero I/O or heap allocation
    if prefix_type == Some("Duration") {
        return matches!(
            last_seg,
            "new"
                | "from_secs"
                | "from_millis"
                | "from_micros"
                | "from_nanos"
                | "as_secs"
                | "as_millis"
                | "as_micros"
                | "as_nanos"
                | "subsec_millis"
                | "subsec_micros"
                | "subsec_nanos"
                | "is_zero"
                | "checked_add"
                | "checked_sub"
                | "saturating_add"
                | "saturating_sub"
        );
    }
    if prefix_type == Some("Layout") {
        return matches!(
            last_seg,
            "new" | "array" | "from_size_align" | "size" | "align" | "pad_to_align"
        );
    }
    if prefix_type == Some("Cell") {
        return matches!(last_seg, "new" | "get" | "set" | "replace" | "take" | "swap");
    }
    if prefix_type == Some("Vec") {
        return matches!(
            last_seg,
            "new" | "len" | "is_empty" | "capacity" | "as_slice" | "as_mut_slice" | "as_ptr"
                | "as_mut_ptr" | "pop" | "clear" | "truncate"
        );
    }
    if prefix_type == Some("String") {
        return matches!(
            last_seg,
            "new" | "len" | "is_empty" | "capacity" | "as_str" | "as_bytes" | "clear" | "pop"
        );
    }
    if matches!(prefix_type, Some("BTreeMap" | "BTreeSet" | "VecDeque" | "BinaryHeap" | "LinkedList")) {
        return matches!(last_seg, "new" | "len" | "is_empty" | "clear" | "get" | "contains" | "contains_key");
    }
    if prefix_type == Some("Path") {
        return matches!(
            last_seg,
            "new" | "as_os_str" | "to_str" | "file_name" | "file_stem" | "extension" | "parent"
                | "is_absolute" | "is_relative" | "has_root"
        );
    }

    false
}

// =================================================================================================
// Core Analysis Engine (Direct Effects, Call Graph, Fixed-Point Closure, Policy Audit)
// =================================================================================================

fn compute_effect_digest(transitive_effects: &BTreeSet<EffectKind>) -> String {
    let joined = transitive_effects
        .iter()
        .map(EffectKind::as_str)
        .collect::<Vec<_>>()
        .join(",");
    let payload = format!("gdp-wired:effect-set:v1:{joined}");
    sha256_hex(payload.as_bytes())
}

fn record_direct_effect(
    direct_effects: &mut BTreeSet<EffectKind>,
    best_witnesses: &mut BTreeMap<EffectKind, EffectWitness>,
    fn_name: &str,
    effect: EffectKind,
    callee: String,
    block: &str,
    reason: String,
) {
    direct_effects.insert(effect);
    let candidate = EffectWitness {
        effect,
        callee: callee.clone(),
        call_chain: vec![fn_name.to_string(), callee],
        block: block.to_string(),
        reason,
    };
    let should_insert = match best_witnesses.get(&effect) {
        None => true,
        Some(existing) => {
            (candidate.call_chain.len(), &candidate.call_chain)
                < (existing.call_chain.len(), &existing.call_chain)
        }
    };
    if should_insert {
        best_witnesses.insert(effect, candidate);
    }
}

fn lookup_fn_annotation(
    mfn: &MirFn,
    meta: &SourceMetadata,
) -> FnDocAnnotation {
    if let Some(ann) = meta.fn_annotations.get(&mfn.name) {
        return ann.clone();
    }
    // Match `<impl at ...>::method` against `TypeName::method` using `_1` self type or `_0` return type.
    if mfn.name.starts_with("<impl at ") {
        if let Some((_, method)) = mfn.name.rsplit_once("::") {
            if let Some((_, ty)) = mfn.params.first() {
                let base = extract_base_type_path(ty);
                let short = short_type_name(&base);
                if let Some(ann) = meta.fn_annotations.get(&format!("{short}::{method}")) {
                    return ann.clone();
                }
            }
            if let Some(ret_ty) = mfn.local_types.get(&0) {
                let base = extract_base_type_path(ret_ty);
                let short = short_type_name(&base);
                if let Some(ann) = meta.fn_annotations.get(&format!("{short}::{method}")) {
                    return ann.clone();
                }
            }
        }
    }
    FnDocAnnotation::default()
}

fn is_synthetic_mir_fn(name: &str) -> bool {
    name.contains("::{closure#") || name.contains("::{constant#")
}

fn analyze_mir_with_metadata(
    mir_text: &str,
    meta: &SourceMetadata,
    policy: &EffectPolicy,
) -> MirEffectReport {
    let parsed = parse_mir_text(mir_text);

    // Index all local MIR functions, local closures, impl methods, and local `Drop` impls.
    let mut local_fn_names: BTreeSet<String> = BTreeSet::new();
    let mut closure_type_to_fn: BTreeMap<String, String> = BTreeMap::new();
    let mut impl_method_index: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut drop_impl_index: BTreeMap<String, String> = BTreeMap::new();

    for mfn in &parsed.fns {
        local_fn_names.insert(mfn.name.clone());

        if mfn.name.contains("::{closure#") {
            if let Some((_, ty)) = mfn.params.first() {
                for tok in extract_closure_tokens(ty) {
                    closure_type_to_fn.insert(tok, mfn.name.clone());
                }
            }
        }

        if mfn.name.starts_with("<impl at ") {
            if let Some((_, method)) = mfn.name.rsplit_once("::") {
                let mut candidate_types = BTreeSet::new();
                if let Some((_, ty)) = mfn.params.first() {
                    let base = extract_base_type_path(ty);
                    let short = short_type_name(&base).to_string();
                    if !short.is_empty() {
                        candidate_types.insert(short);
                    }
                }
                if let Some(ret_ty) = mfn.local_types.get(&0) {
                    let base = extract_base_type_path(ret_ty);
                    let short = short_type_name(&base).to_string();
                    if !short.is_empty() {
                        candidate_types.insert(short);
                    }
                }
                for ty_short in candidate_types {
                    if method == "drop" {
                        drop_impl_index.insert(ty_short.clone(), mfn.name.clone());
                    }
                    impl_method_index
                        .entry((ty_short, method.to_string()))
                        .or_default()
                        .push(mfn.name.clone());
                }
            }
        }
    }

    // Step 1: Extract direct effects and local call-graph edges for every MIR function.
    let mut direct_map: BTreeMap<String, BTreeSet<EffectKind>> = BTreeMap::new();
    let mut witness_map: BTreeMap<String, BTreeMap<EffectKind, EffectWitness>> = BTreeMap::new();
    let mut callee_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for mfn in &parsed.fns {
        let mut direct_effects = BTreeSet::new();
        let mut best_witnesses = BTreeMap::new();
        let mut local_callees = BTreeSet::new();

        // Pre-scan for compiler-internal `BoxDerefTransmute` locals (`vec![]` lowering).
        let mut box_deref_locals: BTreeSet<usize> = BTreeSet::new();
        for block in mfn.blocks.values() {
            for stmt in &block.stmts {
                if stmt.contains("(BoxDerefTransmute)") {
                    if let Some((lhs, _)) = split_assignment(stmt) {
                        if let Some(idx) = parse_local_index(lhs) {
                            box_deref_locals.insert(idx);
                        }
                    }
                }
            }
        }

        for label in &mfn.block_order {
            let Some(block) = mfn.blocks.get(label) else {
                continue;
            };
            let is_auto_ptr_check = block_is_rustc_ptr_ub_check(block);

            // Inspect all statements in this basic block.
            for stmt in &block.stmts {
                let s = stmt.trim();
                if s.is_empty()
                    || s == "nop"
                    || s == "ConstEvalCounter"
                    || s.starts_with("StorageLive(")
                    || s.starts_with("StorageDead(")
                    || s.starts_with("FakeRead(")
                    || s.starts_with("AscribeUserType(")
                    || s.starts_with("Retag(")
                    || s.starts_with("PlaceMention(")
                {
                    continue;
                }

                // Link any referenced local closure `{closure@...}` into the call graph.
                for tok in extract_closure_tokens(s) {
                    if let Some(cfn) = closure_type_to_fn.get(&tok) {
                        if cfn != &mfn.name {
                            local_callees.insert(cfn.clone());
                        }
                    }
                }

                // Detect `const {allocN: ...}` static accesses -> GlobalState.
                for alloc_id in extract_const_alloc_ids(s) {
                    let (callee, reason) = if let Some(sname) = parsed.alloc_statics.get(&alloc_id)
                    {
                        (
                            format!("static::{sname}"),
                            format!("access to static `{sname}` (`{alloc_id}`)"),
                        )
                    } else {
                        (
                            format!("mir::static_alloc({alloc_id})"),
                            format!("access to static allocation `{alloc_id}`"),
                        )
                    };
                    record_direct_effect(
                        &mut direct_effects,
                        &mut best_witnesses,
                        &mfn.name,
                        EffectKind::GlobalState,
                        callee,
                        label,
                        reason,
                    );
                }

                // Detect thread-local static access (`&/*tls*/`) -> GlobalState.
                if s.contains("&/*tls*/") {
                    record_direct_effect(
                        &mut direct_effects,
                        &mut best_witnesses,
                        &mfn.name,
                        EffectKind::GlobalState,
                        "mir::thread_local".to_string(),
                        label,
                        "thread-local static access (`&/*tls*/`)".to_string(),
                    );
                }

                // Detect raw static address-of (`&raw mut STATIC` / `&raw const STATIC`) -> GlobalState.
                for sname in extract_raw_static_refs(s, meta) {
                    record_direct_effect(
                        &mut direct_effects,
                        &mut best_witnesses,
                        &mfn.name,
                        EffectKind::GlobalState,
                        format!("static::{sname}"),
                        label,
                        format!("raw address-of static `{sname}`"),
                    );
                }

                // Detect raw pointer dereferences `(*_n)` where `_n` is `*const`/`*mut` -> UnsafeOp.
                for deref_idx in extract_deref_local_indices(s) {
                    if !box_deref_locals.contains(&deref_idx) && is_raw_ptr_local(mfn, deref_idx) {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::UnsafeOp,
                            "mir::raw_ptr_deref".to_string(),
                            label,
                            format!("raw pointer dereference `(*_{deref_idx})`"),
                        );
                    }
                }

                // Detect `Transmute`, integer-to-pointer provenance casts, and raw pointer casts.
                let skip_auto_cast = is_auto_ptr_check && stmt_is_rustc_auto_ptr_check_cast(s);
                if !skip_auto_cast {
                    if s.contains("(Transmute)") {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::UnsafeOp,
                            "mir::cast(Transmute)".to_string(),
                            label,
                            "MIR `Transmute` cast".to_string(),
                        );
                    }
                    if s.contains("(PointerFromExposedProvenance)")
                        || s.contains("(PointerWithExposedProvenance)")
                        || s.contains("(IntToPtr)")
                        || s.contains("(WithExposedProvenance)")
                    {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::UnsafeOp,
                            "mir::int_to_ptr".to_string(),
                            label,
                            "integer-to-raw-pointer cast".to_string(),
                        );
                    }
                    if s.contains("(PtrToPtr)") {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::UnsafeOp,
                            "mir::ptr_cast".to_string(),
                            label,
                            "raw pointer cast (`PtrToPtr`)".to_string(),
                        );
                    }
                }
            }

            // Inspect the block terminator.
            let term = block.terminator.trim();
            if term.is_empty()
                || term == "return"
                || term == "unreachable"
                || term == "resume"
                || term.starts_with("goto ->")
                || term.starts_with("switchInt(")
                || term.starts_with("falseEdge")
                || term.starts_with("falseUnwind")
            {
                continue;
            }

            if term.starts_with("asm!(") {
                record_direct_effect(
                    &mut direct_effects,
                    &mut best_witnesses,
                    &mfn.name,
                    EffectKind::UnsafeOp,
                    "mir::asm!".to_string(),
                    label,
                    "inline assembly (`asm!`)".to_string(),
                );
                continue;
            }

            if term.starts_with("assert(") {
                if !is_auto_ptr_check {
                    let msg = extract_assert_message(term);
                    record_direct_effect(
                        &mut direct_effects,
                        &mut best_witnesses,
                        &mfn.name,
                        EffectKind::Panic,
                        "mir::assert".to_string(),
                        label,
                        format!("MIR assert terminator: {msg}"),
                    );
                }
                continue;
            }

            if let Some(rest) = term.strip_prefix("drop(") {
                if let Some((arg, _)) = rest.split_once(')') {
                    if let Some(idx) = parse_local_index(arg.trim()) {
                        if let Some(ty) = mfn.local_types.get(&idx) {
                            let base = extract_base_type_path(ty);
                            let short = short_type_name(&base);
                            if let Some(drop_fn) = drop_impl_index.get(short) {
                                if drop_fn != &mfn.name {
                                    local_callees.insert(drop_fn.clone());
                                }
                            }
                        }
                    }
                }
                continue;
            }

            // Call terminator.
            if let Some(call) = parse_call_terminator(term) {
                // Check destination place & arguments for raw pointer derefs, statics, and closures.
                if let Some(ref dp) = call.dest_place {
                    for deref_idx in extract_deref_local_indices(dp) {
                        if !box_deref_locals.contains(&deref_idx)
                            && is_raw_ptr_local(mfn, deref_idx)
                        {
                            record_direct_effect(
                                &mut direct_effects,
                                &mut best_witnesses,
                                &mfn.name,
                                EffectKind::UnsafeOp,
                                "mir::raw_ptr_deref".to_string(),
                                label,
                                format!("raw pointer dereference `(*_{deref_idx})`"),
                            );
                        }
                    }
                }
                for arg in &call.args {
                    for alloc_id in extract_const_alloc_ids(arg) {
                        let (callee, reason) = if let Some(sname) =
                            parsed.alloc_statics.get(&alloc_id)
                        {
                            (
                                format!("static::{sname}"),
                                format!("access to static `{sname}` (`{alloc_id}`)"),
                            )
                        } else {
                            (
                                format!("mir::static_alloc({alloc_id})"),
                                format!("access to static allocation `{alloc_id}`"),
                            )
                        };
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::GlobalState,
                            callee,
                            label,
                            reason,
                        );
                    }
                    for sname in extract_raw_static_refs(arg, meta) {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::GlobalState,
                            format!("static::{sname}"),
                            label,
                            format!("raw address-of static `{sname}`"),
                        );
                    }
                    for deref_idx in extract_deref_local_indices(arg) {
                        if !box_deref_locals.contains(&deref_idx)
                            && is_raw_ptr_local(mfn, deref_idx)
                        {
                            record_direct_effect(
                                &mut direct_effects,
                                &mut best_witnesses,
                                &mfn.name,
                                EffectKind::UnsafeOp,
                                "mir::raw_ptr_deref".to_string(),
                                label,
                                format!("raw pointer dereference `(*_{deref_idx})`"),
                            );
                        }
                    }
                    for tok in extract_closure_tokens(arg) {
                        if let Some(cfn) = closure_type_to_fn.get(&tok) {
                            if cfn != &mfn.name {
                                local_callees.insert(cfn.clone());
                            }
                        }
                    }
                }
                for tok in extract_closure_tokens(&call.callee) {
                    if let Some(cfn) = closure_type_to_fn.get(&tok) {
                        if cfn != &mfn.name {
                            local_callees.insert(cfn.clone());
                        }
                    }
                }

                let raw_callee = call.callee.trim();
                let stripped = strip_all_generics(raw_callee);
                let dest_ty = call
                    .dest_local
                    .and_then(|idx| mfn.local_types.get(&idx))
                    .map(String::as_str);

                // (1) Indirect call through a local variable / function pointer -> UnknownCall.
                if raw_callee.starts_with("copy ")
                    || raw_callee.starts_with("move ")
                    || raw_callee.starts_with("(*")
                    || parse_local_index(raw_callee).is_some()
                {
                    record_direct_effect(
                        &mut direct_effects,
                        &mut best_witnesses,
                        &mfn.name,
                        EffectKind::UnknownCall,
                        "mir::fn_ptr_call".to_string(),
                        label,
                        format!("indirect call through function pointer/local `{raw_callee}`"),
                    );
                    continue;
                }

                // (2) Direct local closure invocation `<{closure@...} as Fn*>::call*`.
                if raw_callee.starts_with("<{closure@") {
                    let resolved = extract_closure_tokens(raw_callee)
                        .into_iter()
                        .filter_map(|tok| closure_type_to_fn.get(&tok).cloned())
                        .collect::<Vec<_>>();
                    if !resolved.is_empty() {
                        for cfn in resolved {
                            if cfn != mfn.name {
                                local_callees.insert(cfn);
                            }
                        }
                    } else {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::UnknownCall,
                            raw_callee.to_string(),
                            label,
                            format!("unresolved closure call `{raw_callee}`"),
                        );
                    }
                    continue;
                }

                // (3) Dynamic trait object dispatch `<dyn Trait as ...>::...` -> UnknownCall.
                if raw_callee.starts_with("<dyn ") || raw_callee.contains("<dyn ") {
                    record_direct_effect(
                        &mut direct_effects,
                        &mut best_witnesses,
                        &mfn.name,
                        EffectKind::UnknownCall,
                        raw_callee.to_string(),
                        label,
                        format!("dynamic trait dispatch `{raw_callee}`"),
                    );
                    continue;
                }

                // (4) Local MIR function (exact or turbofish-stripped match).
                let local_target = if local_fn_names.contains(raw_callee) {
                    Some(raw_callee.to_string())
                } else if !raw_callee.starts_with('<') && local_fn_names.contains(&stripped) {
                    Some(stripped.clone())
                } else {
                    None
                };
                if let Some(target) = local_target {
                    if target != mfn.name {
                        local_callees.insert(target.clone());
                    }
                    if meta.unsafe_fns.contains(&target) {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            EffectKind::UnsafeOp,
                            target.clone(),
                            label,
                            format!("call to unsafe function `{target}`"),
                        );
                    }
                    continue;
                }

                // (5) Local inherent or concrete trait impl method (`Foo::method` / `<Adder as Calc>::calc`).
                if let Some((recv_short, method)) = extract_local_method_key(raw_callee, &stripped) {
                    if let Some(targets) = impl_method_index.get(&(recv_short.clone(), method.clone())) {
                        for t in targets {
                            if t != &mfn.name {
                                local_callees.insert(t.clone());
                            }
                        }
                        if meta.unsafe_fns.contains(&format!("{recv_short}::{method}")) {
                            record_direct_effect(
                                &mut direct_effects,
                                &mut best_witnesses,
                                &mfn.name,
                                EffectKind::UnsafeOp,
                                format!("{recv_short}::{method}"),
                                label,
                                format!("call to unsafe method `{recv_short}::{method}`"),
                            );
                        }
                        continue;
                    }
                }

                // (6) Declared `extern` foreign function -> Ffi.
                if !raw_callee.starts_with('<') && meta.extern_fns.contains(&stripped) {
                    record_direct_effect(
                        &mut direct_effects,
                        &mut best_witnesses,
                        &mfn.name,
                        EffectKind::Ffi,
                        stripped.clone(),
                        label,
                        format!("call to extern foreign function `{stripped}`"),
                    );
                    continue;
                }

                // (7) Curated effectful `std` / `alloc` / `core` / `libc` / `rand` calls.
                if let Some(effs) = classify_std_effectful_call(raw_callee, &stripped, dest_ty) {
                    let display_callee = if stripped.is_empty() {
                        raw_callee.to_string()
                    } else {
                        stripped.clone()
                    };
                    for (eff, reason) in effs {
                        record_direct_effect(
                            &mut direct_effects,
                            &mut best_witnesses,
                            &mfn.name,
                            eff,
                            display_callee.clone(),
                            label,
                            reason,
                        );
                    }
                    continue;
                }

                // (8) Curated known-pure `core` / `std` allowlist.
                if is_known_pure_std_call(raw_callee, &stripped) {
                    continue;
                }

                // (9) FAIL-CLOSED DEFAULT: any unrecognized or opaque generic call -> UnknownCall.
                let display_callee = if raw_callee.starts_with('<') || stripped.is_empty() {
                    raw_callee.to_string()
                } else {
                    stripped
                };
                record_direct_effect(
                    &mut direct_effects,
                    &mut best_witnesses,
                    &mfn.name,
                    EffectKind::UnknownCall,
                    display_callee.clone(),
                    label,
                    format!("unrecognized or opaque call `{display_callee}` (fail-closed)"),
                );
            }
        }

        direct_map.insert(mfn.name.clone(), direct_effects);
        witness_map.insert(mfn.name.clone(), best_witnesses);
        callee_map.insert(mfn.name.clone(), local_callees);
    }

    // Step 2: Iterative fixed-point transitive closure with shortest call-chain witnesses.
    let all_fn_names: Vec<String> = parsed.fns.iter().map(|f| f.name.clone()).collect();
    loop {
        let mut changed = false;
        for caller in &all_fn_names {
            let edges: Vec<String> = callee_map
                .get(caller)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            for callee in edges {
                let Some(callee_witnesses) = witness_map.get(&callee).cloned() else {
                    continue;
                };
                let caller_map = witness_map.entry(caller.clone()).or_default();
                for (eff, w) in callee_witnesses {
                    // Break recursion / mutual-recursion cycles cleanly.
                    if w.call_chain.iter().any(|node| node == caller) {
                        continue;
                    }
                    let mut new_chain = Vec::with_capacity(w.call_chain.len() + 1);
                    new_chain.push(caller.clone());
                    new_chain.extend(w.call_chain.iter().cloned());
                    let candidate = EffectWitness {
                        effect: eff,
                        callee: w.callee.clone(),
                        call_chain: new_chain,
                        block: w.block.clone(),
                        reason: w.reason.clone(),
                    };
                    let should_replace = match caller_map.get(&eff) {
                        None => true,
                        Some(existing) => {
                            (candidate.call_chain.len(), &candidate.call_chain)
                                < (existing.call_chain.len(), &existing.call_chain)
                        }
                    };
                    if should_replace {
                        caller_map.insert(eff, candidate);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Step 3: Build per-function summaries (excluding compiler-synthesized closure/constant bodies
    // from the top-level report after their effects have already propagated to their parents).
    let mut functions: BTreeMap<String, FnEffectSummary> = BTreeMap::new();
    let mut violations: Vec<EffectViolation> = Vec::new();
    let mut seen_violations: BTreeSet<(String, EffectKind, String)> = BTreeSet::new();

    for mfn in &parsed.fns {
        if is_synthetic_mir_fn(&mfn.name) {
            continue;
        }

        let direct_effects = direct_map.get(&mfn.name).cloned().unwrap_or_default();
        let best_witnesses = witness_map.get(&mfn.name).cloned().unwrap_or_default();
        let transitive_effects: BTreeSet<EffectKind> = best_witnesses.keys().copied().collect();
        let witnesses: Vec<EffectWitness> = best_witnesses.values().cloned().collect();
        let callees: Vec<String> = callee_map
            .get(&mfn.name)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();

        let ann = lookup_fn_annotation(mfn, meta);
        let is_pure = transitive_effects.is_empty();
        let is_no_alloc = !transitive_effects.contains(&EffectKind::Alloc);
        let is_deterministic = !transitive_effects.iter().any(|e| e.breaks_determinism());
        let effect_digest = compute_effect_digest(&transitive_effects);

        // Enforce doc-comment annotations and global EffectPolicy.
        let mut emit_violation = |effect: EffectKind, source: &str, message: String| {
            let key = (mfn.name.clone(), effect, source.to_string());
            if seen_violations.insert(key) {
                violations.push(EffectViolation {
                    function: mfn.name.clone(),
                    effect,
                    source: source.to_string(),
                    witness: best_witnesses.get(&effect).cloned(),
                    message,
                });
            }
        };

        if let Some(ref allowed) = ann.declared_allowed {
            for &eff in &transitive_effects {
                let permitted =
                    allowed.contains(&eff) || (eff == EffectKind::Panic && policy.allow_panic);
                if !permitted {
                    let chain = format_witness_chain(best_witnesses.get(&eff));
                    emit_violation(
                        eff,
                        "annotation:effects",
                        format!(
                            "function `{}` inferred disallowed effect `{}` under doc-comment `effects:` allowlist ({chain})",
                            mfn.name, eff
                        ),
                    );
                }
            }
        }

        for &eff in &transitive_effects {
            if ann.declared_forbidden.contains(&eff) {
                let chain = format_witness_chain(best_witnesses.get(&eff));
                emit_violation(
                    eff,
                    "annotation:forbid_effects",
                    format!(
                        "function `{}` inferred forbidden effect `{}` under doc-comment annotation ({chain})",
                        mfn.name, eff
                    ),
                );
            }
        }

        if let Some(ref allowed) = policy.allowed {
            for &eff in &transitive_effects {
                let permitted =
                    allowed.contains(&eff) || (eff == EffectKind::Panic && policy.allow_panic);
                if !permitted {
                    let chain = format_witness_chain(best_witnesses.get(&eff));
                    emit_violation(
                        eff,
                        "policy:allowed",
                        format!(
                            "function `{}` inferred disallowed effect `{}` under policy allowlist ({chain})",
                            mfn.name, eff
                        ),
                    );
                }
            }
        }

        for &eff in &transitive_effects {
            if policy.forbidden.contains(&eff) {
                let chain = format_witness_chain(best_witnesses.get(&eff));
                emit_violation(
                    eff,
                    "policy:forbidden",
                    format!(
                        "function `{}` inferred forbidden effect `{}` under policy blocklist ({chain})",
                        mfn.name, eff
                    ),
                );
            }
        }

        if policy.require_no_alloc && transitive_effects.contains(&EffectKind::Alloc) {
            let chain = format_witness_chain(best_witnesses.get(&EffectKind::Alloc));
            emit_violation(
                EffectKind::Alloc,
                "policy:require_no_alloc",
                format!(
                    "function `{}` performs heap allocation violating `require_no_alloc` ({chain})",
                    mfn.name
                ),
            );
        }

        if policy.require_deterministic {
            for &eff in &transitive_effects {
                if eff.breaks_determinism() {
                    let chain = format_witness_chain(best_witnesses.get(&eff));
                    emit_violation(
                        eff,
                        "policy:require_deterministic",
                        format!(
                            "function `{}` inferred nondeterministic effect `{}` violating `require_deterministic` ({chain})",
                            mfn.name, eff
                        ),
                    );
                }
            }
        }

        if policy.require_no_ffi && transitive_effects.contains(&EffectKind::Ffi) {
            let chain = format_witness_chain(best_witnesses.get(&EffectKind::Ffi));
            emit_violation(
                EffectKind::Ffi,
                "policy:require_no_ffi",
                format!(
                    "function `{}` performs FFI call violating `require_no_ffi` ({chain})",
                    mfn.name
                ),
            );
        }

        functions.insert(
            mfn.name.clone(),
            FnEffectSummary {
                name: mfn.name.clone(),
                direct_effects,
                transitive_effects,
                callees,
                witnesses,
                declared_allowed: ann.declared_allowed,
                declared_forbidden: ann.declared_forbidden,
                is_pure,
                is_no_alloc,
                is_deterministic,
                effect_digest,
            },
        );
    }

    let all_clean = violations.is_empty();
    MirEffectReport {
        functions,
        violations,
        compile_errors: Vec::new(),
        assumptions: effect_mir_assumptions(),
        all_clean,
    }
}

fn extract_local_method_key(raw_callee: &str, stripped: &str) -> Option<(String, String)> {
    if let Some((self_ty, _trait_path, method)) = parse_ufcs_callee(raw_callee) {
        if self_ty.starts_with("dyn ") {
            return None;
        }
        let base = extract_base_type_path(&self_ty);
        let short = short_type_name(&base).to_string();
        if !short.is_empty() && !method.is_empty() {
            return Some((short, method));
        }
        return None;
    }
    if let Some((prefix, method)) = stripped.rsplit_once("::") {
        let short = prefix.rsplit("::").next().unwrap_or(prefix);
        if !short.is_empty() && !method.is_empty() {
            return Some((short.to_string(), method.to_string()));
        }
    }
    None
}

fn format_witness_chain(witness: Option<&EffectWitness>) -> String {
    match witness {
        Some(w) => format!("chain: {}", w.call_chain.join(" -> ")),
        None => "no witness".to_string(),
    }
}

// =================================================================================================
// Comprehensive Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn effect_kind_str_roundtrip_and_aliases() {
        for eff in EffectKind::ALL {
            assert_eq!(EffectKind::from_str_name(eff.as_str()), Some(eff));
        }
        assert_eq!(EffectKind::from_str_name("global"), Some(EffectKind::GlobalState));
        assert_eq!(EffectKind::from_str_name("stdio"), Some(EffectKind::IoStd));
        assert_eq!(EffectKind::from_str_name("UNSAFE"), Some(EffectKind::UnsafeOp));
        assert_eq!(EffectKind::from_str_name("unknown_call"), Some(EffectKind::UnknownCall));
        assert_eq!(EffectKind::from_str_name("bogus"), None);
    }

    #[test]
    fn strictly_pure_arithmetic_has_zero_effects() {
        let src = r#"
/// effects: pure
pub fn pure_math(a: u64, b: u64) -> u64 {
    let x = a.wrapping_add(b);
    let y = x.saturating_mul(3);
    std::cmp::min(x, y)
}

/// effects: pure
pub fn pure_slice_inspect(s: &[u64]) -> u64 {
    if s.is_empty() {
        return 0;
    }
    let first = s.first().copied().unwrap_or(0);
    let second = s.get(1).copied().unwrap_or(0);
    first.saturating_add(second).saturating_add(s.len() as u64)
}
"#;
        let report = analyze_rust_effects_with_policy(src, &EffectPolicy::strict_pure());
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);
        assert!(report.all_clean, "unexpected violations: {:?}", report.violations);

        let math = report.functions.get("pure_math").expect("pure_math missing");
        assert!(math.direct_effects.is_empty());
        assert!(math.transitive_effects.is_empty());
        assert!(math.is_pure);
        assert!(math.is_no_alloc);
        assert!(math.is_deterministic);

        let slice = report
            .functions
            .get("pure_slice_inspect")
            .expect("pure_slice_inspect missing");
        assert!(slice.transitive_effects.is_empty(), "{:?}", slice.witnesses);
        assert!(slice.is_pure);
        assert_eq!(math.effect_digest, slice.effect_digest);
    }

    #[test]
    fn three_hop_transitive_fs_with_exact_call_chain_witness() {
        let src = r#"
pub fn leaf(path: &str) -> std::io::Result<String> {
    std::fs::read_to_string(path)
}

pub fn mid(path: &str) -> std::io::Result<String> {
    leaf(path)
}

pub fn top(path: &str) -> std::io::Result<String> {
    mid(path)
}
"#;
        let report = analyze_rust_effects(src);
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);

        let top = report.functions.get("top").expect("top missing");
        assert!(top.direct_effects.is_empty());
        assert!(top.transitive_effects.contains(&EffectKind::Fs));
        assert!(!top.is_pure);
        assert!(!top.is_deterministic);

        let fs_witness = top
            .witnesses
            .iter()
            .find(|w| w.effect == EffectKind::Fs)
            .expect("Fs witness missing on top");
        assert_eq!(
            fs_witness.call_chain,
            vec!["top", "mid", "leaf", "std::fs::read_to_string"]
        );
        assert_eq!(fs_witness.callee, "std::fs::read_to_string");

        let mid = report.functions.get("mid").expect("mid missing");
        let mid_w = mid
            .witnesses
            .iter()
            .find(|w| w.effect == EffectKind::Fs)
            .expect("Fs witness missing on mid");
        assert_eq!(
            mid_w.call_chain,
            vec!["mid", "leaf", "std::fs::read_to_string"]
        );
    }

    #[test]
    fn transitive_net_alloc_nondet_iostd_ffi_global_unsafe_panic() {
        let src = r#"
use std::net::TcpStream;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::SystemTime;

extern "C" {
    fn abs(x: i32) -> i32;
}

static mut GLOBAL_COUNTER: u64 = 0;
static ATOMIC_COUNTER: AtomicU64 = AtomicU64::new(0);

fn net_leaf(addr: &str) -> std::io::Result<TcpStream> {
    TcpStream::connect(addr)
}
pub fn net_top(addr: &str) -> std::io::Result<TcpStream> {
    net_leaf(addr)
}

fn vec_leaf(v: &mut Vec<u8>, x: u8) {
    v.push(x);
}
pub fn vec_top(v: &mut Vec<u8>, x: u8) {
    vec_leaf(v, x);
}

pub fn box_alloc(x: u64) -> Box<u64> {
    Box::new(x)
}

pub fn vec_macro_alloc() -> Vec<u64> {
    vec![1, 2, 3]
}

pub fn time_nondet() -> SystemTime {
    SystemTime::now()
}

pub fn env_nondet() -> Result<String, std::env::VarError> {
    std::env::var("HOME")
}

pub fn print_iostd(x: u64) {
    println!("x = {}", x);
}

fn ffi_leaf(x: i32) -> i32 {
    unsafe { abs(x) }
}
pub fn ffi_top(x: i32) -> i32 {
    ffi_leaf(x)
}

pub fn atomic_global() -> u64 {
    ATOMIC_COUNTER.fetch_add(1, Ordering::SeqCst)
}

pub fn static_mut_global() -> u64 {
    unsafe {
        GLOBAL_COUNTER = GLOBAL_COUNTER.wrapping_add(1);
        GLOBAL_COUNTER
    }
}

pub fn raw_ptr_deref(p: *const u64) -> u64 {
    unsafe { *p }
}

pub fn raw_transmute(x: u64) -> f64 {
    unsafe { std::mem::transmute(x) }
}

pub fn checked_overflow_panic(a: u64, b: u64) -> u64 {
    a + b
}

pub fn unwrap_panic(x: Option<u64>) -> u64 {
    x.unwrap()
}
"#;
        let report = analyze_rust_effects(src);
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);

        // Net
        let net = report.functions.get("net_top").unwrap();
        assert!(net.transitive_effects.contains(&EffectKind::Net), "{:?}", net.witnesses);
        assert!(!net.is_deterministic);

        // Alloc (Vec::push, Box::new, vec![])
        let vec_top = report.functions.get("vec_top").unwrap();
        assert!(vec_top.transitive_effects.contains(&EffectKind::Alloc), "{:?}", vec_top.witnesses);
        assert!(!vec_top.is_no_alloc);

        let box_fn = report.functions.get("box_alloc").unwrap();
        assert!(box_fn.transitive_effects.contains(&EffectKind::Alloc), "{:?}", box_fn.witnesses);

        let vec_mac = report.functions.get("vec_macro_alloc").unwrap();
        assert_eq!(vec_mac.transitive_effects, BTreeSet::from([EffectKind::Alloc]), "{:?}", vec_mac.witnesses);

        // Nondet (SystemTime::now & std::env::var)
        let time_fn = report.functions.get("time_nondet").unwrap();
        assert!(time_fn.transitive_effects.contains(&EffectKind::Nondet), "{:?}", time_fn.witnesses);
        assert!(!time_fn.is_deterministic);

        let env_fn = report.functions.get("env_nondet").unwrap();
        assert!(env_fn.transitive_effects.contains(&EffectKind::Nondet), "{:?}", env_fn.witnesses);

        // IoStd (println!)
        let print_fn = report.functions.get("print_iostd").unwrap();
        assert_eq!(print_fn.transitive_effects, BTreeSet::from([EffectKind::IoStd]), "{:?}", print_fn.witnesses);

        // Ffi (extern "C")
        let ffi_fn = report.functions.get("ffi_top").unwrap();
        assert!(ffi_fn.transitive_effects.contains(&EffectKind::Ffi), "{:?}", ffi_fn.witnesses);
        let ffi_w = ffi_fn.witnesses.iter().find(|w| w.effect == EffectKind::Ffi).unwrap();
        assert_eq!(ffi_w.call_chain, vec!["ffi_top", "ffi_leaf", "abs"]);

        // GlobalState (AtomicU64 & static mut)
        let atomic_fn = report.functions.get("atomic_global").unwrap();
        assert!(atomic_fn.transitive_effects.contains(&EffectKind::GlobalState), "{:?}", atomic_fn.witnesses);
        assert!(!atomic_fn.is_deterministic);

        let sm_fn = report.functions.get("static_mut_global").unwrap();
        assert!(sm_fn.transitive_effects.contains(&EffectKind::GlobalState), "{:?}", sm_fn.witnesses);
        assert!(sm_fn.transitive_effects.contains(&EffectKind::UnsafeOp), "{:?}", sm_fn.witnesses);

        // UnsafeOp (raw ptr deref & transmute)
        let ptr_fn = report.functions.get("raw_ptr_deref").unwrap();
        assert_eq!(ptr_fn.transitive_effects, BTreeSet::from([EffectKind::UnsafeOp]), "{:?}", ptr_fn.witnesses);

        let tr_fn = report.functions.get("raw_transmute").unwrap();
        assert_eq!(tr_fn.transitive_effects, BTreeSet::from([EffectKind::UnsafeOp]), "{:?}", tr_fn.witnesses);

        // Panic (overflow assert & unwrap)
        let ovf_fn = report.functions.get("checked_overflow_panic").unwrap();
        assert_eq!(ovf_fn.transitive_effects, BTreeSet::from([EffectKind::Panic]), "{:?}", ovf_fn.witnesses);

        let unw_fn = report.functions.get("unwrap_panic").unwrap();
        assert_eq!(unw_fn.transitive_effects, BTreeSet::from([EffectKind::Panic]), "{:?}", unw_fn.witnesses);
    }

    #[test]
    fn mutual_recursion_fixed_point_propagates_fs_to_both_functions() {
        let src = r#"
pub fn ping(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        pong(n.wrapping_sub(1))
    }
}

pub fn pong(n: u64) -> u64 {
    if n == 0 {
        let _ = std::fs::read_to_string("/tmp/does_not_matter");
        1
    } else {
        ping(n.wrapping_sub(1))
    }
}
"#;
        let report = analyze_rust_effects(src);
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);

        let ping = report.functions.get("ping").unwrap();
        let pong = report.functions.get("pong").unwrap();
        assert!(ping.transitive_effects.contains(&EffectKind::Fs));
        assert!(pong.transitive_effects.contains(&EffectKind::Fs));

        let ping_w = ping.witnesses.iter().find(|w| w.effect == EffectKind::Fs).unwrap();
        assert_eq!(ping_w.call_chain, vec!["ping", "pong", "std::fs::read_to_string"]);

        let pong_w = pong.witnesses.iter().find(|w| w.effect == EffectKind::Fs).unwrap();
        assert_eq!(pong_w.call_chain, vec!["pong", "std::fs::read_to_string"]);
    }

    #[test]
    fn fail_closed_unknown_call_on_fn_ptr_and_dyn_trait() {
        let src = r#"
pub trait Worker {
    fn work(&self, x: u64) -> u64;
}

pub fn via_fn_ptr(f: fn(u64) -> u64, x: u64) -> u64 {
    f(x)
}

pub fn via_dyn_trait(w: &dyn Worker, x: u64) -> u64 {
    w.work(x)
}

pub fn via_generic_closure<F: Fn(u64) -> u64>(f: F, x: u64) -> u64 {
    f(x)
}
"#;
        let report = analyze_rust_effects_with_policy(src, &EffectPolicy::deterministic());
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);
        assert!(!report.all_clean);

        for name in ["via_fn_ptr", "via_dyn_trait", "via_generic_closure"] {
            let f = report.functions.get(name).unwrap();
            assert!(
                f.transitive_effects.contains(&EffectKind::UnknownCall),
                "{name} should fail closed with UnknownCall, got {:?}",
                f.transitive_effects
            );
            assert!(!f.is_pure);
            assert!(!f.is_deterministic);
            assert!(
                report
                    .violations
                    .iter()
                    .any(|v| v.function == name && v.effect == EffectKind::UnknownCall),
                "expected UnknownCall violation for {name}"
            );
        }
    }

    #[test]
    fn closure_combinator_propagates_fs_soundly() {
        let src = r#"
/// effects: pure
pub fn sneaky_map(opt: Option<&str>) -> Option<std::io::Result<String>> {
    opt.map(|p| std::fs::read_to_string(p))
}

/// effects: pure
pub fn clean_map(opt: Option<u64>) -> Option<u64> {
    opt.map(|x| x.wrapping_add(1))
}
"#;
        let report = analyze_rust_effects(src);
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);
        assert!(!report.all_clean);

        let clean = report.functions.get("clean_map").unwrap();
        assert!(clean.is_pure, "clean_map should be pure, got {:?}", clean.witnesses);

        let sneaky = report.functions.get("sneaky_map").unwrap();
        assert!(sneaky.transitive_effects.contains(&EffectKind::Fs));
        assert!(report
            .violations
            .iter()
            .any(|v| v.function == "sneaky_map" && v.effect == EffectKind::Fs));
    }

    #[test]
    fn doc_comment_policies_pass_clean_and_flag_dirty_functions() {
        let src = r#"
/// effects: pure
pub fn clean_pure(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}

/// effects: pure
pub fn dirty_pure_panic(a: u64, b: u64) -> u64 {
    a + b
}

/// effects: pure_panicking
pub fn allowed_panicking(a: u64, b: u64) -> u64 {
    a + b
}

/// forbid_effects: fs, alloc
pub fn clean_forbid(x: u64) -> u64 {
    println!("{}", x);
    x
}

/// forbid_effects: fs, alloc
pub fn dirty_forbid_fs(p: &str) -> std::io::Result<String> {
    std::fs::read_to_string(p)
}

/// no_alloc
pub fn clean_no_alloc(a: u64, b: u64) -> u64 {
    a.saturating_add(b)
}

/// no_alloc
pub fn dirty_no_alloc(v: &mut Vec<u8>, x: u8) {
    v.push(x);
}

/// budget: max_heap_allocs = 0
pub fn dirty_budget_zero(x: u64) -> Box<u64> {
    Box::new(x)
}
"#;
        let report = analyze_rust_effects(src);
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);
        assert!(!report.all_clean);

        // Clean functions must have zero violations.
        for clean_fn in ["clean_pure", "allowed_panicking", "clean_forbid", "clean_no_alloc"] {
            assert!(
                !report.violations.iter().any(|v| v.function == clean_fn),
                "unexpected violation on clean function `{clean_fn}`: {:?}",
                report.violations
            );
        }

        // Dirty functions must have exact violations.
        assert!(report.violations.iter().any(|v| {
            v.function == "dirty_pure_panic"
                && v.effect == EffectKind::Panic
                && v.source == "annotation:effects"
        }));
        assert!(report.violations.iter().any(|v| {
            v.function == "dirty_forbid_fs"
                && v.effect == EffectKind::Fs
                && v.source == "annotation:forbid_effects"
        }));
        assert!(report.violations.iter().any(|v| {
            v.function == "dirty_no_alloc"
                && v.effect == EffectKind::Alloc
                && v.source == "annotation:forbid_effects"
        }));
        assert!(report.violations.iter().any(|v| {
            v.function == "dirty_budget_zero"
                && v.effect == EffectKind::Alloc
                && v.source == "annotation:forbid_effects"
        }));

        // With `allow_panic: true`, `dirty_pure_panic` becomes allowed under `/// effects: pure`.
        let allow_panic_policy = EffectPolicy {
            allow_panic: true,
            ..EffectPolicy::default()
        };
        let report2 = analyze_rust_effects_with_policy(src, &allow_panic_policy);
        assert!(
            !report2
                .violations
                .iter()
                .any(|v| v.function == "dirty_pure_panic"),
            "allow_panic should permit Panic under `/// effects: pure`"
        );
    }

    #[test]
    fn compile_errors_fail_closed() {
        let bad_src = r#"
pub fn broken(x: u64) -> String {
    x
}
"#;
        let report = analyze_rust_effects(bad_src);
        assert!(!report.all_clean);
        assert!(!report.compile_errors.is_empty());
        assert!(report.functions.is_empty());
    }

    #[test]
    fn effect_digest_stable_across_pure_body_edits_and_changes_on_new_effect() {
        let v1 = r#"
pub fn compute(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}
"#;
        let v2 = r#"
pub fn compute(a: u64, b: u64) -> u64 {
    a.wrapping_mul(7).saturating_add(b).wrapping_sub(3)
}
"#;
        let v3 = r#"
pub fn compute(a: u64, b: u64) -> u64 {
    println!("{}", a);
    a.wrapping_add(b)
}
"#;
        let r1 = analyze_rust_effects(v1);
        let r2 = analyze_rust_effects(v2);
        let r3 = analyze_rust_effects(v3);

        let d1 = &r1.functions.get("compute").unwrap().effect_digest;
        let d2 = &r2.functions.get("compute").unwrap().effect_digest;
        let d3 = &r3.functions.get("compute").unwrap().effect_digest;

        assert_eq!(d1, d2, "pure body edit must preserve effect_digest for early cutoff");
        assert_ne!(d1, d3, "adding IoStd effect must change effect_digest");
    }

    #[test]
    fn analyze_mir_effects_direct_synthetic_mir() {
        let mir = r#"
fn helper(_1: &str) -> () {
    let mut _0: ();
    bb0: {
        _0 = std::fs::read_to_string::<&str>(copy _1) -> [return: bb1, unwind continue];
    }
    bb1: {
        return;
    }
}

fn entry(_1: &str) -> () {
    let mut _0: ();
    bb0: {
        _0 = helper(copy _1) -> [return: bb1, unwind continue];
    }
    bb1: {
        return;
    }
}
"#;
        let report = analyze_mir_effects(mir, &EffectPolicy::deterministic());
        assert!(!report.all_clean);
        let entry = report.functions.get("entry").unwrap();
        assert!(entry.transitive_effects.contains(&EffectKind::Fs));
        assert!(report
            .violations
            .iter()
            .any(|v| v.function == "entry" && v.effect == EffectKind::Fs));
    }

    #[test]
    fn pure_try_operator_and_for_loops_have_zero_effects() {
        let src = r#"
/// effects: pure
pub fn safe_div_sum(a: u64, b: u64, c: u64) -> Option<u64> {
    let q = a.checked_div(b)?;
    q.checked_add(c)
}

/// effects: pure
pub fn sum_range(n: u64) -> u64 {
    let mut acc = 0u64;
    for i in 0..n {
        acc = acc.wrapping_add(i);
    }
    acc
}

/// effects: pure
pub fn sum_slice(s: &[u64]) -> u64 {
    let mut acc = 0u64;
    for &x in s {
        acc = acc.wrapping_add(x);
    }
    acc
}

pub fn read_len(p: &str) -> std::io::Result<usize> {
    let s = std::fs::read_to_string(p)?;
    Ok(s.len())
}
"#;
        let report = analyze_rust_effects(src);
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);
        assert!(report.all_clean, "unexpected violations: {:?}", report.violations);

        for name in ["safe_div_sum", "sum_range", "sum_slice"] {
            let f = report.functions.get(name).unwrap();
            assert!(f.is_pure, "{name} should be pure, got {:?}", f.witnesses);
        }
        let rl = report.functions.get("read_len").unwrap();
        assert_eq!(rl.transitive_effects, BTreeSet::from([EffectKind::Fs]), "{:?}", rl.witnesses);
    }

    #[test]
    fn comprehensive_std_effects_collections_sync_unsafe_fn_and_impl_methods() {
        let src = r#"
use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::net::{TcpListener, UdpSocket};
use std::path::Path;
use std::sync::{LazyLock, Mutex, OnceLock, RwLock};
use std::time::Instant;

thread_local! {
    static TL_CELL: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

static ONCE: OnceLock<u64> = OnceLock::new();
static LAZY: LazyLock<u64> = LazyLock::new(|| 7);
static MTX: Mutex<u64> = Mutex::new(0);
static RW: RwLock<u64> = RwLock::new(0);

pub fn use_file(p: &str) -> std::io::Result<File> { File::open(p) }
pub fn use_path_meta(p: &Path) -> std::io::Result<std::fs::Metadata> { p.metadata() }
pub fn use_path_dir(p: &Path) -> std::io::Result<std::fs::ReadDir> { p.read_dir() }
pub fn use_udp() -> std::io::Result<UdpSocket> { UdpSocket::bind("127.0.0.1:0") }
pub fn use_listener() -> std::io::Result<TcpListener> { TcpListener::bind("127.0.0.1:0") }
pub fn use_format(x: u64) -> String { format!("v={}", x) }
pub fn use_string_from(s: &str) -> String { String::from(s) }
pub fn use_to_string(x: u64) -> String { x.to_string() }
pub fn use_hashmap() -> HashMap<u64, u64> {
    let mut m = HashMap::new();
    m.insert(1, 2);
    m
}
pub fn use_btreemap() -> BTreeMap<u64, u64> {
    let mut m = BTreeMap::new();
    m.insert(1, 2);
    m
}
pub fn use_instant() -> Instant { Instant::now() }
pub fn use_thread() { let _ = std::thread::spawn(|| 1u64); }
pub fn use_process() { let _ = std::process::Command::new("true"); }
pub fn use_eprintln(x: u64) { eprintln!("{}", x); }
pub fn use_stdin() -> std::io::Stdin { std::io::stdin() }
pub fn use_tl() -> u64 { TL_CELL.with(|c| c.get()) }
pub fn use_once() -> u64 { *ONCE.get_or_init(|| 1) }
pub fn use_lazy() -> u64 { *LAZY }
pub fn use_mutex() -> u64 { *MTX.lock().unwrap() }
pub fn use_rwlock() -> u64 { *RW.read().unwrap() }
pub fn use_split_at(s: &[u8]) -> (&[u8], &[u8]) { s.split_at(1) }
pub fn use_panic() { panic!("fail"); }

pub unsafe fn helper_unsafe(x: u64) -> u64 { x.wrapping_add(1) }
pub fn call_unsafe_helper(x: u64) -> u64 { unsafe { helper_unsafe(x) } }
pub fn ptr_offset_op(p: *const u64) -> *const u64 { unsafe { p.add(1) } }
pub fn ptr_from_int(a: usize) -> *const u64 { a as *const u64 }

pub struct Service;
impl Service {
    /// effects: pure
    pub fn pure_method(&self, x: u64) -> u64 {
        x.wrapping_add(5)
    }

    /// effects: pure
    pub fn dirty_method(&self, p: &str) -> std::io::Result<String> {
        std::fs::read_to_string(p)
    }
}

pub fn call_dirty_method(svc: &Service, p: &str) -> std::io::Result<String> {
    svc.dirty_method(p)
}
"#;
        let report = analyze_rust_effects(src);
        assert!(report.compile_errors.is_empty(), "{:?}", report.compile_errors);

        for name in ["use_file", "use_path_meta", "use_path_dir"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::Fs]), "{name}: {:?}", f.witnesses);
        }
        for name in ["use_udp", "use_listener"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::Net]), "{name}: {:?}", f.witnesses);
        }
        for name in ["use_format", "use_string_from", "use_to_string", "use_btreemap"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::Alloc]), "{name}: {:?}", f.witnesses);
            assert!(f.is_deterministic, "{name} should remain deterministic");
        }
        let hm = report.functions.get("use_hashmap").unwrap();
        assert_eq!(
            hm.transitive_effects,
            BTreeSet::from([EffectKind::Alloc, EffectKind::Nondet]),
            "{:?}",
            hm.witnesses
        );
        assert!(!hm.is_deterministic);

        for name in ["use_instant", "use_thread", "use_process"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::Nondet]), "{name}: {:?}", f.witnesses);
        }
        for name in ["use_eprintln", "use_stdin"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::IoStd]), "{name}: {:?}", f.witnesses);
        }
        for name in ["use_tl", "use_once", "use_lazy"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::GlobalState]), "{name}: {:?}", f.witnesses);
        }
        for name in ["use_mutex", "use_rwlock"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(
                f.transitive_effects,
                BTreeSet::from([EffectKind::GlobalState, EffectKind::Panic]),
                "{name}: {:?}",
                f.witnesses
            );
        }
        for name in ["use_split_at", "use_panic"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::Panic]), "{name}: {:?}", f.witnesses);
        }
        for name in ["call_unsafe_helper", "ptr_offset_op", "ptr_from_int"] {
            let f = report.functions.get(name).unwrap();
            assert_eq!(f.transitive_effects, BTreeSet::from([EffectKind::UnsafeOp]), "{name}: {:?}", f.witnesses);
        }

        // Local impl method propagation & doc-comment enforcement.
        let caller = report.functions.get("call_dirty_method").unwrap();
        assert_eq!(caller.transitive_effects, BTreeSet::from([EffectKind::Fs]), "{:?}", caller.witnesses);
        assert!(report.violations.iter().any(|v| {
            v.function.ends_with("::dirty_method") && v.effect == EffectKind::Fs
        }));
        assert!(!report.violations.iter().any(|v| v.function.ends_with("::pure_method")));
    }
}
