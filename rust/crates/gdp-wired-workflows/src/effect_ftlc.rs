//! Whole-Program C/C++ Effect Auditor driven by FTLC `--facts=<file>` (`gdp-wired/effect_ftlc`).
//!
//! Mirrors [`crate::effect_mir`] (`rustc --emit=mir` effect inference) for native C23/C++23/C++26
//! programs compiled with FTLC (`ftlc --facts=<file>`, schema `ftlc_facts: 1`).
//!
//! Computes exact fixed-point transitive effect sets (`Alloc`, `Syscall`, `MayThrow`, `UnknownCall`)
//! with shortest concrete call-chain witnesses, enforces declarative policy budgets (`no-alloc`,
//! `no-syscall`, `no-throw`, `no-unknown-call`, `pure`), and produces deterministic SHA-256 digests.

use crate::emit_rs::sha256_hex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::process::Command;

/// Fail-closed C/C++ effect lattice inferred from FTLC `--facts` JSON.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FtlcEffectKind {
    Alloc,
    Syscall,
    MayThrow,
    UnknownCall,
}

impl FtlcEffectKind {
    pub const ALL: [FtlcEffectKind; 4] = [
        FtlcEffectKind::Alloc,
        FtlcEffectKind::Syscall,
        FtlcEffectKind::MayThrow,
        FtlcEffectKind::UnknownCall,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            FtlcEffectKind::Alloc => "alloc",
            FtlcEffectKind::Syscall => "syscall",
            FtlcEffectKind::MayThrow => "may_throw",
            FtlcEffectKind::UnknownCall => "unknown_call",
        }
    }
}

impl fmt::Display for FtlcEffectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Raw `ftlc_facts: 1` site record (`may_throw` / `allocates` / `syscall`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcFactSite {
    #[serde(default)]
    pub what: Option<String>,
    #[serde(default)]
    pub callee: Option<String>,
    #[serde(default)]
    pub at: Option<String>,
}

/// Raw call edge in FTLC facts JSON.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcFactCall {
    pub callee: String,
    #[serde(default)]
    pub at: Option<String>,
    #[serde(default)]
    pub why: Option<String>,
}

/// Raw inlined callee in FTLC facts JSON.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcFactInlined {
    pub callee: String,
    #[serde(default)]
    pub at: Option<String>,
}

/// Raw function entry in FTLC facts JSON.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcFactFunction {
    pub name: String,
    #[serde(default)]
    pub shown: Option<String>,
    #[serde(default)]
    pub at: Option<String>,
    #[serde(default)]
    pub runtime: bool,
    #[serde(default)]
    pub code_bytes: u64,
    #[serde(default)]
    pub frame_bytes: u64,
    #[serde(default)]
    pub inlined: Vec<FtlcFactInlined>,
    #[serde(default)]
    pub calls: Vec<FtlcFactCall>,
    #[serde(default)]
    pub may_throw: Option<FtlcFactSite>,
    #[serde(default)]
    pub allocates: Option<FtlcFactSite>,
    #[serde(default)]
    pub syscall: Option<FtlcFactSite>,
}

/// Top-level `ftlc --facts=<file>` JSON schema (`ftlc_facts: 1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcFactsDocument {
    pub ftlc_facts: u32,
    pub opt: u32,
    pub functions: Vec<FtlcFactFunction>,
}

/// Shortest call-chain witness explaining why a function inferred an [`FtlcEffectKind`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcEffectWitness {
    pub effect: FtlcEffectKind,
    pub callee: String,
    pub call_chain: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub at: Option<String>,
    pub reason: String,
}

/// Policy and budget configuration for FTLC C/C++ effect auditing.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcEffectPolicy {
    pub allowed: Option<BTreeSet<FtlcEffectKind>>,
    pub forbidden: BTreeSet<FtlcEffectKind>,
    pub target_functions: Option<BTreeSet<String>>,
    pub include_runtime: bool,
    pub exclude_main: bool,
    pub flag_indirect_as_unknown: bool,
}

impl Default for FtlcEffectPolicy {
    fn default() -> Self {
        Self {
            allowed: None,
            forbidden: BTreeSet::new(),
            target_functions: None,
            include_runtime: false,
            exclude_main: false,
            flag_indirect_as_unknown: true,
        }
    }
}

impl FtlcEffectPolicy {
    pub fn no_alloc() -> Self {
        let mut p = Self::default();
        p.forbidden.insert(FtlcEffectKind::Alloc);
        p
    }

    pub fn no_syscall() -> Self {
        let mut p = Self::default();
        p.forbidden.insert(FtlcEffectKind::Syscall);
        p
    }

    pub fn no_throw() -> Self {
        let mut p = Self::default();
        p.forbidden.insert(FtlcEffectKind::MayThrow);
        p
    }

    pub fn strict_pure() -> Self {
        Self {
            allowed: Some(BTreeSet::new()),
            ..Self::default()
        }
    }

    pub fn from_budgets(budgets: &[&str]) -> Result<Self, String> {
        let mut p = Self::default();
        for &b in budgets {
            match b.trim().to_ascii_lowercase().as_str() {
                "no-alloc" | "no_alloc" => {
                    p.forbidden.insert(FtlcEffectKind::Alloc);
                }
                "no-syscall" | "no_syscall" => {
                    p.forbidden.insert(FtlcEffectKind::Syscall);
                }
                "no-throw" | "no_throw" => {
                    p.forbidden.insert(FtlcEffectKind::MayThrow);
                }
                "no-unknown-call" | "no_unknown_call" => {
                    p.forbidden.insert(FtlcEffectKind::UnknownCall);
                }
                "pure" => {
                    p.allowed = Some(BTreeSet::new());
                }
                other => return Err(format!("unknown FTLC effect budget `{other}`")),
            }
        }
        Ok(p)
    }

    pub fn for_functions(mut self, names: &[&str]) -> Self {
        self.target_functions = Some(names.iter().map(|s| (*s).to_string()).collect());
        self
    }
}

/// A policy violation detected on a specific C/C++ function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcEffectViolation {
    pub function: String,
    pub effect: FtlcEffectKind,
    pub rule: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<FtlcEffectWitness>,
    pub message: String,
}

/// Inferred direct/transitive effect summary for one function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcFnEffectSummary {
    pub name: String,
    pub shown: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub at: Option<String>,
    pub runtime: bool,
    pub code_bytes: u64,
    pub frame_bytes: u64,
    pub direct_effects: BTreeSet<FtlcEffectKind>,
    pub transitive_effects: BTreeSet<FtlcEffectKind>,
    pub callees: Vec<String>,
    pub inlined: Vec<String>,
    pub witnesses: Vec<FtlcEffectWitness>,
    pub is_pure: bool,
    pub is_no_alloc: bool,
    pub is_no_syscall: bool,
    pub is_no_throw: bool,
    pub effect_digest: String,
}

/// Full whole-program FTLC `--facts` effect auditing report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FtlcEffectReport {
    pub opt: u32,
    pub functions: BTreeMap<String, FtlcFnEffectSummary>,
    pub violations: Vec<FtlcEffectViolation>,
    pub compile_errors: Vec<String>,
    pub assumptions: Vec<String>,
    pub all_clean: bool,
    pub report_digest: String,
}

/// Options for invoking `ftlc --facts=<file>` on C/C++ source code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FtlcAnalyzeOptions {
    pub ftlc_bin: String,
    pub opt_level: u8,
    pub cpp: bool,
    pub extra_flags: Vec<String>,
    pub policy: FtlcEffectPolicy,
}

impl Default for FtlcAnalyzeOptions {
    fn default() -> Self {
        Self {
            ftlc_bin: "ftlc".to_string(),
            opt_level: 0,
            cpp: false,
            extra_flags: Vec::new(),
            policy: FtlcEffectPolicy::default(),
        }
    }
}

pub fn effect_ftlc_assumptions() -> Vec<String> {
    vec![
        "Whole-program C/C++ facts are extracted via `ftlc --facts=<file>` (schema `ftlc_facts: 1`); compile errors fail closed with `all_clean = false`.".into(),
        "Default auditing compiles at `-O0` so helper functions are preserved uninlined for exact per-function budget checks; `-O3` is supported for post-optimization whole-program audits.".into(),
        "Direct effects combine FTLC's `allocates`, `syscall`, and `may_throw` records with FTLC exception/allocator runtime calls (`__ftl_alloc_exc`, `__ftl_uncaught`, `__ftl_throw`, `malloc`, etc.) so uncaught C++ throws without catch handlers are soundly flagged as `MayThrow`.".into(),
        "Indirect calls lower via FTLC's synthesized `__ftl_fnptr_call<Sig>` dispatch tables: effects propagate transitively from all address-taken targets, and indirect dispatch is flagged `UnknownCall` by default.".into(),
        "Unresolved external callees outside the curated pure intrinsic allowlist fail closed as `UnknownCall`.".into(),
    ]
}

const PURE_EXTERNAL: &[&str] = &[
    "__builtin_expect",
    "__builtin_unreachable",
    "__builtin_ctz",
    "__builtin_clz",
    "__builtin_popcount",
    "__builtin_is_constant_evaluated",
    "__builtin_trap",
    "memcpy",
    "memmove",
    "memset",
    "memcmp",
    "strlen",
    "strcmp",
    "strncmp",
];

const ALLOC_CALLEES: &[&str] = &[
    "malloc",
    "calloc",
    "realloc",
    "aligned_alloc",
    "posix_memalign",
    "__ftl_malloc_slow",
    "__ftl_alloc",
    "__ftl_alloc_exc",
    "__ftl_str_set_slow",
    "operator new",
    "operator new[]",
];

const THROW_CALLEES: &[&str] = &[
    "__ftl_alloc_exc",
    "__ftl_throw",
    "__ftl_rethrow",
    "__ftl_uncaught",
    "__cxa_throw",
    "__cxa_rethrow",
    "__cxa_allocate_exception",
];

fn is_synthetic_dispatch(name: &str) -> bool {
    name.starts_with("__ftl_fnptr_call<") || name.ends_with(".dispatch")
}

fn is_runtime_helper(fn_def: &FtlcFactFunction) -> bool {
    fn_def.runtime || fn_def.name.starts_with("__ftl_") || fn_def.name.ends_with(".dispatch")
}

/// Strictly parse an `ftlc_facts: 1` JSON document.
pub fn parse_ftlc_facts_json(json_str: &str) -> Result<FtlcFactsDocument, String> {
    let doc: FtlcFactsDocument =
        serde_json::from_str(json_str).map_err(|e| format!("ftlc_facts parse error: {e}"))?;
    if doc.ftlc_facts != 1 {
        return Err(format!(
            "unsupported ftlc_facts schema version {} (expected 1)",
            doc.ftlc_facts
        ));
    }
    Ok(doc)
}

/// Analyze an `ftlc_facts: 1` JSON document with default policy.
pub fn analyze_ftlc_facts_json(json_str: &str) -> FtlcEffectReport {
    analyze_ftlc_facts_json_with_policy(json_str, &FtlcEffectPolicy::default())
}

/// Analyze an `ftlc_facts: 1` JSON document against `policy`.
pub fn analyze_ftlc_facts_json_with_policy(
    json_str: &str,
    policy: &FtlcEffectPolicy,
) -> FtlcEffectReport {
    let doc = match parse_ftlc_facts_json(json_str) {
        Ok(d) => d,
        Err(e) => {
            return FtlcEffectReport {
                opt: 0,
                functions: BTreeMap::new(),
                violations: Vec::new(),
                compile_errors: vec![e.clone()],
                assumptions: effect_ftlc_assumptions(),
                all_clean: false,
                report_digest: format!("sha256:{}", sha256_hex(e.as_bytes())),
            };
        }
    };
    analyze_ftlc_facts_doc(&doc, policy)
}

fn record_effect(
    direct: &mut BTreeMap<String, BTreeSet<FtlcEffectKind>>,
    trans: &mut BTreeMap<String, BTreeSet<FtlcEffectKind>>,
    witnesses: &mut BTreeMap<String, BTreeMap<FtlcEffectKind, FtlcEffectWitness>>,
    fn_name: &str,
    w: FtlcEffectWitness,
    is_direct: bool,
) -> bool {
    if is_direct {
        direct.entry(fn_name.to_string()).or_default().insert(w.effect);
    }
    let added = trans.entry(fn_name.to_string()).or_default().insert(w.effect);
    let wm = witnesses.entry(fn_name.to_string()).or_default();
    let replace = wm
        .get(&w.effect)
        .is_none_or(|cur| w.call_chain.len() < cur.call_chain.len());
    if replace {
        wm.insert(w.effect, w);
        return true;
    }
    added
}

/// Compute exact fixed-point transitive effects & policy violations from a parsed [`FtlcFactsDocument`].
pub fn analyze_ftlc_facts_doc(
    doc: &FtlcFactsDocument,
    policy: &FtlcEffectPolicy,
) -> FtlcEffectReport {
    let by_name: BTreeMap<&str, &FtlcFactFunction> =
        doc.functions.iter().map(|f| (f.name.as_str(), f)).collect();

    let mut direct: BTreeMap<String, BTreeSet<FtlcEffectKind>> = BTreeMap::new();
    let mut trans: BTreeMap<String, BTreeSet<FtlcEffectKind>> = BTreeMap::new();
    let mut witnesses: BTreeMap<String, BTreeMap<FtlcEffectKind, FtlcEffectWitness>> =
        BTreeMap::new();
    let mut edges: BTreeMap<String, Vec<FtlcFactCall>> = BTreeMap::new();

    for f in &doc.functions {
        direct.entry(f.name.clone()).or_default();
        trans.entry(f.name.clone()).or_default();
        witnesses.entry(f.name.clone()).or_default();

        let mut call_list = f.calls.clone();
        for inl in &f.inlined {
            call_list.push(FtlcFactCall {
                callee: inl.callee.clone(),
                at: inl.at.clone(),
                why: Some("inlined".to_string()),
            });
        }
        edges.insert(f.name.clone(), call_list.clone());

        if let Some(al) = &f.allocates {
            let target = al
                .callee
                .clone()
                .or_else(|| al.what.clone())
                .unwrap_or_else(|| f.name.clone());
            let chain = if let Some(c) = &al.callee {
                vec![f.name.clone(), c.clone()]
            } else {
                vec![f.name.clone()]
            };
            record_effect(
                &mut direct,
                &mut trans,
                &mut witnesses,
                &f.name,
                FtlcEffectWitness {
                    effect: FtlcEffectKind::Alloc,
                    callee: target.clone(),
                    call_chain: chain,
                    at: al.at.clone().or_else(|| f.at.clone()),
                    reason: format!("FTLC facts allocates ({target})"),
                },
                true,
            );
        }
        if let Some(sc) = &f.syscall {
            let target = sc
                .callee
                .clone()
                .or_else(|| sc.what.clone())
                .unwrap_or_else(|| f.name.clone());
            let chain = if let Some(c) = &sc.callee {
                vec![f.name.clone(), c.clone()]
            } else {
                vec![f.name.clone()]
            };
            record_effect(
                &mut direct,
                &mut trans,
                &mut witnesses,
                &f.name,
                FtlcEffectWitness {
                    effect: FtlcEffectKind::Syscall,
                    callee: target.clone(),
                    call_chain: chain,
                    at: sc.at.clone().or_else(|| f.at.clone()),
                    reason: format!("FTLC facts syscall ({target})"),
                },
                true,
            );
        }
        if let Some(mt) = &f.may_throw {
            let target = mt
                .callee
                .clone()
                .or_else(|| mt.what.clone())
                .unwrap_or_else(|| f.name.clone());
            let chain = if let Some(c) = &mt.callee {
                vec![f.name.clone(), c.clone()]
            } else {
                vec![f.name.clone()]
            };
            record_effect(
                &mut direct,
                &mut trans,
                &mut witnesses,
                &f.name,
                FtlcEffectWitness {
                    effect: FtlcEffectKind::MayThrow,
                    callee: target.clone(),
                    call_chain: chain,
                    at: mt.at.clone().or_else(|| f.at.clone()),
                    reason: format!("FTLC facts may_throw ({target})"),
                },
                true,
            );
        }

        for c in &call_list {
            let cname = c.callee.as_str();
            if ALLOC_CALLEES.contains(&cname) {
                record_effect(
                    &mut direct,
                    &mut trans,
                    &mut witnesses,
                    &f.name,
                    FtlcEffectWitness {
                        effect: FtlcEffectKind::Alloc,
                        callee: c.callee.clone(),
                        call_chain: vec![f.name.clone(), c.callee.clone()],
                        at: c.at.clone().or_else(|| f.at.clone()),
                        reason: format!("calls allocator `{cname}`"),
                    },
                    true,
                );
            }
            if THROW_CALLEES.contains(&cname) {
                record_effect(
                    &mut direct,
                    &mut trans,
                    &mut witnesses,
                    &f.name,
                    FtlcEffectWitness {
                        effect: FtlcEffectKind::MayThrow,
                        callee: c.callee.clone(),
                        call_chain: vec![f.name.clone(), c.callee.clone()],
                        at: c.at.clone().or_else(|| f.at.clone()),
                        reason: format!("calls exception runtime `{cname}`"),
                    },
                    true,
                );
            }
            if policy.flag_indirect_as_unknown && is_synthetic_dispatch(cname) {
                record_effect(
                    &mut direct,
                    &mut trans,
                    &mut witnesses,
                    &f.name,
                    FtlcEffectWitness {
                        effect: FtlcEffectKind::UnknownCall,
                        callee: c.callee.clone(),
                        call_chain: vec![f.name.clone(), c.callee.clone()],
                        at: c.at.clone().or_else(|| f.at.clone()),
                        reason: format!("indirect/dynamic dispatch `{cname}`"),
                    },
                    true,
                );
            }
            if !by_name.contains_key(cname)
                && !PURE_EXTERNAL.contains(&cname)
                && !ALLOC_CALLEES.contains(&cname)
                && !THROW_CALLEES.contains(&cname)
            {
                record_effect(
                    &mut direct,
                    &mut trans,
                    &mut witnesses,
                    &f.name,
                    FtlcEffectWitness {
                        effect: FtlcEffectKind::UnknownCall,
                        callee: c.callee.clone(),
                        call_chain: vec![f.name.clone(), c.callee.clone()],
                        at: c.at.clone().or_else(|| f.at.clone()),
                        reason: format!("unresolved external call `{cname}`"),
                    },
                    true,
                );
            }
        }
    }

    // Iterative fixed-point transitive closure
    let max_iter = (doc.functions.len() * 4 + 16).max(16);
    for _ in 0..max_iter {
        let mut changed = false;
        let snapshot: Vec<(String, Vec<FtlcFactCall>)> =
            edges.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        for (fname, calls) in snapshot {
            for c in calls {
                let callee_ws: Vec<FtlcEffectWitness> = witnesses
                    .get(&c.callee)
                    .map(|m| m.values().cloned().collect())
                    .unwrap_or_default();
                for cw in callee_ws {
                    if cw.call_chain.iter().any(|s| s == &fname) {
                        continue;
                    }
                    let mut chain = Vec::with_capacity(cw.call_chain.len() + 1);
                    chain.push(fname.clone());
                    chain.extend(cw.call_chain.iter().cloned());
                    let reason = format!(
                        "transitively reaches {} via {}",
                        cw.effect,
                        chain.join(" -> ")
                    );
                    if record_effect(
                        &mut direct,
                        &mut trans,
                        &mut witnesses,
                        &fname,
                        FtlcEffectWitness {
                            effect: cw.effect,
                            callee: cw.callee.clone(),
                            call_chain: chain,
                            at: c.at.clone().or(cw.at),
                            reason,
                        },
                        false,
                    ) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut functions = BTreeMap::new();
    let mut violations = Vec::new();
    let mut digest_parts = Vec::new();

    for f in &doc.functions {
        let rt = is_runtime_helper(f);
        let d_eff = direct.remove(&f.name).unwrap_or_default();
        let t_eff = trans.remove(&f.name).unwrap_or_default();
        let w_map = witnesses.remove(&f.name).unwrap_or_default();
        let w_vec: Vec<FtlcEffectWitness> = w_map.values().cloned().collect();
        let callees: Vec<String> = f
            .calls
            .iter()
            .map(|c| c.callee.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let inlined: Vec<String> = f
            .inlined
            .iter()
            .map(|c| c.callee.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let eff_names: Vec<&str> = t_eff.iter().map(|e| e.as_str()).collect();
        let effect_digest = format!(
            "sha256:{}",
            sha256_hex(format!("{}:{}", f.name, eff_names.join(",")).as_bytes())
        );

        let audit_this = if let Some(targets) = &policy.target_functions {
            targets.contains(&f.name)
        } else {
            (policy.include_runtime || !rt) && (!policy.exclude_main || f.name != "main")
        };

        if audit_this {
            for &eff in &t_eff {
                let w = w_map.get(&eff).cloned();
                if policy.forbidden.contains(&eff) {
                    let chain = w
                        .as_ref()
                        .map(|x| format!(" ({})", x.call_chain.join(" -> ")))
                        .unwrap_or_default();
                    violations.push(FtlcEffectViolation {
                        function: f.name.clone(),
                        effect: eff,
                        rule: format!("forbid:{}", eff.as_str()),
                        witness: w,
                        message: format!(
                            "function `{}` violates policy budget (forbidden {eff}{chain})",
                            f.name
                        ),
                    });
                } else if let Some(allowed) = &policy.allowed {
                    if !allowed.contains(&eff) {
                        let chain = w
                            .as_ref()
                            .map(|x| format!(" ({})", x.call_chain.join(" -> ")))
                            .unwrap_or_default();
                        violations.push(FtlcEffectViolation {
                            function: f.name.clone(),
                            effect: eff,
                            rule: if allowed.is_empty() {
                                "budget:pure".to_string()
                            } else {
                                "policy:allow".to_string()
                            },
                            witness: w,
                            message: format!(
                                "function `{}` performs disallowed effect {eff}{chain}",
                                f.name
                            ),
                        });
                    }
                }
            }
        }

        let is_pure = t_eff.is_empty();
        let is_no_alloc = !t_eff.contains(&FtlcEffectKind::Alloc);
        let is_no_syscall = !t_eff.contains(&FtlcEffectKind::Syscall);
        let is_no_throw = !t_eff.contains(&FtlcEffectKind::MayThrow);

        digest_parts.push(format!("{}={}", f.name, effect_digest));
        functions.insert(
            f.name.clone(),
            FtlcFnEffectSummary {
                name: f.name.clone(),
                shown: f.shown.clone().unwrap_or_else(|| f.name.clone()),
                at: f.at.clone(),
                runtime: rt,
                code_bytes: f.code_bytes,
                frame_bytes: f.frame_bytes,
                direct_effects: d_eff,
                transitive_effects: t_eff,
                callees,
                inlined,
                witnesses: w_vec,
                is_pure,
                is_no_alloc,
                is_no_syscall,
                is_no_throw,
                effect_digest,
            },
        );
    }

    digest_parts.sort();
    let report_digest = format!("sha256:{}", sha256_hex(digest_parts.join("\n").as_bytes()));
    let all_clean = violations.is_empty();

    FtlcEffectReport {
        opt: doc.opt,
        functions,
        violations,
        compile_errors: Vec::new(),
        assumptions: effect_ftlc_assumptions(),
        all_clean,
        report_digest,
    }
}

/// Invoke `ftlc --facts=<file>` on C/C++ `source` and audit transitive effects against `opts.policy`.
pub fn analyze_c_effects_with_ftlc(source: &str, opts: &FtlcAnalyzeOptions) -> FtlcEffectReport {
    let dir = std::env::temp_dir().join(format!(
        "gdp_ftlc_facts_{}_{}",
        std::process::id(),
        sha256_hex(source.as_bytes()).get(..12).unwrap_or("0")
    ));
    let _ = std::fs::create_dir_all(&dir);
    let src_path = dir.join(if opts.cpp { "input.cpp" } else { "input.c" });
    let facts_path = dir.join("facts.json");
    let out_bin = dir.join("prog");

    let report = if let Err(e) = std::fs::write(&src_path, source) {
        FtlcEffectReport {
            opt: u32::from(opts.opt_level),
            functions: BTreeMap::new(),
            violations: Vec::new(),
            compile_errors: vec![format!("failed to write temp source: {e}")],
            assumptions: effect_ftlc_assumptions(),
            all_clean: false,
            report_digest: format!("sha256:{}", sha256_hex(b"io_error")),
        }
    } else {
        analyze_c_files_with_ftlc(&[src_path.as_path()], &facts_path, &out_bin, opts)
    };
    let _ = std::fs::remove_dir_all(&dir);
    report
}

fn analyze_c_files_with_ftlc(
    files: &[&Path],
    facts_path: &Path,
    out_bin: &Path,
    opts: &FtlcAnalyzeOptions,
) -> FtlcEffectReport {
    let mut cmd = Command::new(&opts.ftlc_bin);
    cmd.arg(format!("-O{}", opts.opt_level))
        .arg(format!("--facts={}", facts_path.display()));
    for f in &opts.extra_flags {
        cmd.arg(f);
    }
    for p in files {
        cmd.arg(p);
    }
    cmd.arg("-o").arg(out_bin);

    let out = match cmd.output() {
        Ok(o) => o,
        Err(e) => {
            let msg = format!("failed to invoke `{}`: {e}", opts.ftlc_bin);
            return FtlcEffectReport {
                opt: u32::from(opts.opt_level),
                functions: BTreeMap::new(),
                violations: Vec::new(),
                compile_errors: vec![msg.clone()],
                assumptions: effect_ftlc_assumptions(),
                all_clean: false,
                report_digest: format!("sha256:{}", sha256_hex(msg.as_bytes())),
            };
        }
    };
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
        let msg = if stderr.is_empty() {
            format!("ftlc exited with status {}", out.status)
        } else {
            stderr
        };
        return FtlcEffectReport {
            opt: u32::from(opts.opt_level),
            functions: BTreeMap::new(),
            violations: Vec::new(),
            compile_errors: vec![msg.clone()],
            assumptions: effect_ftlc_assumptions(),
            all_clean: false,
            report_digest: format!("sha256:{}", sha256_hex(msg.as_bytes())),
        };
    }
    match std::fs::read_to_string(facts_path) {
        Ok(json) => analyze_ftlc_facts_json_with_policy(&json, &opts.policy),
        Err(e) => {
            let msg = format!("failed to read FTLC facts JSON: {e}");
            FtlcEffectReport {
                opt: u32::from(opts.opt_level),
                functions: BTreeMap::new(),
                violations: Vec::new(),
                compile_errors: vec![msg.clone()],
                assumptions: effect_ftlc_assumptions(),
                all_clean: false,
                report_digest: format!("sha256:{}", sha256_hex(msg.as_bytes())),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_JSON: &str = r#"{
      "ftlc_facts": 1,
      "opt": 0,
      "functions": [
        {"name": "pure_fn", "at": "a.c:1", "runtime": false, "calls": [], "may_throw": null, "allocates": null, "syscall": null},
        {"name": "leaf_alloc", "at": "a.c:3", "runtime": false, "calls": [{"callee": "malloc", "at": "a.c:4"}], "may_throw": null, "allocates": {"callee": "malloc", "at": "a.c:4"}, "syscall": {"callee": "malloc", "at": "a.c:4"}},
        {"name": "top_alloc", "at": "a.c:6", "runtime": false, "calls": [{"callee": "leaf_alloc", "at": "a.c:7"}], "may_throw": null, "allocates": null, "syscall": null},
        {"name": "uncaught_throw", "at": "a.cpp:9", "runtime": false, "calls": [{"callee": "__ftl_alloc_exc"}, {"callee": "__ftl_uncaught"}], "may_throw": null, "allocates": {"callee": "__ftl_alloc_exc"}, "syscall": {"callee": "__ftl_alloc_exc"}},
        {"name": "indirect_fn", "at": "a.c:12", "runtime": false, "calls": [{"callee": "__ftl_fnptr_call<int(int)>"}], "may_throw": null, "allocates": null, "syscall": null},
        {"name": "__ftl_fnptr_call<int(int)>", "runtime": false, "calls": [{"callee": "pure_fn"}, {"callee": "leaf_alloc"}], "may_throw": null, "allocates": null, "syscall": null},
        {"name": "malloc", "runtime": true, "calls": [], "may_throw": null, "allocates": {"what": "an allocation function"}, "syscall": {"what": "syscall 9"}},
        {"name": "__ftl_alloc_exc", "runtime": true, "calls": [], "may_throw": null, "allocates": {"what": "an allocation function"}, "syscall": {"what": "syscall 1"}},
        {"name": "__ftl_uncaught", "runtime": true, "calls": [], "may_throw": null, "allocates": null, "syscall": {"what": "syscall 14"}}
      ]
    }"#;

    #[test]
    fn computes_transitive_effects_witnesses_and_policy_budgets() {
        let rep = analyze_ftlc_facts_json(SAMPLE_JSON);
        assert!(rep.compile_errors.is_empty());
        assert!(rep.functions["pure_fn"].is_pure);
        assert!(rep.functions["top_alloc"].transitive_effects.contains(&FtlcEffectKind::Alloc));
        let w = rep.functions["top_alloc"]
            .witnesses
            .iter()
            .find(|x| x.effect == FtlcEffectKind::Alloc)
            .unwrap();
        assert_eq!(w.call_chain, vec!["top_alloc", "leaf_alloc", "malloc"]);
        assert!(rep.functions["uncaught_throw"].transitive_effects.contains(&FtlcEffectKind::MayThrow));
        assert!(rep.functions["indirect_fn"].transitive_effects.contains(&FtlcEffectKind::UnknownCall));
        assert!(rep.functions["indirect_fn"].transitive_effects.contains(&FtlcEffectKind::Alloc));

        let pol = FtlcEffectPolicy::from_budgets(&["no-alloc", "no-throw"])
            .unwrap()
            .for_functions(&["pure_fn", "top_alloc", "uncaught_throw"]);
        let audited = analyze_ftlc_facts_json_with_policy(SAMPLE_JSON, &pol);
        assert!(!audited.all_clean);
        assert!(audited.violations.iter().any(|v| v.function == "top_alloc" && v.effect == FtlcEffectKind::Alloc));
        assert!(audited.violations.iter().any(|v| v.function == "uncaught_throw" && v.effect == FtlcEffectKind::MayThrow));
        assert!(!audited.violations.iter().any(|v| v.function == "pure_fn"));

        let pure_pol = FtlcEffectPolicy::strict_pure().for_functions(&["pure_fn"]);
        assert!(analyze_ftlc_facts_json_with_policy(SAMPLE_JSON, &pure_pol).all_clean);
    }

    #[test]
    fn live_ftlc_facts_audit_when_ftlc_is_installed() {
        if Command::new("ftlc").arg("--version").output().is_err() {
            return;
        }
        let src = r#"
#include <stdlib.h>
__attribute__((noinline)) int pure_add(int a, int b) { return a + b; }
__attribute__((noinline)) int alloc_step(int n) { void *p = malloc((size_t)n + 8); free(p); return pure_add(n, 1); }
int main(int argc, char **argv) { (void)argv; return pure_add(argc, 2) + alloc_step(argc); }
"#;
        let opts_ok = FtlcAnalyzeOptions {
            policy: FtlcEffectPolicy::strict_pure().for_functions(&["pure_add"]),
            ..FtlcAnalyzeOptions::default()
        };
        let rep_ok = analyze_c_effects_with_ftlc(src, &opts_ok);
        assert!(rep_ok.compile_errors.is_empty(), "{:?}", rep_ok.compile_errors);
        assert!(rep_ok.all_clean, "{:?}", rep_ok.violations);

        let opts_fail = FtlcAnalyzeOptions {
            policy: FtlcEffectPolicy::no_alloc().for_functions(&["pure_add", "alloc_step"]),
            ..FtlcAnalyzeOptions::default()
        };
        let rep_fail = analyze_c_effects_with_ftlc(src, &opts_fail);
        assert!(!rep_fail.all_clean);
        assert!(rep_fail.violations.iter().any(|v| v.function == "alloc_step" && v.effect == FtlcEffectKind::Alloc));
    }
}
