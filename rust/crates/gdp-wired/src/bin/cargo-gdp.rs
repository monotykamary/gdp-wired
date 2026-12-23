//! Native `cargo gdp` CLI binary for zero-solver-trust verification of ordinary Rust functions.
//!
//! Supports both direct invocation (`cargo-gdp check <path>`) and Cargo subcommand invocation
//! (`cargo gdp check <path>`).

use gdp_wired::{
    CacheMode, EffectPolicy, MirEffectReport, ObligationStatus, ObligationTier, ProofCache,
    RustFnVerifyOptions, TrustReport, UnifiedRustReport, verify_rust_functions_incremental,
};
use serde::Serialize;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const VERSION: &str = env!("CARGO_PKG_VERSION");

const HELP_TEXT: &str = "\
cargo-gdp — Proof-Aware Ordinary Rust Functions Verifier (zero-solver-trust via gdp-wired-kernel)

USAGE:
    cargo gdp check [OPTIONS] <PATH>...
    cargo-gdp check [OPTIONS] <PATH>...

ARGS:
    <PATH>...    One or more `.rs` files or directories (recursively discovers `*.rs`,
                 skipping `target/`, `.git/`, and `node_modules/`).

OPTIONS:
    --json              Emit machine-readable JSON verification report to stdout
    --mir               Force Stage-2 `rustc --emit=mir` verification on all eligible functions
    --effects           Run transitive MIR effect inference (`Fs`, `Net`, `Alloc`, `Nondet`, `Ffi`, ...)
    --no-alloc          Enforce zero-allocation budget (implies `--effects`)
    --deterministic     Enforce determinism policy (forbids `Nondet`, `Fs`, `Net`, `Ffi`, `GlobalState`, `UnknownCall`; implies `--effects`)
    --no-ffi            Forbid `extern`/FFI calls (implies `--effects`)
    --cache <FILE>      Load/save incremental proof & early-cutoff dependency cache at `<FILE>`
    --zero-trust-cache  Replay cached certificates through `gdp-wired-kernel` (default when `--cache` is used)
    --fast-skip-cache   Skip kernel replay on cache hits (faster local loop, marked non-replayed in TrustReport)
    --trust-report      Append unified `TrustReport` summary (or include `trust_report` in `--json`)
    --no-bv             Disable exact 64-bit bit-vector SAT+RUP verification
    --no-prophecy       Disable RustHornBelt (now, fin) `&mut` borrow prophecy verification
    --no-loops          Disable inductive `while`/`loop` verification
    --no-structs        Disable `struct` invariant / `MaybeUninit` verification
    --no-mir            Disable automatic Stage-2 MIR verification on `unsafe` code
    --help, -h          Show this help message
    --version, -V       Show version information

EXIT CODES:
    0    All discovered files verified cleanly (every obligation kernel-checked, zero refusals)
    1    One or more broken/unproven/refused obligations, refusals, or CLI errors
";

#[derive(Serialize)]
struct FileReportEntry {
    path: String,
    report: UnifiedRustReport,
    #[serde(skip_serializing_if = "Option::is_none")]
    effects: Option<MirEffectReport>,
    cutoff_defs: usize,
    dirty_defs: usize,
    clean_defs: usize,
}

#[derive(Serialize)]
struct CliJsonOutput {
    version: &'static str,
    files: Vec<FileReportEntry>,
    total_files: usize,
    total_functions: usize,
    total_proven: usize,
    total_broken: usize,
    total_unproven: usize,
    total_refused: usize,
    total_refusal_messages: usize,
    total_effect_violations: usize,
    all_clean: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    trust_report: Option<serde_json::Value>,
}

fn tier_label(tier: ObligationTier) -> &'static str {
    match tier {
        ObligationTier::PureContract => "pure",
        ObligationTier::ImplicitAssert => "assert",
        ObligationTier::Stage1Safety => "stage1",
        ObligationTier::BvSafety => "bv+rup",
        ObligationTier::LoopInduction => "loop",
        ObligationTier::UnsafeStruct => "struct",
        ObligationTier::ProphecyMut => "prophecy",
        ObligationTier::Stage2Mir => "mir",
    }
}

fn status_label(status: ObligationStatus) -> &'static str {
    match status {
        ObligationStatus::Proven => "PROVEN",
        ObligationStatus::Broken => "BROKEN",
        ObligationStatus::Unproven => "UNPROVEN",
        ObligationStatus::Refused => "REFUSED",
    }
}

fn format_witness(w: &BTreeMap<String, i64>) -> String {
    let parts: Vec<String> = w.iter().map(|(k, v)| format!("{k} = {v}")).collect();
    format!("{{ {} }}", parts.join(", "))
}

fn collect_rs_files(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !path.exists() {
        return Err(format!("path does not exist: `{}`", path.display()));
    }
    if path.is_file() {
        if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path.to_path_buf());
        } else {
            return Err(format!("not a `.rs` file: `{}`", path.display()));
        }
        return Ok(());
    }
    if path.is_dir() {
        let mut entries: Vec<PathBuf> = fs::read_dir(path)
            .map_err(|e| format!("failed to read directory `{}`: {e}", path.display()))?
            .filter_map(|e| e.ok().map(|de| de.path()))
            .collect();
        entries.sort();
        for entry in entries {
            let Some(name) = entry.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if entry.is_dir() {
                if matches!(name, "target" | ".git" | "node_modules") {
                    continue;
                }
                collect_rs_files(&entry, out)?;
            } else if entry.is_file()
                && entry.extension().and_then(|e| e.to_str()) == Some("rs")
            {
                out.push(entry);
            }
        }
        return Ok(());
    }
    Err(format!("unsupported path kind: `{}`", path.display()))
}

fn print_human_report(entries: &[FileReportEntry], all_clean: bool) {
    let mut total_fns = 0usize;
    let mut total_proven = 0usize;
    let mut total_broken = 0usize;
    let mut total_unproven = 0usize;
    let mut total_refused = 0usize;
    let mut total_refusals = 0usize;

    for entry in entries {
        let r = &entry.report;
        let file_clean = r.all_proven && r.refusals.is_empty();
        total_fns += r.functions.len();
        total_proven += r.total_proven;
        total_broken += r.total_broken;
        total_unproven += r.total_unproven;
        total_refused += r.total_refused;
        total_refusals += r.refusals.len();

        println!(
            "{}  [{}]",
            entry.path,
            if file_clean { "CLEAN" } else { "FAILED" }
        );
        for (fname, summary) in &r.functions {
            let ob_count = summary.obligations.len();
            if ob_count == 0 {
                println!("  OK    {fname} (0 obligations)");
                continue;
            }
            let badge = if summary.all_proven { "PASS" } else { "FAIL" };
            let mut tiers: Vec<&'static str> = summary
                .obligations
                .iter()
                .map(|o| tier_label(o.tier))
                .collect();
            tiers.sort_unstable();
            tiers.dedup();
            println!(
                "  {badge}  {fname} ({ob_count} obligation(s), tiers: {})",
                tiers.join(", ")
            );
            for ob in &summary.obligations {
                if ob.status != ObligationStatus::Proven || !ob.checked {
                    println!(
                        "        [{} / {}] {}",
                        tier_label(ob.tier),
                        status_label(ob.status),
                        ob.description
                    );
                    if let Some(w) = &ob.witness {
                        println!("          counterexample: {}", format_witness(w));
                    }
                }
            }
        }
        for refusal in &r.refusals {
            println!("  REFUSAL: {refusal}");
        }
        if let Some(eff) = &entry.effects {
            for v in &eff.violations {
                println!("  EFFECT VIOLATION [{}]: {}", v.function, v.message);
            }
            for ce in &eff.compile_errors {
                println!("  EFFECT COMPILE ERROR: {ce}");
            }
        }
    }

    println!(
        "\ngdp-wired: {} file(s), {} function(s) — {} proven (kernel-checked), {} broken, {} unproven, {} refused, {} refusal(s) [{}]",
        entries.len(),
        total_fns,
        total_proven,
        total_broken,
        total_unproven,
        total_refused,
        total_refusals,
        if all_clean { "CLEAN" } else { "FAILED" }
    );
}

fn main() -> ExitCode {
    let mut args: Vec<String> = env::args().skip(1).collect();

    // Strip leading `"gdp"` when invoked by Cargo as `cargo gdp ...`.
    if args.first().map(String::as_str) == Some("gdp") {
        args.remove(0);
    }

    if args.is_empty() {
        print!("{HELP_TEXT}");
        return ExitCode::SUCCESS;
    }

    // Handle top-level --help / --version before subcommand dispatch.
    match args[0].as_str() {
        "--help" | "-h" | "help" => {
            print!("{HELP_TEXT}");
            return ExitCode::SUCCESS;
        }
        "--version" | "-V" | "version" => {
            println!("cargo-gdp {VERSION}");
            return ExitCode::SUCCESS;
        }
        "check" => {
            args.remove(0);
        }
        other if other.starts_with('-') => {
            eprintln!("error: unknown option `{other}`\n\n{HELP_TEXT}");
            return ExitCode::FAILURE;
        }
        other => {
            eprintln!("error: unknown subcommand `{other}` (expected `check`)\n\n{HELP_TEXT}");
            return ExitCode::FAILURE;
        }
    }

    let mut opts = RustFnVerifyOptions::default();
    let mut json_mode = false;
    let mut enable_effects = false;
    let mut effect_policy = EffectPolicy::default();
    let mut cache_path: Option<PathBuf> = None;
    let mut cache_mode = CacheMode::ZeroTrustReplay;
    let mut show_trust_report = false;
    let mut raw_paths: Vec<PathBuf> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => {
                print!("{HELP_TEXT}");
                return ExitCode::SUCCESS;
            }
            "--version" | "-V" => {
                println!("cargo-gdp {VERSION}");
                return ExitCode::SUCCESS;
            }
            "--json" => json_mode = true,
            "--mir" => opts.enable_mir = true,
            "--no-mir" => {
                opts.enable_mir = false;
                opts.auto_mir_on_unsafe = false;
            }
            "--effects" => enable_effects = true,
            "--no-alloc" => {
                enable_effects = true;
                effect_policy.require_no_alloc = true;
            }
            "--deterministic" => {
                enable_effects = true;
                effect_policy.require_deterministic = true;
            }
            "--no-ffi" => {
                enable_effects = true;
                effect_policy.require_no_ffi = true;
            }
            "--cache" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("error: `--cache` requires a file path argument");
                    return ExitCode::FAILURE;
                }
                cache_path = Some(PathBuf::from(&args[i]));
            }
            "--zero-trust-cache" => cache_mode = CacheMode::ZeroTrustReplay,
            "--fast-skip-cache" => cache_mode = CacheMode::FastSkip,
            "--trust-report" => show_trust_report = true,
            "--no-bv" => opts.enable_bv_safety = false,
            "--no-prophecy" => opts.enable_prophecy = false,
            "--no-loops" => opts.enable_loops = false,
            "--no-structs" => opts.enable_structs = false,
            other if other.starts_with('-') => {
                eprintln!("error: unknown option `{other}`\n\n{HELP_TEXT}");
                return ExitCode::FAILURE;
            }
            p => raw_paths.push(PathBuf::from(p)),
        }
        i += 1;
    }

    if raw_paths.is_empty() {
        eprintln!("error: `cargo gdp check` requires at least one `<PATH>`\n\n{HELP_TEXT}");
        return ExitCode::FAILURE;
    }

    let mut rs_files: Vec<PathBuf> = Vec::new();
    for p in &raw_paths {
        if let Err(err) = collect_rs_files(p, &mut rs_files) {
            eprintln!("error: {err}");
            return ExitCode::FAILURE;
        }
    }
    rs_files.sort();
    rs_files.dedup();

    if rs_files.is_empty() {
        eprintln!("error: no `.rs` files found under the specified path(s)");
        return ExitCode::FAILURE;
    }

    let mut cache = match &cache_path {
        Some(p) => ProofCache::load_or_new(p),
        None => ProofCache::new(),
    };

    let mut trust = TrustReport::new();
    let mut entries: Vec<FileReportEntry> = Vec::with_capacity(rs_files.len());
    for file_path in &rs_files {
        let source = match fs::read_to_string(file_path) {
            Ok(s) => s,
            Err(err) => {
                eprintln!("error: failed to read `{}`: {err}", file_path.display());
                return ExitCode::FAILURE;
            }
        };
        let eff_pol = if enable_effects {
            Some(&effect_policy)
        } else {
            None
        };
        let inc = verify_rust_functions_incremental(&mut cache, &source, &opts, eff_pol);
        trust.record_rust_fn_verify(&inc.report);
        if let Some(eff) = &inc.effects {
            trust.record_mir_effects(eff);
        }
        entries.push(FileReportEntry {
            path: file_path.display().to_string(),
            report: inc.report,
            effects: inc.effects,
            cutoff_defs: inc.invalidation.cutoff_defs.len(),
            dirty_defs: inc.invalidation.dirty_defs.len(),
            clean_defs: inc.invalidation.clean_defs.len(),
        });
    }

    if let Some(p) = &cache_path {
        trust.record_proof_cache(&cache.stats, cache_mode);
        if let Err(err) = cache.save_to_file(p) {
            eprintln!("warning: failed to save cache `{}`: {err}", p.display());
        }
    }

    let total_effect_violations: usize = entries
        .iter()
        .filter_map(|e| e.effects.as_ref())
        .map(|eff| eff.violations.len() + eff.compile_errors.len())
        .sum();

    let all_clean = entries.iter().all(|e| {
        e.report.all_proven
            && e.report.refusals.is_empty()
            && e.effects.as_ref().map(|eff| eff.all_clean).unwrap_or(true)
    });

    if json_mode {
        let total_functions = entries.iter().map(|e| e.report.functions.len()).sum();
        let total_proven = entries.iter().map(|e| e.report.total_proven).sum();
        let total_broken = entries.iter().map(|e| e.report.total_broken).sum();
        let total_unproven = entries.iter().map(|e| e.report.total_unproven).sum();
        let total_refused = entries.iter().map(|e| e.report.total_refused).sum();
        let total_refusal_messages = entries.iter().map(|e| e.report.refusals.len()).sum();
        let payload = CliJsonOutput {
            version: VERSION,
            total_files: entries.len(),
            files: entries,
            total_functions,
            total_proven,
            total_broken,
            total_unproven,
            total_refused,
            total_refusal_messages,
            total_effect_violations,
            all_clean,
            trust_report: if show_trust_report {
                Some(trust.to_json())
            } else {
                None
            },
        };
        match serde_json::to_string_pretty(&payload) {
            Ok(s) => println!("{s}"),
            Err(err) => {
                eprintln!("error: failed to serialize JSON output: {err}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        print_human_report(&entries, all_clean);
        if show_trust_report {
            println!("\n{}", trust.render_text());
        }
    }

    if all_clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
