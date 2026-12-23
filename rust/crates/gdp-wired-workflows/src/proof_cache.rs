//! Shared Incremental Proof Invalidation & Zero-Trust Certificate Cache (`proof_cache`).
//!
//! Two-level incremental verification architecture inspired by Blood/Salsa early cutoff and
//! zero-solver-trust proof certificates:
//!
//! ## Level A — Definition Dependency Graph & Contract/Effect Early Cutoff
//! - Tracks per-definition [`DefRecord`]s (`body_hash`, `contract_hash`, `effect_hash`, `callees`)
//!   inside a [`DepGraph`].
//! - [`compute_invalidation`] classifies every definition in `next` into `dirty_defs`,
//!   `cutoff_defs`, `clean_defs`, and `removed_defs`:
//!   - New definitions or changed `body_hash` -> `dirty_defs`.
//!   - If a definition's `body_hash` changed while BOTH `contract_hash` AND `effect_hash` stayed
//!     unchanged -> **early cutoff** (recorded in `cutoff_defs`; callers are NOT dirtied).
//!   - If `contract_hash` or `effect_hash` changed, or a callee was added/removed -> callers are
//!     transitively dirtied across arbitrary dependency cycles/SCCs without infinite loops.
//!
//! ## Level B — Content-Addressed Canonical Obligation Proof Cache with Zero-Trust Replay
//! - Content-addresses QF goals, machine invariant laws, machine step laws, and fixed-width BV
//!   claims by canonical SHA-256 digests (`hash_goal`, `hash_machine_laws`,
//!   `hash_machine_step_laws`, `hash_bv_claim`).
//! - Persists certificates atomically via temp-file + rename (`save_to_file`) and validates
//!   `schema_version` + `engine_version` fail-closed on load (`load_from_file`).
//! - Supports two lookup modes:
//!   - [`CacheMode::FastSkip`]: fast cache hit without re-running the kernel (`checked == false`,
//!     `replay_verified == false`).
//!   - [`CacheMode::ZeroTrustReplay`]: deserializes the cached proof certificate and independently
//!     re-verifies it inside the trusted kernel (`gdp_wired_kernel::check`, `check_laws`,
//!     `check_step_laws`, or `rup::check_rup`). Any tampered, corrupted, mismatched, or invalid
//!     certificate increments `stats.replay_rejected_tampered`, evicts the poisoned entry, and
//!     re-proves from scratch — never accepting an unverified proof!

use crate::emit_rs::{GDP_WIRED_VERSION, sha256_hex};
use crate::fast_domain::{FastDischargeKind, prove_qf_goal_fast_detailed};
use gdp_wired_ir::{
    Goal, Law, LawsProof, Machine, StepLaw, StepProof, Tree, Verdict, WorkBudget,
};
use gdp_wired_kernel::{check, check_laws, check_step_laws, rup::{RupProof, check_rup}};
use gdp_wired_solver::{
    BvCond, BvVerdict, ProveOptions, blast_bv_claim, prove_bv_law, prove_laws, prove_step_laws,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

/// Current on-disk serialization schema version for [`ProofCache`].
pub const PROOF_CACHE_SCHEMA_VERSION: u32 = 1;

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

// =================================================================================================
// Level A — Definition Dependency Graph & Contract/Effect Early Cutoff
// =================================================================================================

/// Fingerprint and call edges of a single verifiable definition (function, rule, or module item).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DefRecord {
    pub def_id: String,
    pub body_hash: String,
    pub contract_hash: String,
    pub effect_hash: String,
    pub callees: Vec<String>,
}

/// Directed definition dependency graph mapping `def_id -> DefRecord`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DepGraph {
    pub defs: BTreeMap<String, DefRecord>,
}

impl DepGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, record: DefRecord) {
        self.defs.insert(record.def_id.clone(), record);
    }

    pub fn get(&self, def_id: &str) -> Option<&DefRecord> {
        self.defs.get(def_id)
    }

    pub fn from_records(records: impl IntoIterator<Item = DefRecord>) -> Self {
        let mut graph = Self::new();
        for rec in records {
            graph.insert(rec);
        }
        graph
    }

    pub fn len(&self) -> usize {
        self.defs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }
}

/// Deterministic incremental invalidation plan computed from `(prev, next)` [`DepGraph`]s.
///
/// Invariants:
/// - `dirty_defs` and `clean_defs` partition `next.defs.keys()` in sorted order.
/// - `cutoff_defs` is a sorted subset of `dirty_defs` whose body changed with unchanged
///   `contract_hash` and `effect_hash` (stopping propagation to callers).
/// - `removed_defs` contains sorted keys present in `prev` and absent in `next`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InvalidationPlan {
    pub dirty_defs: Vec<String>,
    pub cutoff_defs: Vec<String>,
    pub clean_defs: Vec<String>,
    pub removed_defs: Vec<String>,
    pub reasons: BTreeMap<String, String>,
}

/// Compute a Blood/Salsa-style incremental invalidation plan between `prev` and `next`.
///
/// Rules:
/// 1. Any def absent in `prev` (new) or with a changed `body_hash` / `contract_hash` /
///    `effect_hash` / `callees` is placed in `dirty_defs`.
/// 2. If an existing def's `body_hash` (or internal `callees`) changed while BOTH `contract_hash`
///    AND `effect_hash` stayed unchanged, propagation stops at that def (**early cutoff**): it is
///    recorded in `cutoff_defs` and its callers are NOT dirtied on its account.
/// 3. If a def's `contract_hash` or `effect_hash` changed, or a def was added or removed, all
///    transitive callers are dirtied via cycle-safe BFS (handling SCCs / recursion cleanly).
/// 4. Every remaining def in `next` is placed in `clean_defs`.
pub fn compute_invalidation(prev: &DepGraph, next: &DepGraph) -> InvalidationPlan {
    let mut dirty_set: BTreeSet<String> = BTreeSet::new();
    let mut cutoff_candidates: BTreeSet<String> = BTreeSet::new();
    let mut removed_set: BTreeSet<String> = BTreeSet::new();
    let mut reasons: BTreeMap<String, String> = BTreeMap::new();

    // Seeds that propagate invalidation transitively to their callers:
    // (seed_def_id, short_cause_label)
    let mut interface_changed: Vec<(String, String)> = Vec::new();

    // 1. Detect removed definitions.
    for id in prev.defs.keys() {
        if !next.defs.contains_key(id) {
            removed_set.insert(id.clone());
            reasons.insert(id.clone(), "definition removed".to_string());
            interface_changed.push((id.clone(), format!("callee `{id}` removed")));
        }
    }

    // 2. Inspect definitions present in `next`.
    for (id, next_rec) in &next.defs {
        match prev.defs.get(id) {
            None => {
                dirty_set.insert(id.clone());
                reasons.insert(id.clone(), "new definition".to_string());
                interface_changed.push((id.clone(), format!("callee `{id}` added")));
            }
            Some(prev_rec) => {
                let body_changed = prev_rec.body_hash != next_rec.body_hash;
                let contract_changed = prev_rec.contract_hash != next_rec.contract_hash;
                let effect_changed = prev_rec.effect_hash != next_rec.effect_hash;
                let prev_callees: BTreeSet<&str> =
                    prev_rec.callees.iter().map(|s| s.as_str()).collect();
                let next_callees: BTreeSet<&str> =
                    next_rec.callees.iter().map(|s| s.as_str()).collect();
                let callees_changed = prev_callees != next_callees;

                if contract_changed || effect_changed {
                    dirty_set.insert(id.clone());
                    let mut parts = Vec::new();
                    if body_changed {
                        parts.push("body_hash");
                    }
                    if contract_changed {
                        parts.push("contract_hash");
                    }
                    if effect_changed {
                        parts.push("effect_hash");
                    }
                    if callees_changed {
                        parts.push("callees");
                    }
                    let summary = format!("{} changed", parts.join(", "));
                    let prop_cause = match (contract_changed, effect_changed) {
                        (true, true) => {
                            format!("callee `{id}` contract_hash and effect_hash changed")
                        }
                        (true, false) => format!("callee `{id}` contract_hash changed"),
                        (false, true) => format!("callee `{id}` effect_hash changed"),
                        (false, false) => unreachable!(),
                    };
                    reasons.insert(id.clone(), summary);
                    interface_changed.push((id.clone(), prop_cause));
                } else if body_changed || callees_changed {
                    // Early cutoff: implementation changed, contract & effect unchanged.
                    dirty_set.insert(id.clone());
                    cutoff_candidates.insert(id.clone());
                    let what = if body_changed && callees_changed {
                        "body_hash and callees changed"
                    } else if body_changed {
                        "body_hash changed"
                    } else {
                        "callees changed"
                    };
                    reasons.insert(
                        id.clone(),
                        format!("{what} (early cutoff: contract_hash and effect_hash unchanged)"),
                    );
                }
            }
        }
    }

    // 3. Build reverse-call adjacency (`callee -> callers` for callers present in `next`).
    // Also link removed callees to their previous callers that still exist in `next` so that
    // removing a callee dirties callers even if the caller's `callees` list was already pruned.
    let mut callers_of: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (caller_id, rec) in &next.defs {
        for callee_id in &rec.callees {
            callers_of
                .entry(callee_id.clone())
                .or_default()
                .insert(caller_id.clone());
        }
    }
    for (caller_id, rec) in &prev.defs {
        if !next.defs.contains_key(caller_id) {
            continue;
        }
        for callee_id in &rec.callees {
            if removed_set.contains(callee_id) {
                callers_of
                    .entry(callee_id.clone())
                    .or_default()
                    .insert(caller_id.clone());
            }
        }
    }

    // 4. Transitive cycle-safe BFS from all interface-changed seeds along reverse call edges.
    let mut visited_prop: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<(String, String)> = VecDeque::new();
    for (seed_id, cause) in interface_changed {
        if let Some(direct_callers) = callers_of.get(&seed_id) {
            for caller in direct_callers {
                if caller != &seed_id && visited_prop.insert(caller.clone()) {
                    queue.push_back((caller.clone(), cause.clone()));
                }
            }
        }
    }

    while let Some((cur, cause)) = queue.pop_front() {
        dirty_set.insert(cur.clone());
        // If a node is transitively invalidated by an upstream contract/effect/add/remove change,
        // propagation continues through it to its callers, so it did not act as an early cutoff.
        cutoff_candidates.remove(&cur);
        reasons
            .entry(cur.clone())
            .and_modify(|existing| {
                if !existing.contains(&cause) {
                    existing.push_str("; transitive: ");
                    existing.push_str(&cause);
                }
            })
            .or_insert_with(|| format!("transitive invalidation: {cause}"));

        if let Some(next_callers) = callers_of.get(&cur) {
            for caller in next_callers {
                if visited_prop.insert(caller.clone()) {
                    queue.push_back((caller.clone(), cause.clone()));
                }
            }
        }
    }

    let mut clean_defs = Vec::new();
    for id in next.defs.keys() {
        if !dirty_set.contains(id) {
            clean_defs.push(id.clone());
        }
    }

    InvalidationPlan {
        dirty_defs: dirty_set.into_iter().collect(),
        cutoff_defs: cutoff_candidates.into_iter().collect(),
        clean_defs,
        removed_defs: removed_set.into_iter().collect(),
        reasons,
    }
}

// =================================================================================================
// Level B — Content-Addressed Canonical Obligation Proof Cache with Zero-Trust Replay
// =================================================================================================

/// Cache verification discipline on a content-addressed hit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CacheMode {
    /// Trust cached entry without re-running the kernel checker (`verdict.checked == false`).
    FastSkip,
    /// Deserialize cached proof certificate and independently replay it in `gdp-wired-kernel`
    /// (`verdict.checked == true`). Tampered/invalid certificates are rejected and re-proved.
    ZeroTrustReplay,
}

/// Kind of verification obligation stored in [`CachedObligation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CachedKind {
    QfGoal,
    MachineLaws,
    StepLaws,
    BvClaim,
}

/// Single content-addressed cached obligation and its serialized kernel-checkable certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedObligation {
    pub goal_hash: String,
    pub kind: CachedKind,
    pub proven: bool,
    pub tree_json: Option<String>,
    pub laws_proof_json: Option<String>,
    pub step_proof_json: Option<String>,
    pub rup_proof_json: Option<String>,
    pub created_seq: u64,
}

/// Cumulative operational and zero-trust replay telemetry for [`ProofCache`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CacheStats {
    pub hits: usize,
    pub misses: usize,
    pub replay_verified: usize,
    pub replay_rejected_tampered: usize,
    pub cutoffs: usize,
    pub fast_domain_discharges: usize,
}

/// Outcome returned by [`ProofCache::get_or_prove_goal`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedGoalOutcome {
    pub goal_hash: String,
    pub verdict: Verdict,
    pub tree: Option<Tree>,
    pub cache_hit: bool,
    pub replay_verified: bool,
    pub fast_domain_kind: Option<FastDischargeKind>,
}

/// Outcome returned by [`ProofCache::get_or_prove_laws`] and [`ProofCache::get_or_prove_step_laws`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedVerdictOutcome {
    pub goal_hash: String,
    pub verdict: Verdict,
    pub cache_hit: bool,
    pub replay_verified: bool,
}

/// Outcome returned by [`ProofCache::get_or_prove_bv`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedBvOutcome {
    pub goal_hash: String,
    pub verdict: BvVerdict,
    pub cache_hit: bool,
    pub replay_verified: bool,
}

// --- Canonical SHA-256 hashers -------------------------------------------------------------------

/// Compute lowercase hex SHA-256 digest of a UTF-8 string.
pub fn hash_str(s: &str) -> String {
    sha256_hex(s.as_bytes())
}

fn hash_canonical_tagged<T: Serialize>(domain_tag: &str, value: &T) -> String {
    // Note: all `gdp-wired-ir` and `gdp-wired-solver::bv` AST types use deterministic containers
    // (`Vec`, `IndexMap`, `BTreeMap`) and zero `HashMap`/`HashSet`. Using `serde_json::to_string`
    // preserves exact `IndexMap` order (critical because leaf row indices depend on hypothesis /
    // field order in `gdp_wired_kernel::try_leaf_constraints`).
    let payload = serde_json::to_string(value).unwrap_or_default();
    let mut tagged = String::with_capacity(domain_tag.len() + 1 + payload.len());
    tagged.push_str(domain_tag);
    tagged.push(':');
    tagged.push_str(&payload);
    sha256_hex(tagged.as_bytes())
}

/// Canonical SHA-256 digest of a quantifier-free [`Goal`] (content-addressed by its logical
/// hypotheses and `word_division` flag, independent of `goal.name`).
pub fn hash_goal(goal: &Goal) -> String {
    let wd = goal.word_division.unwrap_or(false);
    hash_canonical_tagged("gdp-wired:v1:qf_goal", &(&goal.hyps, wd))
}

/// Canonical SHA-256 digest of a `(Machine, &[Law])` verification obligation.
pub fn hash_machine_laws(machine: &Machine, laws: &[Law]) -> String {
    hash_canonical_tagged("gdp-wired:v1:machine_laws", &(machine, laws))
}

/// Canonical SHA-256 digest of a `(Machine, &[Law], &[StepLaw])` verification obligation.
pub fn hash_machine_step_laws(machine: &Machine, laws: &[Law], step_laws: &[StepLaw]) -> String {
    hash_canonical_tagged("gdp-wired:v1:step_laws", &(machine, laws, step_laws))
}

/// Canonical SHA-256 digest of a fixed-width bit-vector claim `(BvCond, check_traps)`.
pub fn hash_bv_claim(claim: &BvCond, check_traps: bool) -> String {
    hash_canonical_tagged("gdp-wired:v1:bv_claim", &(claim, check_traps))
}

// --- Persistent Zero-Trust ProofCache ------------------------------------------------------------

/// Shared incremental proof invalidation state and content-addressed certificate cache.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofCache {
    pub schema_version: u32,
    pub engine_version: String,
    pub dep_graph: DepGraph,
    pub entries: BTreeMap<String, CachedObligation>,
    pub next_seq: u64,
    pub stats: CacheStats,
}

impl Default for ProofCache {
    fn default() -> Self {
        Self::new()
    }
}

impl ProofCache {
    /// Create a fresh empty [`ProofCache`] stamped with [`PROOF_CACHE_SCHEMA_VERSION`] and
    /// [`GDP_WIRED_VERSION`].
    pub fn new() -> Self {
        Self {
            schema_version: PROOF_CACHE_SCHEMA_VERSION,
            engine_version: GDP_WIRED_VERSION.to_string(),
            dep_graph: DepGraph::default(),
            entries: BTreeMap::new(),
            next_seq: 0,
            stats: CacheStats::default(),
        }
    }

    /// Load a [`ProofCache`] from disk, failing closed on I/O errors, malformed JSON,
    /// `schema_version` mismatch, or `engine_version` mismatch.
    pub fn load_from_file(path: &Path) -> Result<Self, String> {
        let raw = std::fs::read_to_string(path)
            .map_err(|e| format!("failed to read proof cache {}: {e}", path.display()))?;
        let cache: Self = serde_json::from_str(&raw)
            .map_err(|e| format!("failed to parse proof cache {}: {e}", path.display()))?;
        if cache.schema_version != PROOF_CACHE_SCHEMA_VERSION {
            return Err(format!(
                "proof cache schema_version mismatch: found {}, expected {}",
                cache.schema_version, PROOF_CACHE_SCHEMA_VERSION
            ));
        }
        if cache.engine_version != GDP_WIRED_VERSION {
            return Err(format!(
                "proof cache engine_version mismatch: found `{}`, expected `{}`",
                cache.engine_version, GDP_WIRED_VERSION
            ));
        }
        Ok(cache)
    }

    /// Load a [`ProofCache`] from `path`, or return a fresh empty cache on any error/mismatch.
    pub fn load_or_new(path: &Path) -> Self {
        Self::load_from_file(path).unwrap_or_else(|_| Self::new())
    }

    /// Atomically persist this [`ProofCache`] to `path` via sibling temp file + `rename`.
    pub fn save_to_file(&self, path: &Path) -> Result<(), String> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent).map_err(|e| {
                    format!(
                        "failed to create parent directory {}: {e}",
                        parent.display()
                    )
                })?;
            }
        }
        let bytes = serde_json::to_vec_pretty(self)
            .map_err(|e| format!("failed to serialize proof cache: {e}"))?;
        let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let base_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("proof_cache.json");
        let tmp_name = format!(".{base_name}.tmp.{}.{seq}", std::process::id());
        let tmp_path = path.with_file_name(tmp_name);

        let write_res = (|| -> std::io::Result<()> {
            use std::io::Write;
            let mut f = std::fs::File::create(&tmp_path)?;
            f.write_all(&bytes)?;
            f.sync_all()?;
            Ok(())
        })();

        if let Err(e) = write_res {
            let _ = std::fs::remove_file(&tmp_path);
            return Err(format!(
                "failed to write temp proof cache {}: {e}",
                tmp_path.display()
            ));
        }

        if let Err(e) = std::fs::rename(&tmp_path, path) {
            let _ = std::fs::remove_file(&tmp_path);
            return Err(format!(
                "failed to atomically rename {} -> {}: {e}",
                tmp_path.display(),
                path.display()
            ));
        }
        Ok(())
    }

    /// Compute an [`InvalidationPlan`] from `self.dep_graph` to `next`, update `self.dep_graph`
    /// and `self.stats.cutoffs`, and preserve content-addressed goal entries in `self.entries`.
    pub fn plan_and_update_graph(&mut self, next: DepGraph) -> InvalidationPlan {
        let plan = compute_invalidation(&self.dep_graph, &next);
        self.stats.cutoffs += plan.cutoff_defs.len();
        self.dep_graph = next;
        plan
    }

    /// Lookup or prove a quantifier-free [`Goal`].
    ///
    /// - On hit in [`CacheMode::ZeroTrustReplay`]: deserializes `tree_json` and verifies
    ///   `gdp_wired_kernel::check(goal, &tree)`. Any tampered/invalid certificate increments
    ///   `stats.replay_rejected_tampered`, evicts the bad entry, re-proves, and replaces it.
    /// - On hit in [`CacheMode::FastSkip`]: returns cached proven verdict without re-running the
    ///   kernel (`verdict.checked == false`, `replay_verified == false`).
    /// - On miss: invokes the fast-domain pre-pass (`fast_domain`) with full-prover fallback and
    ///   caches the verified [`Tree`] certificate when proven.
    pub fn get_or_prove_goal(&mut self, goal: &Goal, mode: CacheMode) -> CachedGoalOutcome {
        let goal_hash = hash_goal(goal);

        if let Some(entry) = self.entries.get(&goal_hash).cloned() {
            let metadata_ok =
                entry.kind == CachedKind::QfGoal && entry.goal_hash == goal_hash && entry.proven;
            let parsed_tree = if metadata_ok {
                entry
                    .tree_json
                    .as_deref()
                    .and_then(|j| serde_json::from_str::<Tree>(j).ok())
            } else {
                None
            };

            match mode {
                CacheMode::FastSkip => {
                    if let Some(tree) = parsed_tree {
                        self.stats.hits += 1;
                        let mut trees = IndexMap::new();
                        trees.insert(goal.name.clone(), tree.clone());
                        let mut verdict = Verdict::proven_checked(Some(LawsProof {
                            instances: IndexMap::new(),
                            trees,
                        }));
                        verdict.checked = false;
                        return CachedGoalOutcome {
                            goal_hash,
                            verdict,
                            tree: Some(tree),
                            cache_hit: true,
                            replay_verified: false,
                            fast_domain_kind: None,
                        };
                    }
                    // Corrupted or mismatched entry: fail closed, evict, and re-prove.
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
                CacheMode::ZeroTrustReplay => {
                    if let Some(tree) = parsed_tree {
                        if check(goal, &tree) {
                            self.stats.hits += 1;
                            self.stats.replay_verified += 1;
                            let mut trees = IndexMap::new();
                            trees.insert(goal.name.clone(), tree.clone());
                            let verdict = Verdict::proven_checked(Some(LawsProof {
                                instances: IndexMap::new(),
                                trees,
                            }));
                            return CachedGoalOutcome {
                                goal_hash,
                                verdict,
                                tree: Some(tree),
                                cache_hit: true,
                                replay_verified: true,
                                fast_domain_kind: None,
                            };
                        }
                    }
                    // Tampered, missing, or kernel-rejected certificate!
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
            }
        }

        // Cache miss (or re-prove after rejecting a tampered entry).
        self.stats.misses += 1;
        let (verdict, tree, fast_kind) = prove_qf_goal_fast_detailed(goal);
        if fast_kind != FastDischargeKind::NotDischarged {
            self.stats.fast_domain_discharges += 1;
        }

        if verdict.proven && verdict.checked {
            if let Some(ref t) = tree {
                if let Ok(tree_json) = serde_json::to_string(t) {
                    self.next_seq += 1;
                    self.entries.insert(
                        goal_hash.clone(),
                        CachedObligation {
                            goal_hash: goal_hash.clone(),
                            kind: CachedKind::QfGoal,
                            proven: true,
                            tree_json: Some(tree_json),
                            laws_proof_json: None,
                            step_proof_json: None,
                            rup_proof_json: None,
                            created_seq: self.next_seq,
                        },
                    );
                }
            }
        }

        CachedGoalOutcome {
            goal_hash,
            verdict,
            tree,
            cache_hit: false,
            replay_verified: false,
            fast_domain_kind: Some(fast_kind),
        }
    }

    /// Lookup or prove invariant `laws` for `machine`.
    ///
    /// In [`CacheMode::ZeroTrustReplay`], replays `gdp_wired_kernel::check_laws(machine, laws, &proof)`
    /// on cache hits and rejects/re-proves any tampered certificate.
    pub fn get_or_prove_laws(
        &mut self,
        machine: &Machine,
        laws: &[Law],
        mode: CacheMode,
    ) -> CachedVerdictOutcome {
        let goal_hash = hash_machine_laws(machine, laws);

        if let Some(entry) = self.entries.get(&goal_hash).cloned() {
            let metadata_ok = entry.kind == CachedKind::MachineLaws
                && entry.goal_hash == goal_hash
                && entry.proven;
            let parsed_proof = if metadata_ok {
                entry
                    .laws_proof_json
                    .as_deref()
                    .and_then(|j| serde_json::from_str::<LawsProof>(j).ok())
            } else {
                None
            };

            match mode {
                CacheMode::FastSkip => {
                    if let Some(proof) = parsed_proof {
                        self.stats.hits += 1;
                        let mut verdict = Verdict::proven_checked(Some(proof));
                        verdict.checked = false;
                        return CachedVerdictOutcome {
                            goal_hash,
                            verdict,
                            cache_hit: true,
                            replay_verified: false,
                        };
                    }
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
                CacheMode::ZeroTrustReplay => {
                    if let Some(proof) = parsed_proof {
                        if check_laws(machine, laws, &proof) {
                            self.stats.hits += 1;
                            self.stats.replay_verified += 1;
                            return CachedVerdictOutcome {
                                goal_hash,
                                verdict: Verdict::proven_checked(Some(proof)),
                                cache_hit: true,
                                replay_verified: true,
                            };
                        }
                    }
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
            }
        }

        self.stats.misses += 1;
        let mut opts = ProveOptions::default();
        let verdict = prove_laws(machine, laws, &mut opts);

        if verdict.proven && verdict.checked {
            if let Some(ref proof) = verdict.proof {
                if let Ok(laws_proof_json) = serde_json::to_string(proof) {
                    self.next_seq += 1;
                    self.entries.insert(
                        goal_hash.clone(),
                        CachedObligation {
                            goal_hash: goal_hash.clone(),
                            kind: CachedKind::MachineLaws,
                            proven: true,
                            tree_json: None,
                            laws_proof_json: Some(laws_proof_json),
                            step_proof_json: None,
                            rup_proof_json: None,
                            created_seq: self.next_seq,
                        },
                    );
                }
            }
        }

        CachedVerdictOutcome {
            goal_hash,
            verdict,
            cache_hit: false,
            replay_verified: false,
        }
    }

    /// Lookup or prove invariant `laws` + transition `step_laws` for `machine`.
    ///
    /// In [`CacheMode::ZeroTrustReplay`], replays
    /// `gdp_wired_kernel::check_step_laws(machine, laws, step_laws, &step_proof)` on cache hits
    /// and rejects/re-proves any tampered certificate.
    pub fn get_or_prove_step_laws(
        &mut self,
        machine: &Machine,
        laws: &[Law],
        step_laws: &[StepLaw],
        mode: CacheMode,
    ) -> CachedVerdictOutcome {
        let goal_hash = hash_machine_step_laws(machine, laws, step_laws);

        if let Some(entry) = self.entries.get(&goal_hash).cloned() {
            let metadata_ok =
                entry.kind == CachedKind::StepLaws && entry.goal_hash == goal_hash && entry.proven;
            let parsed_step_proof = if metadata_ok {
                entry
                    .step_proof_json
                    .as_deref()
                    .and_then(|j| serde_json::from_str::<StepProof>(j).ok())
            } else {
                None
            };

            match mode {
                CacheMode::FastSkip => {
                    if let Some(step_proof) = parsed_step_proof {
                        self.stats.hits += 1;
                        let mut verdict = Verdict::proven_checked(Some(step_proof.laws.clone()));
                        verdict.step_proof = Some(step_proof);
                        verdict.checked = false;
                        return CachedVerdictOutcome {
                            goal_hash,
                            verdict,
                            cache_hit: true,
                            replay_verified: false,
                        };
                    }
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
                CacheMode::ZeroTrustReplay => {
                    if let Some(step_proof) = parsed_step_proof {
                        if check_step_laws(machine, laws, step_laws, &step_proof) {
                            self.stats.hits += 1;
                            self.stats.replay_verified += 1;
                            let mut verdict = Verdict::proven_checked(Some(step_proof.laws.clone()));
                            verdict.step_proof = Some(step_proof);
                            return CachedVerdictOutcome {
                                goal_hash,
                                verdict,
                                cache_hit: true,
                                replay_verified: true,
                            };
                        }
                    }
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
            }
        }

        self.stats.misses += 1;
        let mut opts = ProveOptions::default();
        let verdict = prove_step_laws(machine, laws, step_laws, &mut opts);

        if verdict.proven && verdict.checked {
            if let Some(ref step_proof) = verdict.step_proof {
                if let Ok(step_proof_json) = serde_json::to_string(step_proof) {
                    let laws_proof_json = serde_json::to_string(&step_proof.laws).ok();
                    self.next_seq += 1;
                    self.entries.insert(
                        goal_hash.clone(),
                        CachedObligation {
                            goal_hash: goal_hash.clone(),
                            kind: CachedKind::StepLaws,
                            proven: true,
                            tree_json: None,
                            laws_proof_json,
                            step_proof_json: Some(step_proof_json),
                            rup_proof_json: None,
                            created_seq: self.next_seq,
                        },
                    );
                }
            }
        }

        CachedVerdictOutcome {
            goal_hash,
            verdict,
            cache_hit: false,
            replay_verified: false,
        }
    }

    /// Lookup or prove a fixed-width bit-vector law `(claim, check_traps)`.
    ///
    /// In [`CacheMode::ZeroTrustReplay`], re-blasts `claim` into CNF and independently verifies
    /// the cached [`RupProof`] via `gdp_wired_kernel::rup::check_rup(&cnf, &proof)` so neither a
    /// tampered RUP proof nor a forged CNF can ever pass.
    pub fn get_or_prove_bv(
        &mut self,
        name: &str,
        claim: &BvCond,
        check_traps: bool,
        mode: CacheMode,
    ) -> CachedBvOutcome {
        let goal_hash = hash_bv_claim(claim, check_traps);

        if let Some(entry) = self.entries.get(&goal_hash).cloned() {
            let metadata_ok =
                entry.kind == CachedKind::BvClaim && entry.goal_hash == goal_hash && entry.proven;
            let parsed_rup = if metadata_ok {
                entry
                    .rup_proof_json
                    .as_deref()
                    .and_then(|j| serde_json::from_str::<RupProof>(j).ok())
            } else {
                None
            };

            match mode {
                CacheMode::FastSkip => {
                    if let Some(proof) = parsed_rup {
                        self.stats.hits += 1;
                        let rup_steps = proof.steps.len();
                        let clauses = blast_bv_claim(claim, check_traps)
                            .map(|b| b.cnf.len())
                            .unwrap_or(0);
                        return CachedBvOutcome {
                            goal_hash,
                            verdict: BvVerdict::Proven {
                                checked: false,
                                clauses,
                                rup_steps,
                                proof,
                            },
                            cache_hit: true,
                            replay_verified: false,
                        };
                    }
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
                CacheMode::ZeroTrustReplay => {
                    if let Some(proof) = parsed_rup {
                        if let Ok(blasted) = blast_bv_claim(claim, check_traps) {
                            if check_rup(&blasted.cnf, &proof) {
                                self.stats.hits += 1;
                                self.stats.replay_verified += 1;
                                let rup_steps = proof.steps.len();
                                return CachedBvOutcome {
                                    goal_hash,
                                    verdict: BvVerdict::Proven {
                                        checked: true,
                                        clauses: blasted.cnf.len(),
                                        rup_steps,
                                        proof,
                                    },
                                    cache_hit: true,
                                    replay_verified: true,
                                };
                            }
                        }
                    }
                    self.stats.replay_rejected_tampered += 1;
                    self.entries.remove(&goal_hash);
                }
            }
        }

        self.stats.misses += 1;
        let mut budget = WorkBudget::unlimited();
        let verdict = prove_bv_law(name, claim, check_traps, &mut budget);

        if let BvVerdict::Proven {
            checked: true,
            ref proof,
            ..
        } = verdict
        {
            if let Ok(rup_proof_json) = serde_json::to_string(proof) {
                self.next_seq += 1;
                self.entries.insert(
                    goal_hash.clone(),
                    CachedObligation {
                        goal_hash: goal_hash.clone(),
                        kind: CachedKind::BvClaim,
                        proven: true,
                        tree_json: None,
                        laws_proof_json: None,
                        step_proof_json: None,
                        rup_proof_json: Some(rup_proof_json),
                        created_seq: self.next_seq,
                    },
                );
            }
        }

        CachedBvOutcome {
            goal_hash,
            verdict,
            cache_hit: false,
            replay_verified: false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{C, E, RuleBuilder, Term, when};
    use gdp_wired_kernel::rup::{Lit, RupStep};
    use gdp_wired_solver::BvExpr;

    fn def(id: &str, body: &str, contract: &str, effect: &str, callees: &[&str]) -> DefRecord {
        DefRecord {
            def_id: id.to_string(),
            body_hash: hash_str(body),
            contract_hash: hash_str(contract),
            effect_hash: hash_str(effect),
            callees: callees.iter().map(|s| s.to_string()).collect(),
        }
    }

    fn temp_cache_path(tag: &str) -> std::path::PathBuf {
        let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        std::env::temp_dir().join(format!(
            "gdp_wired_proof_cache_test_{tag}_{}_{seq}.json",
            std::process::id()
        ))
    }

    fn simple_counter_machine() -> (Machine, Vec<Law>, Vec<StepLaw>) {
        let mut rb = RuleBuilder::new("bounded_counter");
        let cap = rb.param("cap");
        let n = rb.state("n", 0);
        let inc = rb.flag("inc", n.lt(&cap));
        rb.set_state(&n, when(inc.clone(), n.clone() + 1, n.clone()));
        let inv = rb.law("n_le_cap", n.at_most(&cap));
        let sl = rb.step_law("monotone", Some(inc), Term::var("n'").at_least(&n));
        (rb.build(), vec![inv], vec![sl])
    }

    // ---------------------------------------------------------------------------------------------
    // Level A: Dependency Graph & Contract/Effect Early Cutoff
    // ---------------------------------------------------------------------------------------------

    #[test]
    fn dep_graph_early_cutoff_keeps_callers_clean() {
        // Call chain: app -> mid -> leaf
        let g1 = DepGraph::from_records([
            def("app", "app_v1", "c_app", "e_app", &["mid"]),
            def("mid", "mid_v1", "c_mid", "e_mid", &["leaf"]),
            def("leaf", "leaf_v1", "c_leaf", "e_leaf", &[]),
        ]);
        // Only `leaf` body changes; its contract and effect hashes stay identical!
        let g2 = DepGraph::from_records([
            def("app", "app_v1", "c_app", "e_app", &["mid"]),
            def("mid", "mid_v1", "c_mid", "e_mid", &["leaf"]),
            def("leaf", "leaf_v2_optimized", "c_leaf", "e_leaf", &[]),
        ]);

        let plan = compute_invalidation(&g1, &g2);
        assert_eq!(plan.dirty_defs, vec!["leaf"]);
        assert_eq!(plan.cutoff_defs, vec!["leaf"]);
        assert_eq!(plan.clean_defs, vec!["app", "mid"]);
        assert!(plan.removed_defs.is_empty());
        assert!(plan.reasons["leaf"].contains("early cutoff"));
    }

    #[test]
    fn dep_graph_contract_or_effect_change_transitively_dirties_callers() {
        let g1 = DepGraph::from_records([
            def("app", "app_v1", "c_app", "e_app", &["mid"]),
            def("mid", "mid_v1", "c_mid", "e_mid", &["leaf"]),
            def("leaf", "leaf_v1", "c_leaf_v1", "e_leaf_v1", &[]),
            def("unrelated", "u_v1", "c_u", "e_u", &[]),
        ]);

        // Contract change on `leaf` propagates to `mid` and `app`, leaving `unrelated` clean.
        let g_contract = DepGraph::from_records([
            def("app", "app_v1", "c_app", "e_app", &["mid"]),
            def("mid", "mid_v1", "c_mid", "e_mid", &["leaf"]),
            def("leaf", "leaf_v1", "c_leaf_v2", "e_leaf_v1", &[]),
            def("unrelated", "u_v1", "c_u", "e_u", &[]),
        ]);
        let plan_c = compute_invalidation(&g1, &g_contract);
        assert_eq!(plan_c.dirty_defs, vec!["app", "leaf", "mid"]);
        assert!(plan_c.cutoff_defs.is_empty());
        assert_eq!(plan_c.clean_defs, vec!["unrelated"]);

        // Effect change on `leaf` also propagates transitively.
        let g_effect = DepGraph::from_records([
            def("app", "app_v1", "c_app", "e_app", &["mid"]),
            def("mid", "mid_v1", "c_mid", "e_mid", &["leaf"]),
            def("leaf", "leaf_v1", "c_leaf_v1", "e_leaf_v2", &[]),
            def("unrelated", "u_v1", "c_u", "e_u", &[]),
        ]);
        let plan_e = compute_invalidation(&g1, &g_effect);
        assert_eq!(plan_e.dirty_defs, vec!["app", "leaf", "mid"]);
        assert!(plan_e.cutoff_defs.is_empty());
        assert_eq!(plan_e.clean_defs, vec!["unrelated"]);
    }

    #[test]
    fn dep_graph_handles_cycles_sccs_and_removed_added_defs() {
        // Mutual recursion cycle: a <-> b, plus entry -> a
        let g1 = DepGraph::from_records([
            def("entry", "e1", "ce", "ee", &["a"]),
            def("a", "a1", "ca", "ea", &["b"]),
            def("b", "b1", "cb", "eb", &["a", "old_helper"]),
            def("old_helper", "h1", "ch", "eh", &[]),
        ]);

        // Case 1: body-only change on `a` inside SCC -> early cutoff! `b`, `entry`, `old_helper` stay clean.
        let g_scc_cutoff = DepGraph::from_records([
            def("entry", "e1", "ce", "ee", &["a"]),
            def("a", "a2_refactored", "ca", "ea", &["b"]),
            def("b", "b1", "cb", "eb", &["a", "old_helper"]),
            def("old_helper", "h1", "ch", "eh", &[]),
        ]);
        let plan_cut = compute_invalidation(&g1, &g_scc_cutoff);
        assert_eq!(plan_cut.dirty_defs, vec!["a"]);
        assert_eq!(plan_cut.cutoff_defs, vec!["a"]);
        assert_eq!(plan_cut.clean_defs, vec!["b", "entry", "old_helper"]);

        // Case 2: contract change on `a` inside SCC terminates without infinite loop and dirties a, b, entry.
        let g_scc_contract = DepGraph::from_records([
            def("entry", "e1", "ce", "ee", &["a"]),
            def("a", "a1", "ca_v2", "ea", &["b"]),
            def("b", "b1", "cb", "eb", &["a", "old_helper"]),
            def("old_helper", "h1", "ch", "eh", &[]),
        ]);
        let plan_scc = compute_invalidation(&g1, &g_scc_contract);
        assert_eq!(plan_scc.dirty_defs, vec!["a", "b", "entry"]);
        assert_eq!(plan_scc.clean_defs, vec!["old_helper"]);

        // Case 3: `old_helper` removed, `new_def` added independently
        let g_remove = DepGraph::from_records([
            def("entry", "e1", "ce", "ee", &["a"]),
            def("a", "a1", "ca", "ea", &["b"]),
            def("b", "b1", "cb", "eb", &["a"]),
            def("new_def", "n1", "cn", "en", &[]),
        ]);
        let plan_rem = compute_invalidation(&g1, &g_remove);
        assert_eq!(plan_rem.removed_defs, vec!["old_helper"]);
        assert_eq!(plan_rem.dirty_defs, vec!["a", "b", "entry", "new_def"]);
        assert!(plan_rem.clean_defs.is_empty());
    }

    // ---------------------------------------------------------------------------------------------
    // Level B: Content-Addressed Caching, Zero-Trust Replay & Tamper Rejection
    // ---------------------------------------------------------------------------------------------

    #[test]
    fn goal_cache_hit_replay_fast_domain_and_tamper_rejection() {
        let mut cache = ProofCache::new();
        let goal = Goal::new(
            "bounds_fast",
            vec![
                C::le(E::konst(0), E::var("i")),
                C::lt(E::var("i"), E::var("n")),
                C::le(E::var("n"), E::var("len")),
                C::le(E::var("len"), E::var("i")),
            ],
        );

        // 1. Cold miss -> discharged via fast_domain and cached!
        let r1 = cache.get_or_prove_goal(&goal, CacheMode::ZeroTrustReplay);
        assert!(!r1.cache_hit);
        assert!(!r1.replay_verified);
        assert!(r1.verdict.proven && r1.verdict.checked);
        assert_eq!(r1.fast_domain_kind, Some(FastDischargeKind::DifferenceCycle));
        assert_eq!(cache.stats.misses, 1);
        assert_eq!(cache.stats.hits, 0);
        assert_eq!(cache.stats.fast_domain_discharges, 1);

        // 2. Hit in ZeroTrustReplay (even with renamed goal having identical hypotheses!)
        let renamed_goal = Goal::new("renamed_bounds", goal.hyps.clone());
        assert_eq!(hash_goal(&goal), hash_goal(&renamed_goal));
        let r2 = cache.get_or_prove_goal(&renamed_goal, CacheMode::ZeroTrustReplay);
        assert!(r2.cache_hit);
        assert!(r2.replay_verified);
        assert!(r2.verdict.proven && r2.verdict.checked);
        assert_eq!(cache.stats.hits, 1);
        assert_eq!(cache.stats.replay_verified, 1);

        // 3. Hit in FastSkip (skips kernel replay, marks verdict.checked = false)
        let r3 = cache.get_or_prove_goal(&goal, CacheMode::FastSkip);
        assert!(r3.cache_hit);
        assert!(!r3.replay_verified);
        assert!(r3.verdict.proven && !r3.verdict.checked);
        assert_eq!(cache.stats.hits, 2);
        assert_eq!(cache.stats.replay_verified, 1);

        // 4. Tamper with cached tree JSON -> ZeroTrustReplay MUST reject, increment tampered counter,
        //    re-prove from scratch, and replace the poisoned entry!
        let key = hash_goal(&goal);
        cache.entries.get_mut(&key).unwrap().tree_json = Some(
            serde_json::to_string(&Tree::Leaf {
                leaf: vec![gdp_wired_ir::Step::Input { index: 0 }],
                squares: None,
                products: None,
            })
            .unwrap(),
        );
        let r4 = cache.get_or_prove_goal(&goal, CacheMode::ZeroTrustReplay);
        assert!(!r4.cache_hit);
        assert!(r4.verdict.proven && r4.verdict.checked);
        assert_eq!(cache.stats.replay_rejected_tampered, 1);
        assert_eq!(cache.stats.misses, 2);

        // Next lookup succeeds cleanly with the healed certificate!
        let r5 = cache.get_or_prove_goal(&goal, CacheMode::ZeroTrustReplay);
        assert!(r5.cache_hit && r5.replay_verified && r5.verdict.checked);

        // 5. Poison cache with a bogus `proven: true` entry for a FALSE (SAT) goal!
        let false_goal = Goal::new("sat_goal", vec![C::le(E::var("x"), E::konst(10))]);
        let sat_hash = hash_goal(&false_goal);
        cache.entries.insert(
            sat_hash.clone(),
            CachedObligation {
                goal_hash: sat_hash.clone(),
                kind: CachedKind::QfGoal,
                proven: true,
                tree_json: cache.entries[&key].tree_json.clone(),
                laws_proof_json: None,
                step_proof_json: None,
                rup_proof_json: None,
                created_seq: 999,
            },
        );
        let r_sat = cache.get_or_prove_goal(&false_goal, CacheMode::ZeroTrustReplay);
        assert!(!r_sat.cache_hit);
        assert!(!r_sat.verdict.proven);
        assert_eq!(r_sat.verdict.stuck.as_deref(), Some("sat"));
        assert_eq!(cache.stats.replay_rejected_tampered, 2);
        assert!(!cache.entries.contains_key(&sat_hash));
    }

    #[test]
    fn goal_cache_handles_split_tree_fallback_and_replay() {
        let mut cache = ProofCache::new();
        let split_goal = Goal::new(
            "split_cached",
            vec![
                C::or(vec![
                    C::lt(E::var("x"), E::konst(4)),
                    C::lt(E::var("x"), E::konst(2)),
                ]),
                C::le(E::konst(9), E::var("x")),
            ],
        );
        let r1 = cache.get_or_prove_goal(&split_goal, CacheMode::ZeroTrustReplay);
        assert!(!r1.cache_hit);
        assert!(r1.verdict.proven && r1.verdict.checked);
        assert_eq!(r1.fast_domain_kind, Some(FastDischargeKind::NotDischarged));
        assert!(r1.tree.is_some());

        let r2 = cache.get_or_prove_goal(&split_goal, CacheMode::ZeroTrustReplay);
        assert!(r2.cache_hit && r2.replay_verified);
        assert!(r2.verdict.proven && r2.verdict.checked);
    }

    #[test]
    fn machine_laws_and_step_laws_cache_replay_and_tamper_rejection() {
        let (machine, laws, step_laws) = simple_counter_machine();
        let mut cache = ProofCache::new();

        // Machine laws: miss -> ZeroTrustReplay hit -> tamper -> reject & heal
        let l1 = cache.get_or_prove_laws(&machine, &laws, CacheMode::ZeroTrustReplay);
        assert!(!l1.cache_hit && l1.verdict.proven && l1.verdict.checked);

        let l2 = cache.get_or_prove_laws(&machine, &laws, CacheMode::ZeroTrustReplay);
        assert!(l2.cache_hit && l2.replay_verified && l2.verdict.checked);

        let laws_key = hash_machine_laws(&machine, &laws);
        cache.entries.get_mut(&laws_key).unwrap().laws_proof_json =
            Some(serde_json::to_string(&LawsProof::default()).unwrap());
        let l3 = cache.get_or_prove_laws(&machine, &laws, CacheMode::ZeroTrustReplay);
        assert!(!l3.cache_hit && l3.verdict.proven && l3.verdict.checked);
        assert_eq!(cache.stats.replay_rejected_tampered, 1);

        // Step laws: miss -> ZeroTrustReplay hit -> tamper -> reject & heal
        let s1 =
            cache.get_or_prove_step_laws(&machine, &laws, &step_laws, CacheMode::ZeroTrustReplay);
        assert!(!s1.cache_hit && s1.verdict.proven && s1.verdict.checked);

        let s2 =
            cache.get_or_prove_step_laws(&machine, &laws, &step_laws, CacheMode::ZeroTrustReplay);
        assert!(s2.cache_hit && s2.replay_verified && s2.verdict.checked);

        let step_key = hash_machine_step_laws(&machine, &laws, &step_laws);
        cache.entries.get_mut(&step_key).unwrap().step_proof_json =
            Some(serde_json::to_string(&StepProof::default()).unwrap());
        let s3 =
            cache.get_or_prove_step_laws(&machine, &laws, &step_laws, CacheMode::ZeroTrustReplay);
        assert!(!s3.cache_hit && s3.verdict.proven && s3.verdict.checked);
        assert_eq!(cache.stats.replay_rejected_tampered, 2);
    }

    #[test]
    fn bv_cache_rup_replay_and_tamper_rejection() {
        let mut cache = ProofCache::new();
        // Valid 8-bit claim: (x & 7) < 8
        let x = BvExpr::u8_var("x");
        let claim = BvCond::ult(
            BvExpr::bit_and(x, BvExpr::konst(7, 8)),
            BvExpr::konst(8, 8),
        );

        let b1 = cache.get_or_prove_bv("mask_lt_8", &claim, true, CacheMode::ZeroTrustReplay);
        assert!(!b1.cache_hit);
        assert!(matches!(b1.verdict, BvVerdict::Proven { checked: true, .. }));

        let b2 = cache.get_or_prove_bv("mask_lt_8", &claim, true, CacheMode::ZeroTrustReplay);
        assert!(b2.cache_hit && b2.replay_verified);
        assert!(matches!(b2.verdict, BvVerdict::Proven { checked: true, .. }));

        // Tamper RUP proof with bogus empty/invalid proof -> rejected & re-proved!
        let key = hash_bv_claim(&claim, true);
        cache.entries.get_mut(&key).unwrap().rup_proof_json = Some(
            serde_json::to_string(&RupProof {
                steps: vec![RupStep::Add(vec![Lit(1)]), RupStep::Add(vec![])],
            })
            .unwrap(),
        );
        let b3 = cache.get_or_prove_bv("mask_lt_8", &claim, true, CacheMode::ZeroTrustReplay);
        assert!(!b3.cache_hit);
        assert!(matches!(b3.verdict, BvVerdict::Proven { checked: true, .. }));
        assert_eq!(cache.stats.replay_rejected_tampered, 1);

        // False BV claim must return Counterexample and never poison the cache
        let bad_claim = BvCond::ult(BvExpr::u8_var("x"), BvExpr::konst(10, 8));
        let b_bad = cache.get_or_prove_bv("false_bv", &bad_claim, true, CacheMode::ZeroTrustReplay);
        assert!(!b_bad.cache_hit);
        assert!(matches!(b_bad.verdict, BvVerdict::Counterexample { .. }));
        assert!(!cache.entries.contains_key(&hash_bv_claim(&bad_claim, true)));
    }

    #[test]
    fn persistence_round_trip_version_fail_closed_and_plan_update() {
        let path = temp_cache_path("roundtrip");
        let mut cache = ProofCache::new();

        let g1 = DepGraph::from_records([
            def("caller", "c1", "cc", "ec", &["callee"]),
            def("callee", "k1", "ck", "ek", &[]),
        ]);
        let p1 = cache.plan_and_update_graph(g1);
        assert_eq!(p1.dirty_defs, vec!["callee", "caller"]);

        let goal = Goal::new(
            "persist_goal",
            vec![
                C::le(E::konst(10), E::var("x")),
                C::le(E::var("x"), E::konst(5)),
            ],
        );
        let r1 = cache.get_or_prove_goal(&goal, CacheMode::ZeroTrustReplay);
        assert!(r1.verdict.proven && r1.verdict.checked);

        // Early cutoff update preserves goal-hash entries and increments `stats.cutoffs`!
        let g2 = DepGraph::from_records([
            def("caller", "c1", "cc", "ec", &["callee"]),
            def("callee", "k2_faster", "ck", "ek", &[]),
        ]);
        let p2 = cache.plan_and_update_graph(g2);
        assert_eq!(p2.cutoff_defs, vec!["callee"]);
        assert_eq!(p2.clean_defs, vec!["caller"]);
        assert_eq!(cache.stats.cutoffs, 1);
        assert!(cache.entries.contains_key(&hash_goal(&goal)));

        // Save atomically and reload!
        cache.save_to_file(&path).expect("save_to_file succeeds");
        let mut reloaded = ProofCache::load_from_file(&path).expect("load_from_file succeeds");
        assert_eq!(reloaded, cache);
        let r2 = reloaded.get_or_prove_goal(&goal, CacheMode::ZeroTrustReplay);
        assert!(r2.cache_hit && r2.replay_verified && r2.verdict.checked);

        // Schema version mismatch -> fail-closed!
        let mut bad_schema = reloaded.clone();
        bad_schema.schema_version = PROOF_CACHE_SCHEMA_VERSION + 1;
        bad_schema.save_to_file(&path).unwrap();
        let err_schema = ProofCache::load_from_file(&path).unwrap_err();
        assert!(err_schema.contains("schema_version mismatch"));
        assert!(ProofCache::load_or_new(&path).entries.is_empty());

        // Engine version mismatch -> fail-closed!
        let mut bad_engine = reloaded.clone();
        bad_engine.engine_version = "0.0.0-incompatible".to_string();
        bad_engine.save_to_file(&path).unwrap();
        let err_engine = ProofCache::load_from_file(&path).unwrap_err();
        assert!(err_engine.contains("engine_version mismatch"));
        assert!(ProofCache::load_or_new(&path).entries.is_empty());

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn fast_skip_modes_cross_kind_tamper_and_hash_sensitivity() {
        let (machine, laws, step_laws) = simple_counter_machine();
        let mut cache = ProofCache::new();

        // Populate laws, step_laws, bv
        assert!(cache.get_or_prove_laws(&machine, &laws, CacheMode::ZeroTrustReplay).verdict.checked);
        assert!(cache.get_or_prove_step_laws(&machine, &laws, &step_laws, CacheMode::ZeroTrustReplay).verdict.checked);
        let claim = BvCond::ult(
            BvExpr::bit_and(BvExpr::u8_var("x"), BvExpr::konst(3, 8)),
            BvExpr::konst(4, 8),
        );
        assert!(matches!(
            cache.get_or_prove_bv("mask4", &claim, true, CacheMode::ZeroTrustReplay).verdict,
            BvVerdict::Proven { checked: true, .. }
        ));

        // FastSkip hits return proven=true, checked=false, replay_verified=false
        let l_fast = cache.get_or_prove_laws(&machine, &laws, CacheMode::FastSkip);
        assert!(l_fast.cache_hit && !l_fast.replay_verified && l_fast.verdict.proven && !l_fast.verdict.checked);
        let s_fast = cache.get_or_prove_step_laws(&machine, &laws, &step_laws, CacheMode::FastSkip);
        assert!(s_fast.cache_hit && !s_fast.replay_verified && s_fast.verdict.proven && !s_fast.verdict.checked);
        let b_fast = cache.get_or_prove_bv("mask4", &claim, true, CacheMode::FastSkip);
        assert!(b_fast.cache_hit && !b_fast.replay_verified);
        assert!(matches!(b_fast.verdict, BvVerdict::Proven { checked: false, .. }));

        // Cross-kind tampering: change entry kind on laws_key to QfGoal -> rejected & re-proved!
        let laws_key = hash_machine_laws(&machine, &laws);
        cache.entries.get_mut(&laws_key).unwrap().kind = CachedKind::QfGoal;
        let l_re = cache.get_or_prove_laws(&machine, &laws, CacheMode::ZeroTrustReplay);
        assert!(!l_re.cache_hit && l_re.verdict.proven && l_re.verdict.checked);
        assert_eq!(cache.stats.replay_rejected_tampered, 1);

        // Hash sensitivity checks
        assert_ne!(hash_bv_claim(&claim, true), hash_bv_claim(&claim, false));
        assert_ne!(
            hash_machine_laws(&machine, &laws),
            hash_machine_step_laws(&machine, &laws, &step_laws)
        );

        // Self-loop SCC in dep graph terminates cleanly
        let s1 = DepGraph::from_records([def("self_rec", "b1", "c1", "e1", &["self_rec"])]);
        let s2 = DepGraph::from_records([def("self_rec", "b1", "c2", "e1", &["self_rec"])]);
        let p_self = compute_invalidation(&s1, &s2);
        assert_eq!(p_self.dirty_defs, vec!["self_rec"]);
        assert!(p_self.clean_defs.is_empty());
    }
}
