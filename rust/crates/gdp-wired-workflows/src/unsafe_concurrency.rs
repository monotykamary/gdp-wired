//! Kernel-Verified Concurrent `unsafe` Protocol Specifications & Owicki–Gries Verifier
//! (`gdp-wired/unsafe_concurrency`).
//!
//! Models canonical concurrent `unsafe` Rust synchronization protocols as exact `gdp_wired_ir`
//! state machines with both:
//! 1. Full-protocol inductive invariant + step-law verification via [`prove_machine_steps`]
//!    (independently kernel-checked by `gdp-wired-kernel`), AND
//! 2. Per-role **Owicki–Gries pairwise interference-freedom** verification via
//!    [`crate::conflicts::check_conflicts`], proving that every role's atomic transitions preserve
//!    every other role's relied-upon invariants without schema collisions, contradictions, or
//!    cross-role dead transitions.
//!
//! Four canonical concurrent `unsafe` protocols are provided out of the box:
//! - [`spsc_ring_protocol`]: lock-free single-producer / single-consumer ring buffer with cached
//!   monotonic acquire-observed indices (`head_obs <= head`, `tail_obs <= tail`, `tail - head <= cap`).
//! - [`arc_refcount_protocol`]: atomic reference-counting lifecycle proving no double-free, no
//!   clone-after-free, and no use-after-free (`dealloc <= 1`, `dealloc == 1 <=> strong == 0`).
//! - [`rwlock_protocol`]: reader-writer mutual exclusion (`writers <= 1`, `writers == 1 => readers == 0`).
//! - [`once_lock_protocol`]: one-time lazy initialization (`Uninit -> Initializing -> Initialized`
//!   with abort retry, single write `init_writes <= 1`, no reads before initialized, terminal init).

use crate::authz::prove_machine_steps;
use crate::conflicts::{CheckConflictsOptions, ConflictReport, MachineEntry, check_conflicts};
use gdp_wired_ir::{Law, Machine, RuleBuilder, StepLaw, Term, Verdict, all, when};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};

/// Specification of a concurrent `unsafe` protocol: both its combined interleaved protocol
/// machine and its decomposed per-role machines for Owicki–Gries interference checking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConcurrentProtocolSpec {
    pub name: String,
    pub roles: Vec<String>,
    pub machine: Machine,
    pub laws: Vec<Law>,
    pub step_laws: Vec<StepLaw>,
    /// Per-role machines `(role_name, machine, laws, step_laws)` converted to [`MachineEntry`]s
    /// for [`check_conflicts`].
    pub role_machines: Vec<(String, Machine, Vec<Law>, Vec<StepLaw>)>,
}

impl ConcurrentProtocolSpec {
    /// Convert [`Self::role_machines`] into [`MachineEntry`] items for [`check_conflicts`].
    pub fn role_entries(&self) -> Vec<MachineEntry> {
        self.role_machines
            .iter()
            .map(|(name, machine, laws, step_laws)| MachineEntry {
                name: name.clone(),
                machine: machine.clone(),
                laws: laws.clone(),
                step_laws: step_laws.clone(),
                bindings: IndexMap::new(),
            })
            .collect()
    }
}

/// Complete kernel-checked verification report for a [`ConcurrentProtocolSpec`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConcurrentProtocolReport {
    pub name: String,
    pub roles: Vec<String>,
    pub machine_proven: bool,
    pub machine_checked: bool,
    pub owicki_gries_conflict_free: bool,
    pub owicki_gries_checked: bool,
    pub all_proven: bool,
    pub assumptions: Vec<String>,
    pub verdict: Verdict,
    pub conflict_report: ConflictReport,
}

/// Explicit memory-model and synchronization assumptions for verified concurrent `unsafe` protocols.
pub fn concurrent_protocol_assumptions() -> Vec<String> {
    vec![
        "Atomic operations follow an Acquire/Release (or SeqCst) synchronization discipline sufficient to establish happens-before ordering between publisher stores and observer loads; purely `Relaxed` weak-memory reorderings (out-of-thin-air or unsynchronized data accesses) are NOT permitted by this model.".into(),
        "Each protocol transition models an atomic compare-exchange, fetch-add/sub, or acquire/release synchronization step under interleaving semantics (sequential consistency over the synchronized atomic state variables).".into(),
        "Monotonic indices and reference counts are modeled as exact unbounded non-negative integers in `gdp-wired-kernel`; callers must ensure concrete `usize` counters do not wrap around (e.g., `Arc` aborting on `isize::MAX` clones or SPSC indices bounded below `usize::MAX`).".into(),
        "Owicki–Gries interference freedom is kernel-checked pairwise across all decomposed role machines via `check_conflicts`, ensuring no role's atomic step violates any other role's relied-upon invariant or disables another role's live transitions.".into(),
    ]
}

/// Verify a [`ConcurrentProtocolSpec`] with both full-protocol [`prove_machine_steps`] AND
/// per-role Owicki–Gries interference freedom via [`check_conflicts`].
pub fn verify_concurrent_protocol(spec: &ConcurrentProtocolSpec) -> ConcurrentProtocolReport {
    let verdict = prove_machine_steps(&spec.machine, &spec.laws, &spec.step_laws);
    let machine_proven = verdict.proven;
    let machine_checked = verdict.checked;

    let entries = spec.role_entries();
    let conflict_report = check_conflicts(&entries, &CheckConflictsOptions::default());
    let owicki_gries_conflict_free =
        conflict_report.conflict_free && conflict_report.proven_conflict_free;
    let owicki_gries_checked = conflict_report.checked;

    let all_proven =
        machine_proven && machine_checked && owicki_gries_conflict_free && owicki_gries_checked;

    ConcurrentProtocolReport {
        name: spec.name.clone(),
        roles: spec.roles.clone(),
        machine_proven,
        machine_checked,
        owicki_gries_conflict_free,
        owicki_gries_checked,
        all_proven,
        assumptions: concurrent_protocol_assumptions(),
        verdict,
        conflict_report,
    }
}

// =================================================================================================
// 1. SPSC Lock-Free Ring Buffer Protocol (Acquire/Release Cached Monotonic Indices)
// =================================================================================================

/// Canonical SPSC lock-free ring buffer protocol with producer and consumer roles.
///
/// Tracks unbounded monotonic indices `head <= tail <= head + cap` alongside each side's
/// acquire-cached observation of the peer (`head_obs <= head`, `tail_obs <= tail`).
///
/// Proves:
/// - `head_obs <= head` and `tail_obs <= tail` (cached observations never overshoot true indices)
/// - `head <= tail` and `tail <= head + cap` (valid occupancy invariant)
/// - Producer writes only when `tail < head_obs + cap`, guaranteeing `tail < head + cap`
/// - Consumer reads only when `head < tail_obs`, guaranteeing `head < tail` (strictly disjoint
///   from the producer's write slot!)
/// - Both indices are monotonically non-decreasing (`head <= head' && tail <= tail'`)
/// - Producer and consumer role machines are Owicki–Gries interference-free.
pub fn spsc_ring_protocol() -> ConcurrentProtocolSpec {
    // Combined full protocol machine.
    let mut r = RuleBuilder::new("spsc_ring_protocol");
    let cap = r.param("cap");
    r.pre(cap.at_least(1));

    let op = r.input("op");
    let obs_val = r.input("obs_val");

    let head = r.state("head", 0);
    let tail = r.state("tail", 0);
    let head_obs = r.state("head_obs", 0);
    let tail_obs = r.state("tail_obs", 0);

    let prod_push = r.flag(
        "prod_push",
        all([op.eq_to(0), tail.lt(head_obs.clone() + cap.clone())]),
    );
    let prod_refresh_head = r.flag(
        "prod_refresh_head",
        all([
            op.eq_to(1),
            head_obs.le(&obs_val),
            obs_val.le(&head),
        ]),
    );
    let cons_pop = r.flag("cons_pop", all([op.eq_to(2), head.lt(&tail_obs)]));
    let cons_refresh_tail = r.flag(
        "cons_refresh_tail",
        all([
            op.eq_to(3),
            tail_obs.le(&obs_val),
            obs_val.le(&tail),
        ]),
    );

    r.set_state(&tail, when(prod_push.clone(), tail.clone() + 1, tail.clone()));
    r.set_state(
        &head_obs,
        when(prod_refresh_head, obs_val.clone(), head_obs.clone()),
    );
    r.set_state(&head, when(cons_pop.clone(), head.clone() + 1, head.clone()));
    r.set_state(
        &tail_obs,
        when(cons_refresh_tail, obs_val, tail_obs.clone()),
    );

    let laws = vec![
        r.law("head_obs_le_head", head_obs.le(&head)),
        r.law("tail_obs_le_tail", tail_obs.le(&tail)),
        r.law("head_le_tail", head.le(&tail)),
        r.law("occupancy_le_cap", tail.le(head.clone() + cap.clone())),
    ];

    let head_next = Term::var("head'");
    let tail_next = Term::var("tail'");
    let step_laws = vec![
        r.step_law(
            "prod_writes_within_capacity",
            Some(prod_push),
            tail.lt(head.clone() + cap.clone()),
        ),
        r.step_law("cons_reads_written_slot", Some(cons_pop), head.lt(&tail)),
        r.step_law(
            "indices_monotone",
            None,
            all([head.le(&head_next), tail.le(&tail_next)]),
        ),
    ];
    let machine = r.build();

    // Role 1: Producer
    let mut rp = RuleBuilder::new("spsc_producer");
    let p_cap = rp.param("cap");
    rp.pre(p_cap.at_least(1));
    let p_op = rp.input("op");
    let p_obs = rp.input("obs_val");
    let p_head = rp.state("head", 0);
    let p_tail = rp.state("tail", 0);
    let p_head_obs = rp.state("head_obs", 0);
    let p_tail_obs = rp.state("tail_obs", 0);

    let p_push = rp.flag(
        "prod_push",
        all([p_op.eq_to(0), p_tail.lt(p_head_obs.clone() + p_cap.clone())]),
    );
    let p_refresh = rp.flag(
        "prod_refresh_head",
        all([p_op.eq_to(1), p_head_obs.le(&p_obs), p_obs.le(&p_head)]),
    );
    rp.set_state(&p_head, p_head.clone());
    rp.set_state(&p_tail, when(p_push, p_tail.clone() + 1, p_tail.clone()));
    rp.set_state(&p_head_obs, when(p_refresh, p_obs, p_head_obs.clone()));
    rp.set_state(&p_tail_obs, p_tail_obs.clone());

    let p_laws = vec![
        rp.law("head_obs_le_head", p_head_obs.le(&p_head)),
        rp.law("head_le_tail", p_head.le(&p_tail)),
        rp.law("occupancy_le_cap", p_tail.le(p_head.clone() + p_cap.clone())),
    ];
    let prod_machine = rp.build();

    // Role 2: Consumer
    let mut rc = RuleBuilder::new("spsc_consumer");
    let c_cap = rc.param("cap");
    rc.pre(c_cap.at_least(1));
    let c_op = rc.input("op");
    let c_obs = rc.input("obs_val");
    let c_head = rc.state("head", 0);
    let c_tail = rc.state("tail", 0);
    let c_head_obs = rc.state("head_obs", 0);
    let c_tail_obs = rc.state("tail_obs", 0);

    let c_pop = rc.flag("cons_pop", all([c_op.eq_to(0), c_head.lt(&c_tail_obs)]));
    let c_refresh = rc.flag(
        "cons_refresh_tail",
        all([c_op.eq_to(1), c_tail_obs.le(&c_obs), c_obs.le(&c_tail)]),
    );
    rc.set_state(&c_head, when(c_pop, c_head.clone() + 1, c_head.clone()));
    rc.set_state(&c_tail, c_tail.clone());
    rc.set_state(&c_head_obs, c_head_obs.clone());
    rc.set_state(&c_tail_obs, when(c_refresh, c_obs, c_tail_obs.clone()));

    let c_laws = vec![
        rc.law("tail_obs_le_tail", c_tail_obs.le(&c_tail)),
        rc.law("head_le_tail", c_head.le(&c_tail)),
        rc.law("occupancy_le_cap", c_tail.le(c_head.clone() + c_cap.clone())),
    ];
    let cons_machine = rc.build();

    ConcurrentProtocolSpec {
        name: "spsc_ring_protocol".into(),
        roles: vec!["spsc_producer".into(), "spsc_consumer".into()],
        machine,
        laws,
        step_laws,
        role_machines: vec![
            ("spsc_producer".into(), prod_machine, p_laws, Vec::new()),
            ("spsc_consumer".into(), cons_machine, c_laws, Vec::new()),
        ],
    }
}

// =================================================================================================
// 2. Arc Atomic Reference-Counting Protocol
// =================================================================================================

/// Canonical `Arc<T>` strong reference-counting protocol with `cloner_reader` and `dropper` roles.
///
/// Proves:
/// - `dealloc <= 1` (at most one deallocation — no double-free)
/// - `dealloc == 1 => strong == 0` and `strong >= 1 => dealloc == 0` (no use-after-free or
///   clone-after-free)
/// - `strong == 0 => dealloc == 1` (final drop always reclaims the allocation)
/// - `dealloc <= dealloc'` (deallocation is irreversible)
/// - Cloner/reader and dropper role machines are Owicki–Gries interference-free.
pub fn arc_refcount_protocol() -> ConcurrentProtocolSpec {
    let mut r = RuleBuilder::new("arc_refcount_protocol");
    let op = r.input("op");

    let strong = r.state("strong", 1);
    let dealloc = r.state("dealloc", 0);

    let arc_clone = r.flag("arc_clone", all([op.eq_to(0), strong.at_least(1)]));
    let arc_drop_handle = r.flag("arc_drop_handle", all([op.eq_to(1), strong.at_least(2)]));
    let arc_final_drop = r.flag(
        "arc_final_drop",
        all([op.eq_to(2), strong.eq_to(1), dealloc.eq_to(0)]),
    );
    let arc_read = r.flag(
        "arc_read",
        all([op.eq_to(3), strong.at_least(1), dealloc.eq_to(0)]),
    );

    r.set_state(
        &strong,
        when(
            arc_clone.clone(),
            strong.clone() + 1,
            when(
                arc_drop_handle,
                strong.clone() - 1,
                when(arc_final_drop.clone(), 0, strong.clone()),
            ),
        ),
    );
    r.set_state(
        &dealloc,
        when(arc_final_drop.clone(), 1, dealloc.clone()),
    );

    let laws = vec![
        r.law("dealloc_at_most_once", dealloc.at_most(1)),
        r.law(
            "dealloc_implies_zero_strong",
            dealloc.eq_to(1).implies(strong.eq_to(0)),
        ),
        r.law(
            "live_strong_implies_not_dealloc",
            strong.at_least(1).implies(dealloc.eq_to(0)),
        ),
        r.law(
            "zero_strong_implies_dealloc",
            strong.eq_to(0).implies(dealloc.eq_to(1)),
        ),
    ];

    let strong_next = Term::var("strong'");
    let dealloc_next = Term::var("dealloc'");
    let step_laws = vec![
        r.step_law(
            "no_use_after_free_on_read",
            Some(arc_read),
            all([strong.at_least(1), dealloc.eq_to(0)]),
        ),
        r.step_law(
            "no_clone_after_free",
            Some(arc_clone),
            all([dealloc.eq_to(0), dealloc_next.eq_to(0)]),
        ),
        r.step_law(
            "no_double_free",
            Some(arc_final_drop),
            all([
                dealloc.eq_to(0),
                dealloc_next.eq_to(1),
                strong_next.eq_to(0),
            ]),
        ),
        r.step_law("dealloc_monotone", None, dealloc.le(&dealloc_next)),
    ];
    let machine = r.build();

    // Role 1: Cloner / Reader
    let mut rc = RuleBuilder::new("arc_cloner_reader");
    let c_op = rc.input("op");
    let c_strong = rc.state("strong", 1);
    let c_dealloc = rc.state("dealloc", 0);

    let c_clone = rc.flag("arc_clone", all([c_op.eq_to(0), c_strong.at_least(1)]));
    let _c_read = rc.flag(
        "arc_read",
        all([c_op.eq_to(1), c_strong.at_least(1), c_dealloc.eq_to(0)]),
    );
    rc.set_state(
        &c_strong,
        when(c_clone, c_strong.clone() + 1, c_strong.clone()),
    );
    rc.set_state(&c_dealloc, c_dealloc.clone());

    let c_laws = vec![
        rc.law("dealloc_at_most_once", c_dealloc.at_most(1)),
        rc.law(
            "dealloc_implies_zero_strong",
            c_dealloc.eq_to(1).implies(c_strong.eq_to(0)),
        ),
        rc.law(
            "live_strong_implies_not_dealloc",
            c_strong.at_least(1).implies(c_dealloc.eq_to(0)),
        ),
    ];
    let cloner_machine = rc.build();

    // Role 2: Dropper
    let mut rd = RuleBuilder::new("arc_dropper");
    let d_op = rd.input("op");
    let d_strong = rd.state("strong", 1);
    let d_dealloc = rd.state("dealloc", 0);

    let d_drop = rd.flag("arc_drop_handle", all([d_op.eq_to(0), d_strong.at_least(2)]));
    let d_final = rd.flag(
        "arc_final_drop",
        all([d_op.eq_to(1), d_strong.eq_to(1), d_dealloc.eq_to(0)]),
    );
    rd.set_state(
        &d_strong,
        when(
            d_drop,
            d_strong.clone() - 1,
            when(d_final.clone(), 0, d_strong.clone()),
        ),
    );
    rd.set_state(&d_dealloc, when(d_final, 1, d_dealloc.clone()));

    let d_laws = vec![
        rd.law("dealloc_at_most_once", d_dealloc.at_most(1)),
        rd.law(
            "dealloc_implies_zero_strong",
            d_dealloc.eq_to(1).implies(d_strong.eq_to(0)),
        ),
        rd.law(
            "live_strong_implies_not_dealloc",
            d_strong.at_least(1).implies(d_dealloc.eq_to(0)),
        ),
        rd.law(
            "zero_strong_implies_dealloc",
            d_strong.eq_to(0).implies(d_dealloc.eq_to(1)),
        ),
    ];
    let dropper_machine = rd.build();

    ConcurrentProtocolSpec {
        name: "arc_refcount_protocol".into(),
        roles: vec!["arc_cloner_reader".into(), "arc_dropper".into()],
        machine,
        laws,
        step_laws,
        role_machines: vec![
            ("arc_cloner_reader".into(), cloner_machine, c_laws, Vec::new()),
            ("arc_dropper".into(), dropper_machine, d_laws, Vec::new()),
        ],
    }
}

// =================================================================================================
// 3. RwLock Reader-Writer Mutual Exclusion Protocol
// =================================================================================================

/// Canonical `RwLock<T>` mutual-exclusion protocol with `rwlock_reader` and `rwlock_writer` roles.
///
/// Proves:
/// - `writers <= 1` (at most one active writer)
/// - `writers == 1 => readers == 0` (writer excludes all readers, and active readers exclude writers)
/// - Reader and writer role machines are Owicki–Gries interference-free.
pub fn rwlock_protocol() -> ConcurrentProtocolSpec {
    let mut r = RuleBuilder::new("rwlock_protocol");
    let op = r.input("op");

    let readers = r.state("readers", 0);
    let writers = r.state("writers", 0);

    let reader_acquire = r.flag("reader_acquire", all([op.eq_to(0), writers.eq_to(0)]));
    let reader_release = r.flag("reader_release", all([op.eq_to(1), readers.at_least(1)]));
    let writer_acquire = r.flag(
        "writer_acquire",
        all([op.eq_to(2), writers.eq_to(0), readers.eq_to(0)]),
    );
    let writer_release = r.flag("writer_release", all([op.eq_to(3), writers.eq_to(1)]));

    r.set_state(
        &readers,
        when(
            reader_acquire.clone(),
            readers.clone() + 1,
            when(reader_release, readers.clone() - 1, readers.clone()),
        ),
    );
    r.set_state(
        &writers,
        when(
            writer_acquire.clone(),
            1,
            when(writer_release, 0, writers.clone()),
        ),
    );

    let laws = vec![
        r.law("single_writer", writers.at_most(1)),
        r.law(
            "writer_excludes_readers",
            writers.eq_to(1).implies(readers.eq_to(0)),
        ),
    ];

    let readers_next = Term::var("readers'");
    let writers_next = Term::var("writers'");
    let step_laws = vec![
        r.step_law(
            "reader_acquire_no_writer",
            Some(reader_acquire),
            all([writers.eq_to(0), writers_next.eq_to(0)]),
        ),
        r.step_law(
            "writer_acquire_exclusive",
            Some(writer_acquire),
            all([
                readers.eq_to(0),
                writers.eq_to(0),
                writers_next.eq_to(1),
                readers_next.eq_to(0),
            ]),
        ),
    ];
    let machine = r.build();

    // Role 1: Reader
    let mut rr = RuleBuilder::new("rwlock_reader");
    let r_op = rr.input("op");
    let r_readers = rr.state("readers", 0);
    let r_writers = rr.state("writers", 0);

    let r_acq = rr.flag("reader_acquire", all([r_op.eq_to(0), r_writers.eq_to(0)]));
    let r_rel = rr.flag("reader_release", all([r_op.eq_to(1), r_readers.at_least(1)]));
    rr.set_state(
        &r_readers,
        when(
            r_acq,
            r_readers.clone() + 1,
            when(r_rel, r_readers.clone() - 1, r_readers.clone()),
        ),
    );
    rr.set_state(&r_writers, r_writers.clone());

    let r_laws = vec![
        rr.law("single_writer", r_writers.at_most(1)),
        rr.law(
            "writer_excludes_readers",
            r_writers.eq_to(1).implies(r_readers.eq_to(0)),
        ),
    ];
    let reader_machine = rr.build();

    // Role 2: Writer
    let mut rw = RuleBuilder::new("rwlock_writer");
    let w_op = rw.input("op");
    let w_readers = rw.state("readers", 0);
    let w_writers = rw.state("writers", 0);

    let w_acq = rw.flag(
        "writer_acquire",
        all([w_op.eq_to(0), w_writers.eq_to(0), w_readers.eq_to(0)]),
    );
    let w_rel = rw.flag("writer_release", all([w_op.eq_to(1), w_writers.eq_to(1)]));
    rw.set_state(&w_readers, w_readers.clone());
    rw.set_state(
        &w_writers,
        when(w_acq, 1, when(w_rel, 0, w_writers.clone())),
    );

    let w_laws = vec![
        rw.law("single_writer", w_writers.at_most(1)),
        rw.law(
            "writer_excludes_readers",
            w_writers.eq_to(1).implies(w_readers.eq_to(0)),
        ),
    ];
    let writer_machine = rw.build();

    ConcurrentProtocolSpec {
        name: "rwlock_protocol".into(),
        roles: vec!["rwlock_reader".into(), "rwlock_writer".into()],
        machine,
        laws,
        step_laws,
        role_machines: vec![
            ("rwlock_reader".into(), reader_machine, r_laws, Vec::new()),
            ("rwlock_writer".into(), writer_machine, w_laws, Vec::new()),
        ],
    }
}

// =================================================================================================
// 4. OnceLock One-Time Lazy Initialization Protocol
// =================================================================================================

/// Canonical `OnceLock<T>` protocol (`0 = Uninit`, `1 = Initializing`, `2 = Initialized`) with
/// `once_lock_initializer` and `once_lock_reader` roles.
///
/// Proves:
/// - `state <= 2`
/// - `init_writes <= 1` (payload is published at most once)
/// - `state < 2 => init_writes == 0` and `state == 2 => init_writes == 1`
/// - `state < 2 => reads == 0` (no uninitialized reads)
/// - `state == 2` is terminal (`state == 2 => state' == 2 && init_writes' == 1`)
/// - Initializer and reader role machines are Owicki–Gries interference-free.
pub fn once_lock_protocol() -> ConcurrentProtocolSpec {
    let mut r = RuleBuilder::new("once_lock_protocol");
    let op = r.input("op");

    let state = r.state("state", 0);
    let init_writes = r.state("init_writes", 0);
    let reads = r.state("reads", 0);

    let claim_init = r.flag("claim_init", all([op.eq_to(0), state.eq_to(0)]));
    let publish_init = r.flag("publish_init", all([op.eq_to(1), state.eq_to(1)]));
    let abort_init = r.flag("abort_init", all([op.eq_to(2), state.eq_to(1)]));
    let read_value = r.flag("read_value", all([op.eq_to(3), state.eq_to(2)]));

    r.set_state(
        &state,
        when(
            claim_init,
            1,
            when(
                publish_init.clone(),
                2,
                when(abort_init, 0, state.clone()),
            ),
        ),
    );
    r.set_state(
        &init_writes,
        when(publish_init.clone(), init_writes.clone() + 1, init_writes.clone()),
    );
    r.set_state(
        &reads,
        when(read_value.clone(), reads.clone() + 1, reads.clone()),
    );

    let laws = vec![
        r.law("valid_state", state.at_most(2)),
        r.law("init_written_at_most_once", init_writes.at_most(1)),
        r.law(
            "not_initialized_means_zero_writes",
            state.lt(2).implies(init_writes.eq_to(0)),
        ),
        r.law(
            "initialized_means_one_write",
            state.eq_to(2).implies(init_writes.eq_to(1)),
        ),
        r.law(
            "no_reads_before_initialized",
            state.lt(2).implies(reads.eq_to(0)),
        ),
    ];

    let state_next = Term::var("state'");
    let init_writes_next = Term::var("init_writes'");
    let step_laws = vec![
        r.step_law(
            "initialized_is_terminal",
            Some(state.eq_to(2)),
            all([state_next.eq_to(2), init_writes_next.eq_to(1)]),
        ),
        r.step_law(
            "read_requires_initialized",
            Some(read_value),
            all([state.eq_to(2), init_writes.eq_to(1)]),
        ),
        r.step_law(
            "publish_only_once",
            Some(publish_init),
            all([
                init_writes.eq_to(0),
                init_writes_next.eq_to(1),
                state_next.eq_to(2),
            ]),
        ),
    ];
    let machine = r.build();

    // Role 1: Initializer
    let mut ri = RuleBuilder::new("once_lock_initializer");
    let i_op = ri.input("op");
    let i_state = ri.state("state", 0);
    let i_writes = ri.state("init_writes", 0);
    let i_reads = ri.state("reads", 0);

    let i_claim = ri.flag("claim_init", all([i_op.eq_to(0), i_state.eq_to(0)]));
    let i_publish = ri.flag("publish_init", all([i_op.eq_to(1), i_state.eq_to(1)]));
    let i_abort = ri.flag("abort_init", all([i_op.eq_to(2), i_state.eq_to(1)]));

    ri.set_state(
        &i_state,
        when(
            i_claim,
            1,
            when(i_publish.clone(), 2, when(i_abort, 0, i_state.clone())),
        ),
    );
    ri.set_state(
        &i_writes,
        when(i_publish, i_writes.clone() + 1, i_writes.clone()),
    );
    ri.set_state(&i_reads, i_reads.clone());

    let i_laws = vec![
        ri.law("valid_state", i_state.at_most(2)),
        ri.law("init_written_at_most_once", i_writes.at_most(1)),
        ri.law(
            "not_initialized_means_zero_writes",
            i_state.lt(2).implies(i_writes.eq_to(0)),
        ),
        ri.law(
            "initialized_means_one_write",
            i_state.eq_to(2).implies(i_writes.eq_to(1)),
        ),
    ];
    let init_machine = ri.build();

    // Role 2: Reader
    let mut rr = RuleBuilder::new("once_lock_reader");
    let r_op = rr.input("op");
    let r_state = rr.state("state", 0);
    let r_writes = rr.state("init_writes", 0);
    let r_reads = rr.state("reads", 0);

    let r_read = rr.flag("read_value", all([r_op.eq_to(0), r_state.eq_to(2)]));
    rr.set_state(&r_state, r_state.clone());
    rr.set_state(&r_writes, r_writes.clone());
    rr.set_state(&r_reads, when(r_read, r_reads.clone() + 1, r_reads.clone()));

    let r_laws = vec![
        rr.law("valid_state", r_state.at_most(2)),
        rr.law(
            "no_reads_before_initialized",
            r_state.lt(2).implies(r_reads.eq_to(0)),
        ),
        rr.law(
            "initialized_means_one_write",
            r_state.eq_to(2).implies(r_writes.eq_to(1)),
        ),
    ];
    let reader_machine = rr.build();

    ConcurrentProtocolSpec {
        name: "once_lock_protocol".into(),
        roles: vec!["once_lock_initializer".into(), "once_lock_reader".into()],
        machine,
        laws,
        step_laws,
        role_machines: vec![
            ("once_lock_initializer".into(), init_machine, i_laws, Vec::new()),
            ("once_lock_reader".into(), reader_machine, r_laws, Vec::new()),
        ],
    }
}
