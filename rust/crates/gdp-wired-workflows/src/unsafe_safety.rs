//! Proof-Carrying `unsafe` Rust Boundaries (Tier 1) and Stage-1 Rust `unsafe` Safety
//! Obligation Extractor (Tier 2).
//!
//! ## Tier 1: Zero-Cost Proof-Carrying `unsafe` Primitives (built on `gdp-wired-gdp`)
//! - [`RingBuffer<T>`]: fixed-capacity ring buffer backed by [`ring_buffer_machine`] (kernel-verified
//!   wraparound invariants `len <= cap`, `head < cap`, `tail < cap`, `len == 0 => head == tail`,
//!   and the exact modular relation `head + len == tail || head + len == tail + cap`). Internal
//!   `unsafe` `get_unchecked` / `MaybeUninit::write` / `assume_init_read` are gated behind sealed,
//!   zero-sized `Proof<InBounds, ...>`, `Proof<HasSpace, ...>`, and `Proof<NonEmpty, ...>` tokens.
//! - [`CheckedSlice<'a, T>`]: exposes [`CheckedSlice::unsafe_get_unchecked`] taking a branded
//!   `Named<'s, &'a [T]>`, `Named<'i, usize>`, and sealed zero-sized
//!   `Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>` minted solely by a kernel-verified
//!   `Guard<SliceInBounds>` proving `flag::ok => idx < len`.
//! - [`InitSlot<T>`]: `Uninit -> Init -> Dropped` lifecycle state machine backed by
//!   [`init_slot_machine`] proving no double-init, no read-before-init, and no double-drop,
//!   gating `MaybeUninit<T>` reads/writes/drops behind zero-sized `Proof<SlotInitialized, ...>`.
//!
//! ## Tier 2: Stage-1 Rust `unsafe` Bounds / Overflow / Div-Zero Extractor (`syn 2`)
//! - [`extract_rust_safety_obligations`]: parses Rust source with `syn 2`, tracks local integer
//!   types/bounds, SSA reassignments, and branch/early-return path conditions, refuses unsupported
//!   constructs fail-closed (raw pointer derefs, `transmute`, `asm!`, FFI, aliasing pointers),
//!   and emits an exact `gdp_wired_ir::Goal` per safety site.
//! - [`check_rust_safety_with`] / [`check_rust_safety`]: verifies every extracted `Goal` and
//!   produces a [`SafetyReport`] with [`MiriReplayPlan`] helpers for broken counterexamples.

use crate::authz::{prove_machine_laws, prove_machine_steps, prove_qf_goal};
use gdp_wired_gdp::{
    Brand, Gate, Guard, Named, Proof, ProofVerifier, Unproven, define_proof, name, name2,
};
use gdp_wired_ir::{
    C, E, Env, Goal, Law, Machine, Request, RuleBuilder, StepLaw, Term, Verdict, all, not, when,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::mem::MaybeUninit;
use std::path::Path;
use std::process::Command;
use std::sync::OnceLock;
use syn::{
    BinOp, Block, Expr, ExprAssign, ExprBinary, ExprCall, ExprCast, ExprForLoop, ExprIf, ExprIndex,
    ExprLit, ExprMacro, ExprMethodCall, ExprPath, ExprRange, ExprUnary, FnArg, GenericArgument,
    ImplItem, Item, Lit, Pat, PathArguments, RangeLimits, Stmt, Type, UnOp,
};

// =================================================================================================
// Tier 1: Sealed Zero-Sized Proof Tags & Kernel-Verified Machines
// =================================================================================================

mod sealed_proofs {
    use super::*;

    define_proof!(
        /// Zero-sized witness that an index is strictly within buffer capacity (`idx < cap`).
        pub struct InBounds;
        /// Zero-sized witness that a ring buffer is non-empty (`len > 0`).
        pub struct NonEmpty;
        /// Zero-sized witness that a ring buffer has free capacity (`len < cap`).
        pub struct HasSpace;
        /// Zero-sized witness that a branded index is strictly within a branded slice's length.
        pub struct SliceInBounds;
        /// Zero-sized witness that an `InitSlot` is currently in the `Uninit` state.
        pub struct SlotUninit;
        /// Zero-sized witness that an `InitSlot` is currently in the `Init` state.
        pub struct SlotInitialized;
        /// Zero-sized witness authorizing transition from `Init` to `Dropped`.
        pub struct SlotDropped;
    );

    #[inline]
    pub(super) const fn in_bounds_prover() -> gdp_wired_gdp::Prover<InBounds> {
        InBounds::prover()
    }

    #[inline]
    pub(super) const fn non_empty_prover() -> gdp_wired_gdp::Prover<NonEmpty> {
        NonEmpty::prover()
    }

    #[inline]
    pub(super) const fn has_space_prover() -> gdp_wired_gdp::Prover<HasSpace> {
        HasSpace::prover()
    }

    #[inline]
    pub(super) const fn slice_in_bounds_prover() -> gdp_wired_gdp::Prover<SliceInBounds> {
        SliceInBounds::prover()
    }

    #[inline]
    pub(super) const fn slot_uninit_prover() -> gdp_wired_gdp::Prover<SlotUninit> {
        SlotUninit::prover()
    }

    #[inline]
    pub(super) const fn slot_initialized_prover() -> gdp_wired_gdp::Prover<SlotInitialized> {
        SlotInitialized::prover()
    }

    #[inline]
    pub(super) const fn slot_dropped_prover() -> gdp_wired_gdp::Prover<SlotDropped> {
        SlotDropped::prover()
    }
}

pub use sealed_proofs::{
    HasSpace, InBounds, NonEmpty, SliceInBounds, SlotDropped, SlotInitialized, SlotUninit,
};

const RING_OP_PUSH: u64 = 0;
const RING_OP_POP: u64 = 1;

const SLOT_PHASE_UNINIT: u64 = 0;
const SLOT_PHASE_INIT: u64 = 1;
const SLOT_PHASE_DROPPED: u64 = 2;

const SLOT_OP_INIT: u64 = 0;
const SLOT_OP_READ: u64 = 1;
const SLOT_OP_DROP: u64 = 2;

/// Cached kernel-checked verdicts for the fixed Tier-1 machines (proved once per process via
/// `gdp-wired-kernel::check_laws` / `check_step_laws`; `try_new_with_verifier` always calls the
/// caller's verifier fresh).
fn cached_ring_buffer_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws) = ring_buffer_machine();
        prove_machine_laws(&m, &laws)
    })
}

fn cached_ring_bounds_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws, _) = idx_bounds_machine("ring_slot_bounds", "cap");
        prove_machine_laws(&m, &laws)
    })
}

fn cached_non_empty_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws) = non_empty_guard_machine();
        prove_machine_laws(&m, &laws)
    })
}

fn cached_slice_bounds_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws, _) = slice_bounds_machine();
        prove_machine_laws(&m, &laws)
    })
}

fn cached_init_slot_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws, step_laws) = init_slot_machine();
        prove_machine_steps(&m, &laws, &step_laws)
    })
}

fn cached_slot_peek_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws) = slot_peek_guard_machine();
        prove_machine_laws(&m, &laws)
    })
}

/// Export the verified `RingBuffer` state machine and its inductive safety laws:
/// - `len <= cap`
/// - `head < cap` (under `pre: cap >= 1`)
/// - `tail < cap` (under `pre: cap >= 1`)
/// - `len == 0 => head == tail`
/// - `(head + len == tail) || (head + len == tail + cap)` (inductive modular invariant)
pub fn ring_buffer_machine() -> (Machine, Vec<Law>) {
    let mut rb = RuleBuilder::new("verified_ring_buffer");
    let cap = rb.param("cap");
    rb.pre(cap.at_least(1));

    let op = rb.input("op");
    rb.assume(op.at_most(1));

    let head = rb.state("head", 0);
    let tail = rb.state("tail", 0);
    let len = rb.state("len", 0);

    let can_push = rb.flag("can_push", op.eq_to(RING_OP_PUSH).and(len.lt(&cap)));
    let can_pop = rb.flag("can_pop", op.eq_to(RING_OP_POP).and(len.gt(0)));

    let next_tail = when((tail.clone() + 1).eq_to(&cap), 0u64, tail.clone() + 1);
    let next_head = when((head.clone() + 1).eq_to(&cap), 0u64, head.clone() + 1);

    rb.set_state(&tail, when(can_push.clone(), next_tail, tail.clone()));
    rb.set_state(&head, when(can_pop.clone(), next_head, head.clone()));
    rb.set_state(
        &len,
        when(
            can_push,
            len.clone() + 1,
            when(can_pop, len.clone() - 1, len.clone()),
        ),
    );

    let laws = vec![
        rb.law("len_le_cap", len.at_most(&cap)),
        rb.law("head_lt_cap", head.lt(&cap)),
        rb.law("tail_lt_cap", tail.lt(&cap)),
        rb.law("empty_means_head_eq_tail", len.eq_to(0).implies(head.eq_to(&tail))),
        rb.law(
            "ring_modular_relation",
            (head.clone() + len.clone())
                .eq_to(&tail)
                .or((head + len).eq_to(tail + cap)),
        ),
    ];

    (rb.build(), laws)
}

/// Stateless bounds-check machine for `idx < cap`, proving `flag::ok => idx < cap`.
fn idx_bounds_machine(name: &str, len_param: &str) -> (Machine, Vec<Law>, Vec<StepLaw>) {
    let mut rb = RuleBuilder::new(name);
    let len = rb.param(len_param);
    let idx = rb.input("idx");
    let ok_inv = rb.state("ok_inv", 1);
    let ok = rb.flag("ok", idx.lt(&len));
    rb.set_state(
        &ok_inv,
        when(
            ok.clone(),
            when(idx.lt(&len), ok_inv.clone(), 0u64),
            ok_inv.clone(),
        ),
    );
    let law = rb.law("flag_ok_implies_idx_lt_len", ok_inv.eq_to(1));
    let step_law = rb.step_law("flag_ok_implies_idx_lt_len_step", Some(ok), idx.lt(&len));
    (rb.build(), vec![law], vec![step_law])
}

/// Stateless non-empty check machine for `RingBuffer::peek`, proving `flag::ok => len > 0`.
fn non_empty_guard_machine() -> (Machine, Vec<Law>) {
    let mut rb = RuleBuilder::new("ring_non_empty_guard");
    let len = rb.input("len");
    let ok_inv = rb.state("ok_inv", 1);
    let ok = rb.flag("ok", len.gt(0));
    rb.set_state(
        &ok_inv,
        when(ok, when(len.gt(0), ok_inv.clone(), 0u64), ok_inv.clone()),
    );
    let law = rb.law("flag_ok_implies_len_gt_zero", ok_inv.eq_to(1));
    (rb.build(), vec![law])
}

/// Private proof-gated `unsafe` write into a `MaybeUninit<T>` ring slot.
///
/// Only callable inside this module with BOTH a kernel-verified `Proof<InBounds, ...>` AND a
/// kernel-verified `Proof<HasSpace, ...>`.
#[inline]
fn ring_write_slot_unchecked<'r, 'i, T>(
    buf: &mut [MaybeUninit<T>],
    idx: &Named<'i, usize>,
    value: T,
    _in_bounds: Proof<InBounds, (Brand<'r>, Brand<'i>)>,
    _has_space: Proof<HasSpace, Brand<'r>>,
) {
    let i = *idx.value();
    // SAFETY: `_in_bounds` was minted by a kernel-verified `Guard<InBounds>` proving
    // `i < cap == buf.len()`, and `_has_space` was minted by a kernel-verified `Gate<HasSpace>`
    // proving slot `i` (the current `tail`) is currently uninitialized.
    unsafe {
        buf.get_unchecked_mut(i).write(value);
    }
}

/// Private proof-gated `unsafe` move-read from an initialized `MaybeUninit<T>` ring slot.
#[inline]
fn ring_read_slot_unchecked<'r, 'i, T>(
    buf: &[MaybeUninit<T>],
    idx: &Named<'i, usize>,
    _in_bounds: Proof<InBounds, (Brand<'r>, Brand<'i>)>,
    _non_empty: Proof<NonEmpty, Brand<'r>>,
) -> T {
    let i = *idx.value();
    // SAFETY: `_in_bounds` certifies `i < cap == buf.len()`, and `_non_empty` was minted by a
    // kernel-verified `Gate<NonEmpty>` proving slot `i` (the current `head`) is initialized and
    // will immediately be logically uninitialized as `head` advances and `len` decrements.
    unsafe { buf.get_unchecked(i).assume_init_read() }
}

/// Private proof-gated `unsafe` shared borrow of an initialized `MaybeUninit<T>` ring slot.
#[inline]
fn ring_peek_slot_unchecked<'a, 'r, 'i, T>(
    buf: &'a [MaybeUninit<T>],
    idx: &Named<'i, usize>,
    _in_bounds: Proof<InBounds, (Brand<'r>, Brand<'i>)>,
    _non_empty: Proof<NonEmpty, Brand<'r>>,
) -> &'a T {
    let i = *idx.value();
    // SAFETY: `_in_bounds` certifies `i < buf.len()`, and `_non_empty` certifies `len > 0` so
    // the slot at `head` is initialized for the lifetime `'a` of the shared borrow.
    unsafe { buf.get_unchecked(i).assume_init_ref() }
}

/// Fixed-capacity ring buffer whose internal `unsafe` `MaybeUninit` / `get_unchecked` operations
/// are gated by kernel-verified `gdp-wired-gdp` [`Guard`] / [`Gate`] zero-sized [`Proof`] tokens.
///
/// Miri-clean: drops every remaining initialized element exactly once on [`Drop`] without ever
/// touching uninitialized slots.
pub struct RingBuffer<T> {
    buf: Box<[MaybeUninit<T>]>,
    cap: usize,
    head: usize,
    tail: usize,
    len: usize,
    bounds_guard: Guard<InBounds>,
    peek_guard: Guard<NonEmpty>,
    push_gate: Gate<HasSpace>,
    pop_gate: Gate<NonEmpty>,
}

impl<T> RingBuffer<T> {
    /// Construct a kernel-verified `RingBuffer<T>` with fixed `capacity >= 1`.
    ///
    /// # Panics
    /// Panics if `capacity == 0` (failing the `cap >= 1` precondition). Use [`RingBuffer::try_new`]
    /// for fallible construction.
    pub fn new(capacity: usize) -> Self {
        Self::try_new(capacity).expect("RingBuffer::new requires capacity >= 1")
    }

    /// Fallibly construct a kernel-verified `RingBuffer<T>`, proving all ring-buffer invariants
    /// through `gdp-wired-kernel::check_laws`.
    #[allow(clippy::result_large_err)]
    pub fn try_new(capacity: usize) -> Result<Self, Unproven> {
        let params = Env::from([("cap".to_string(), capacity as u64)]);
        let (ring_m, ring_laws) = ring_buffer_machine();
        let ring_v = cached_ring_buffer_verdict().clone();

        let push_gate = Gate::from_verified(
            sealed_proofs::has_space_prover(),
            ring_m.clone(),
            "can_push",
            params.clone(),
            ring_laws.clone(),
            Vec::new(),
            None,
            ring_v.clone(),
        )?;
        let pop_gate = Gate::from_verified(
            sealed_proofs::non_empty_prover(),
            ring_m,
            "can_pop",
            params.clone(),
            ring_laws,
            Vec::new(),
            None,
            ring_v,
        )?;

        let (bounds_m, bounds_laws, _) = idx_bounds_machine("ring_slot_bounds", "cap");
        let bounds_guard = Guard::from_verified(
            sealed_proofs::in_bounds_prover(),
            bounds_m,
            "ok",
            params,
            bounds_laws,
            cached_ring_bounds_verdict().clone(),
        )?;

        let (ne_m, ne_laws) = non_empty_guard_machine();
        let peek_guard = Guard::from_verified(
            sealed_proofs::non_empty_prover(),
            ne_m,
            "ok",
            Env::new(),
            ne_laws,
            cached_non_empty_verdict().clone(),
        )?;

        let mut vec = Vec::with_capacity(capacity);
        vec.resize_with(capacity, MaybeUninit::uninit);

        Ok(Self {
            buf: vec.into_boxed_slice(),
            cap: capacity,
            head: 0,
            tail: 0,
            len: 0,
            bounds_guard,
            peek_guard,
            push_gate,
            pop_gate,
        })
    }

    /// Construct a `RingBuffer<T>` verified by a caller-supplied [`ProofVerifier`].
    #[allow(clippy::result_large_err)]
    pub fn try_new_with_verifier<V: ProofVerifier + ?Sized>(
        capacity: usize,
        verifier: &V,
    ) -> Result<Self, Unproven> {
        let params = Env::from([("cap".to_string(), capacity as u64)]);
        let (ring_m, ring_laws) = ring_buffer_machine();

        let push_gate = Gate::with_verifier(
            sealed_proofs::has_space_prover(),
            ring_m.clone(),
            "can_push",
            params.clone(),
            ring_laws.clone(),
            Vec::new(),
            None,
            verifier,
        )?;
        let pop_gate = Gate::with_verifier(
            sealed_proofs::non_empty_prover(),
            ring_m,
            "can_pop",
            params.clone(),
            ring_laws,
            Vec::new(),
            None,
            verifier,
        )?;

        let (bounds_m, bounds_laws, _) = idx_bounds_machine("ring_slot_bounds", "cap");
        let bounds_guard = Guard::with_verifier(
            sealed_proofs::in_bounds_prover(),
            bounds_m,
            "ok",
            params,
            bounds_laws,
            verifier,
        )?;

        let (ne_m, ne_laws) = non_empty_guard_machine();
        let peek_guard = Guard::with_verifier(
            sealed_proofs::non_empty_prover(),
            ne_m,
            "ok",
            Env::new(),
            ne_laws,
            verifier,
        )?;

        let mut vec = Vec::with_capacity(capacity);
        vec.resize_with(capacity, MaybeUninit::uninit);

        Ok(Self {
            buf: vec.into_boxed_slice(),
            cap: capacity,
            head: 0,
            tail: 0,
            len: 0,
            bounds_guard,
            peek_guard,
            push_gate,
            pop_gate,
        })
    }

    /// Push `value` onto the back of the ring buffer, returning `Err(value)` if full.
    pub fn push(&mut self, value: T) -> Result<(), T> {
        let write_idx = self.tail;
        let push_req = Request::from_scalars([("op", RING_OP_PUSH)]);
        let bounds_req = Request::from_scalars([("idx", write_idx as u64)]);

        let mut value_slot = Some(value);
        let pushed = name2((), write_idx, |ring_n, idx_n| {
            let Some(has_space) = self.push_gate.request(&push_req, ring_n.brand()) else {
                return false;
            };
            // Keep `pop_gate` in exact lockstep with `push_gate`.
            let _ = self.pop_gate.step(&push_req);
            let in_bounds = self
                .bounds_guard
                .mint(&bounds_req, (ring_n.brand(), idx_n.brand()))
                .expect("kernel invariant guarantees tail < cap");
            let val = value_slot.take().expect("value present");
            ring_write_slot_unchecked(&mut self.buf, &idx_n, val, in_bounds, has_space);
            true
        });

        if pushed {
            self.head = self.push_gate.values()["head"] as usize;
            self.tail = self.push_gate.values()["tail"] as usize;
            self.len = self.push_gate.values()["len"] as usize;
            Ok(())
        } else {
            Err(value_slot.expect("unconsumed value returned on full ring"))
        }
    }

    /// Pop the front element from the ring buffer, returning `None` if empty.
    pub fn pop(&mut self) -> Option<T> {
        let read_idx = self.head;
        let pop_req = Request::from_scalars([("op", RING_OP_POP)]);
        let bounds_req = Request::from_scalars([("idx", read_idx as u64)]);

        let out = name2((), read_idx, |ring_n, idx_n| {
            let non_empty = self.pop_gate.request(&pop_req, ring_n.brand())?;
            // Keep `push_gate` in exact lockstep with `pop_gate`.
            let _ = self.push_gate.step(&pop_req);
            let in_bounds = self
                .bounds_guard
                .mint(&bounds_req, (ring_n.brand(), idx_n.brand()))
                .expect("kernel invariant guarantees head < cap");
            Some(ring_read_slot_unchecked(
                &self.buf, &idx_n, in_bounds, non_empty,
            ))
        });

        if out.is_some() {
            self.head = self.pop_gate.values()["head"] as usize;
            self.tail = self.pop_gate.values()["tail"] as usize;
            self.len = self.pop_gate.values()["len"] as usize;
        }
        out
    }

    /// Borrow the front element without removing it, returning `None` if empty.
    pub fn peek(&self) -> Option<&T> {
        let read_idx = self.head;
        let ne_req = Request::from_scalars([("len", self.len as u64)]);
        let bounds_req = Request::from_scalars([("idx", read_idx as u64)]);
        name2((), read_idx, |ring_n, idx_n| {
            let non_empty = self.peek_guard.mint(&ne_req, ring_n.brand())?;
            let in_bounds = self
                .bounds_guard
                .mint(&bounds_req, (ring_n.brand(), idx_n.brand()))?;
            Some(ring_peek_slot_unchecked(
                &self.buf, &idx_n, in_bounds, non_empty,
            ))
        })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.cap
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.len == self.cap
    }
}

impl<T> Drop for RingBuffer<T> {
    fn drop(&mut self) {
        // Drain every live element through `pop()` so every initialized `T` is dropped
        // exactly once and uninitialized slots are never read or dropped.
        while self.pop().is_some() {}
    }
}

// --- Verified CheckedSlice<'a, T> ----------------------------------------------------------------

/// Export the slice-bounds guard machine (`idx < len`) proving `flag::ok => idx < len`.
pub fn slice_bounds_machine() -> (Machine, Vec<Law>, Vec<StepLaw>) {
    idx_bounds_machine("checked_slice_bounds", "len")
}

/// Slice wrapper backed by a kernel-verified `Guard<SliceInBounds>` minting zero-sized
/// `Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>` tokens for zero-check `unsafe_get_unchecked`.
pub struct CheckedSlice<'a, T> {
    slice: &'a [T],
    guard: Guard<SliceInBounds>,
}

impl<'a, T> CheckedSlice<'a, T> {
    /// Wrap `slice` with a kernel-verified `Guard<SliceInBounds>` pinned to `slice.len()`.
    pub fn new(slice: &'a [T]) -> Self {
        let (m, laws, _) = slice_bounds_machine();
        let params = Env::from([("len".to_string(), slice.len() as u64)]);
        let guard = Guard::from_verified(
            sealed_proofs::slice_in_bounds_prover(),
            m,
            "ok",
            params,
            laws,
            cached_slice_bounds_verdict().clone(),
        )
        .expect("slice bounds machine must verify cleanly");
        Self { slice, guard }
    }

    /// Construct a `CheckedSlice` using a custom [`ProofVerifier`].
    #[allow(clippy::result_large_err)]
    pub fn try_new_with_verifier<V: ProofVerifier + ?Sized>(
        slice: &'a [T],
        verifier: &V,
    ) -> Result<Self, Unproven> {
        let (m, laws, _) = slice_bounds_machine();
        let params = Env::from([("len".to_string(), slice.len() as u64)]);
        let guard = Guard::with_verifier(
            sealed_proofs::slice_in_bounds_prover(),
            m,
            "ok",
            params,
            laws,
            verifier,
        )?;
        Ok(Self { slice, guard })
    }

    #[inline]
    pub fn as_slice(&self) -> &'a [T] {
        self.slice
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.slice.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.slice.is_empty()
    }

    #[inline]
    pub fn guard(&self) -> &Guard<SliceInBounds> {
        &self.guard
    }

    /// Mint a zero-sized `Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>` iff `slice` matches this
    /// guard's verified length AND the kernel-verified `Guard` proves `idx < len`.
    pub fn check<'i, 's>(
        &self,
        slice: &Named<'s, &'a [T]>,
        idx: &Named<'i, usize>,
    ) -> Option<Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>> {
        // Soundness check: prevent applying a guard for a longer slice to a shorter branded slice.
        if slice.value().len() != self.slice.len() {
            return None;
        }
        let req = Request::from_scalars([("idx", *idx.value() as u64)]);
        self.guard.mint(&req, (idx.brand(), slice.brand()))
    }

    /// Safe ergonomic element access routed through `name2` + `check` + `unsafe_get_unchecked`.
    pub fn get(&self, idx: usize) -> Option<&'a T> {
        name2(self.slice, idx, |slice_n, idx_n| {
            let proof = self.check(&slice_n, &idx_n)?;
            Some(Self::unsafe_get_unchecked(slice_n, idx_n, proof))
        })
    }

    /// Zero-overhead unchecked slice indexing discharged at compile time by a sealed zero-sized
    /// `Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>` token.
    #[inline]
    pub fn unsafe_get_unchecked<'i, 's>(
        slice: Named<'s, &'a [T]>,
        idx: Named<'i, usize>,
        _proof: Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>,
    ) -> &'a T {
        let s: &'a [T] = slice.into_inner();
        let i: usize = idx.into_inner();
        // SAFETY: `_proof` is unforgeable outside this module and is minted exclusively by
        // `CheckedSlice::check` after confirming `s.len() == self.guard.params()["len"]` and
        // evaluating the kernel-verified `Guard<SliceInBounds>` (`flag::ok => i < len`).
        unsafe { s.get_unchecked(i) }
    }
}

// --- Verified InitSlot<T> (Uninit -> Init -> Dropped Lifecycle) ----------------------------------

/// Lifecycle phase of an [`InitSlot<T>`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SlotPhase {
    Uninit,
    Init,
    Dropped,
}

/// Export the `InitSlot<T>` lifecycle state machine (`Uninit -> Init -> Dropped`) together with
/// its invariant `Law`s and `StepLaw`s proving:
/// - no double initialization (`inits <= 1`),
/// - no read before initialization (`inits == 0 => reads == 0`, `bad_read == 0`, `do_read => phase == 1`),
/// - no double drop (`drops <= 1`, `drops <= inits`, `do_drop => phase == 1`),
/// - `Dropped` is terminal (`phase == 2 => !do_init && !do_read && !do_drop`).
pub fn init_slot_machine() -> (Machine, Vec<Law>, Vec<StepLaw>) {
    let mut rb = RuleBuilder::new("init_slot_lifecycle");
    let op = rb.input("op");
    rb.assume(op.at_most(SLOT_OP_DROP));

    let phase = rb.state("phase", SLOT_PHASE_UNINIT);
    let inits = rb.state("inits", 0);
    let drops = rb.state("drops", 0);
    let reads = rb.state("reads", 0);
    let bad_read = rb.state("bad_read", 0);

    let do_init = rb.flag(
        "do_init",
        op.eq_to(SLOT_OP_INIT).and(phase.eq_to(SLOT_PHASE_UNINIT)),
    );
    let do_read = rb.flag(
        "do_read",
        op.eq_to(SLOT_OP_READ).and(phase.eq_to(SLOT_PHASE_INIT)),
    );
    let do_drop = rb.flag(
        "do_drop",
        op.eq_to(SLOT_OP_DROP).and(phase.eq_to(SLOT_PHASE_INIT)),
    );

    rb.set_state(
        &phase,
        when(
            do_init.clone(),
            SLOT_PHASE_INIT,
            when(do_drop.clone(), SLOT_PHASE_DROPPED, phase.clone()),
        ),
    );
    rb.set_state(&inits, when(do_init.clone(), inits.clone() + 1, inits.clone()));
    rb.set_state(&drops, when(do_drop.clone(), drops.clone() + 1, drops.clone()));
    rb.set_state(&reads, when(do_read.clone(), reads.clone() + 1, reads.clone()));
    rb.set_state(
        &bad_read,
        when(
            do_read.clone().and(phase.ne_to(SLOT_PHASE_INIT)),
            1u64,
            bad_read.clone(),
        ),
    );

    let phase_matches_counts = all([
        phase
            .eq_to(SLOT_PHASE_UNINIT)
            .implies(inits.eq_to(0).and(drops.eq_to(0))),
        phase
            .eq_to(SLOT_PHASE_INIT)
            .implies(inits.eq_to(1).and(drops.eq_to(0))),
        phase
            .eq_to(SLOT_PHASE_DROPPED)
            .implies(inits.eq_to(1).and(drops.eq_to(1))),
    ]);

    let laws = vec![
        rb.law("valid_phase", phase.at_most(SLOT_PHASE_DROPPED)),
        rb.law("no_double_init", inits.at_most(1)),
        rb.law("no_double_drop", drops.at_most(1)),
        rb.law("drop_requires_init", drops.at_most(&inits)),
        rb.law("phase_matches_counts", phase_matches_counts),
        rb.law("no_read_before_init", inits.eq_to(0).implies(reads.eq_to(0))),
        rb.law("no_bad_read", bad_read.eq_to(0)),
    ];

    let phase_prime = Term::var("phase'");
    let step_laws = vec![
        rb.step_law(
            "init_only_from_uninit",
            Some(do_init.clone()),
            phase
                .eq_to(SLOT_PHASE_UNINIT)
                .and(phase_prime.eq_to(SLOT_PHASE_INIT)),
        ),
        rb.step_law(
            "read_only_when_init",
            Some(do_read.clone()),
            phase
                .eq_to(SLOT_PHASE_INIT)
                .and(phase_prime.eq_to(SLOT_PHASE_INIT)),
        ),
        rb.step_law(
            "drop_only_when_init",
            Some(do_drop.clone()),
            phase
                .eq_to(SLOT_PHASE_INIT)
                .and(phase_prime.eq_to(SLOT_PHASE_DROPPED)),
        ),
        rb.step_law(
            "dropped_is_terminal",
            Some(phase.eq_to(SLOT_PHASE_DROPPED)),
            all([
                not(do_init),
                not(do_read),
                not(do_drop),
                phase_prime.eq_to(SLOT_PHASE_DROPPED),
            ]),
        ),
    ];

    (rb.build(), laws, step_laws)
}

fn slot_peek_guard_machine() -> (Machine, Vec<Law>) {
    let mut rb = RuleBuilder::new("init_slot_peek_guard");
    let phase = rb.input("phase");
    let ok_inv = rb.state("ok_inv", 1);
    let ok = rb.flag("ok", phase.eq_to(SLOT_PHASE_INIT));
    rb.set_state(
        &ok_inv,
        when(
            ok,
            when(phase.eq_to(SLOT_PHASE_INIT), ok_inv.clone(), 0u64),
            ok_inv.clone(),
        ),
    );
    let law = rb.law("flag_ok_implies_phase_init", ok_inv.eq_to(1));
    (rb.build(), vec![law])
}

#[inline]
fn slot_write_unchecked<'s, T>(
    slot: &mut MaybeUninit<T>,
    value: T,
    _uninit: Proof<SlotUninit, Brand<'s>>,
) {
    slot.write(value);
}

#[inline]
fn slot_read_ref_unchecked<'a, 's, T>(
    slot: &'a MaybeUninit<T>,
    _init: Proof<SlotInitialized, Brand<'s>>,
) -> &'a T {
    // SAFETY: `_init` is minted exclusively when the kernel-verified lifecycle machine is in
    // `SLOT_PHASE_INIT`, guaranteeing `slot` holds an initialized `T`.
    unsafe { slot.assume_init_ref() }
}

#[inline]
fn slot_take_unchecked<'s, T>(
    slot: &mut MaybeUninit<T>,
    _drop_auth: Proof<SlotDropped, Brand<'s>>,
) -> T {
    // SAFETY: `_drop_auth` is minted exclusively on the one-time `Init -> Dropped` transition,
    // guaranteeing `slot` was initialized and will never be read or dropped again.
    unsafe { slot.assume_init_read() }
}

#[inline]
fn slot_drop_unchecked<'s, T>(
    slot: &mut MaybeUninit<T>,
    _drop_auth: Proof<SlotDropped, Brand<'s>>,
) {
    // SAFETY: `_drop_auth` is minted exclusively on the one-time `Init -> Dropped` transition,
    // guaranteeing `slot` was initialized and will never be dropped twice.
    unsafe { slot.assume_init_drop() }
}

/// Proof-carrying `MaybeUninit<T>` slot enforcing the `Uninit -> Init -> Dropped` lifecycle
/// through a kernel-verified [`init_slot_machine`] and zero-sized `Proof<SlotInitialized, ...>`.
pub struct InitSlot<T> {
    slot: MaybeUninit<T>,
    init_gate: Gate<SlotUninit>,
    read_gate: Gate<SlotInitialized>,
    drop_gate: Gate<SlotDropped>,
    peek_guard: Guard<SlotInitialized>,
}

impl<T> Default for InitSlot<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> InitSlot<T> {
    /// Create a fresh uninitialized `InitSlot<T>`, proving all lifecycle laws and step laws
    /// via `gdp-wired-kernel::check_step_laws`.
    pub fn new() -> Self {
        let (m, laws, step_laws) = init_slot_machine();
        let slot_v = cached_init_slot_verdict().clone();
        let init_gate = Gate::from_verified(
            sealed_proofs::slot_uninit_prover(),
            m.clone(),
            "do_init",
            Env::new(),
            laws.clone(),
            step_laws.clone(),
            None,
            slot_v.clone(),
        )
        .expect("init_slot_machine must verify cleanly");
        let read_gate = Gate::from_verified(
            sealed_proofs::slot_initialized_prover(),
            m.clone(),
            "do_read",
            Env::new(),
            laws.clone(),
            step_laws.clone(),
            None,
            slot_v.clone(),
        )
        .expect("init_slot_machine must verify cleanly");
        let drop_gate = Gate::from_verified(
            sealed_proofs::slot_dropped_prover(),
            m,
            "do_drop",
            Env::new(),
            laws,
            step_laws,
            None,
            slot_v,
        )
        .expect("init_slot_machine must verify cleanly");
        let (pm, plaws) = slot_peek_guard_machine();
        let peek_guard = Guard::from_verified(
            sealed_proofs::slot_initialized_prover(),
            pm,
            "ok",
            Env::new(),
            plaws,
            cached_slot_peek_verdict().clone(),
        )
        .expect("init_slot peek guard must verify cleanly");

        Self {
            slot: MaybeUninit::uninit(),
            init_gate,
            read_gate,
            drop_gate,
            peek_guard,
        }
    }

    /// Create an `InitSlot<T>` verified by a custom [`ProofVerifier`].
    #[allow(clippy::result_large_err)]
    pub fn try_new_with_verifier<V: ProofVerifier + ?Sized>(
        verifier: &V,
    ) -> Result<Self, Unproven> {
        let (m, laws, step_laws) = init_slot_machine();
        let init_gate = Gate::with_verifier(
            sealed_proofs::slot_uninit_prover(),
            m.clone(),
            "do_init",
            Env::new(),
            laws.clone(),
            step_laws.clone(),
            None,
            verifier,
        )?;
        let read_gate = Gate::with_verifier(
            sealed_proofs::slot_initialized_prover(),
            m.clone(),
            "do_read",
            Env::new(),
            laws.clone(),
            step_laws.clone(),
            None,
            verifier,
        )?;
        let drop_gate = Gate::with_verifier(
            sealed_proofs::slot_dropped_prover(),
            m,
            "do_drop",
            Env::new(),
            laws,
            step_laws,
            None,
            verifier,
        )?;
        let (pm, plaws) = slot_peek_guard_machine();
        let peek_guard = Guard::with_verifier(
            sealed_proofs::slot_initialized_prover(),
            pm,
            "ok",
            Env::new(),
            plaws,
            verifier,
        )?;

        Ok(Self {
            slot: MaybeUninit::uninit(),
            init_gate,
            read_gate,
            drop_gate,
            peek_guard,
        })
    }

    /// Current lifecycle phase (`Uninit`, `Init`, or `Dropped`).
    pub fn phase(&self) -> SlotPhase {
        match self.init_gate.values().get("phase").copied().unwrap_or(0) {
            SLOT_PHASE_UNINIT => SlotPhase::Uninit,
            SLOT_PHASE_INIT => SlotPhase::Init,
            _ => SlotPhase::Dropped,
        }
    }

    #[inline]
    pub fn is_init(&self) -> bool {
        self.phase() == SlotPhase::Init
    }

    /// Transition `Uninit -> Init` by writing `value`. Refuses double-init or post-drop init,
    /// returning `Err(value)` without leaking.
    pub fn init(&mut self, value: T) -> Result<(), T> {
        let req = Request::from_scalars([("op", SLOT_OP_INIT)]);
        let mut val_opt = Some(value);
        let ok = name((), |slot_n| {
            let Some(uninit_proof) = self.init_gate.request(&req, slot_n.brand()) else {
                return false;
            };
            let _ = self.read_gate.step(&req);
            let _ = self.drop_gate.step(&req);
            slot_write_unchecked(
                &mut self.slot,
                val_opt.take().expect("value present"),
                uninit_proof,
            );
            true
        });
        if ok {
            Ok(())
        } else {
            Err(val_opt.expect("unconsumed value returned"))
        }
    }

    /// Borrow `&T` through the stateful `Gate<SlotInitialized>` (recording a verified read).
    /// Returns `None` if `Uninit` or `Dropped`.
    pub fn get(&mut self) -> Option<&T> {
        let req = Request::from_scalars([("op", SLOT_OP_READ)]);
        let init_gate = &mut self.init_gate;
        let read_gate = &mut self.read_gate;
        let drop_gate = &mut self.drop_gate;
        let slot = &self.slot;
        name((), |slot_n| {
            let proof = read_gate.request(&req, slot_n.brand())?;
            let _ = init_gate.step(&req);
            let _ = drop_gate.step(&req);
            Some(slot_read_ref_unchecked(slot, proof))
        })
    }

    /// Borrow `&T` immutably via the stateless `Guard<SlotInitialized>`, returning `None` unless `Init`.
    pub fn peek(&self) -> Option<&T> {
        let phase_v = self.init_gate.values().get("phase").copied().unwrap_or(0);
        let req = Request::from_scalars([("phase", phase_v)]);
        name((), |slot_n| {
            let proof = self.peek_guard.mint(&req, slot_n.brand())?;
            Some(slot_read_ref_unchecked(&self.slot, proof))
        })
    }

    /// Run a closure with both `&T` and a zero-sized `Proof<SlotInitialized, Brand<'s>>` witness.
    pub fn with_proof<R>(
        &mut self,
        f: impl for<'s> FnOnce(&T, Proof<SlotInitialized, Brand<'s>>) -> R,
    ) -> Option<R> {
        let req = Request::from_scalars([("op", SLOT_OP_READ)]);
        let init_gate = &mut self.init_gate;
        let read_gate = &mut self.read_gate;
        let drop_gate = &mut self.drop_gate;
        let slot = &self.slot;
        name((), |slot_n| {
            let proof = read_gate.request(&req, slot_n.brand())?;
            let _ = init_gate.step(&req);
            let _ = drop_gate.step(&req);
            let val = slot_read_ref_unchecked(slot, proof);
            Some(f(val, proof))
        })
    }

    /// Move `T` out of the slot (`Init -> Dropped`), returning `None` if `Uninit` or already `Dropped`.
    pub fn take(&mut self) -> Option<T> {
        let req = Request::from_scalars([("op", SLOT_OP_DROP)]);
        name((), |slot_n| {
            let drop_proof = self.drop_gate.request(&req, slot_n.brand())?;
            let _ = self.init_gate.step(&req);
            let _ = self.read_gate.step(&req);
            Some(slot_take_unchecked(&mut self.slot, drop_proof))
        })
    }

    /// Drop the stored `T` in place (`Init -> Dropped`). Returns `true` iff a value was dropped;
    /// safely returns `false` on `Uninit` or double-drop attempts.
    pub fn drop_in_place(&mut self) -> bool {
        let req = Request::from_scalars([("op", SLOT_OP_DROP)]);
        name((), |slot_n| {
            let Some(drop_proof) = self.drop_gate.request(&req, slot_n.brand()) else {
                return false;
            };
            let _ = self.init_gate.step(&req);
            let _ = self.read_gate.step(&req);
            slot_drop_unchecked(&mut self.slot, drop_proof);
            true
        })
    }
}

impl<T> Drop for InitSlot<T> {
    fn drop(&mut self) {
        let _ = self.drop_in_place();
    }
}

// =================================================================================================
// Tier 2: Stage-1 Rust `unsafe` Bounds / Overflow / Div-Zero Obligation Extractor (`syn 2`)
// =================================================================================================

/// Conservative safe upper bound for 64-bit unsigned overflow obligations (`2^50 < SAFE_MAX`).
const CONSERVATIVE_U64_MAX: u64 = 1u64 << 50;
/// Conservative offset bias for 64-bit signed overflow obligations (`2^48`; `3*bias < SAFE_MAX`).
const CONSERVATIVE_I64_BIAS: u64 = 1u64 << 48;

/// Category of an extracted Rust safety obligation site.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SafetySiteKind {
    UncheckedIndex,
    SliceGetUnchecked,
    UncheckedArithmetic { op: String },
    DivOrRemByZero,
    UnreachableUnchecked,
    SignedOverflow { op: String, width: u8 },
}

/// A single extracted safety obligation site with its exact `gdp_wired_ir::Goal`.
///
/// Refuting `obligation_goal` in `gdp-wired-kernel` proves the fault is **unreachable** under
/// all inputs satisfying the tracked type domains and branch path conditions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SafetySite {
    pub id: String,
    pub kind: SafetySiteKind,
    pub function: String,
    pub span_line: usize,
    pub obligation_goal: Goal,
    pub description: String,
}

/// Complete Stage-1 extraction result for a Rust source file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SafetyExtraction {
    pub functions_analyzed: Vec<String>,
    pub sites: Vec<SafetySite>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
}

/// Verification outcome for a single [`SafetySite`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SiteStatus {
    Proven,
    Broken,
    Unproven,
    Refused,
}

/// Actionable Miri replay plan generated for any `Broken` safety site.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MiriReplayPlan {
    pub site_id: String,
    pub function: String,
    pub command: Vec<String>,
    pub counterexample: BTreeMap<String, i64>,
    pub harness_source: String,
}

/// Outcome of optionally executing a [`MiriReplayPlan`] via `cargo miri`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MiriReplayOutcome {
    pub available: bool,
    pub executed: bool,
    pub detected_ub: bool,
    pub exit_code: Option<i32>,
    pub stderr: String,
}

impl MiriReplayPlan {
    /// Construct a `MiriReplayPlan` for a broken [`SafetySite`] and its counterexample witness.
    pub fn build_for_site(site: &SafetySite, witness: &BTreeMap<String, i64>) -> Self {
        let test_name = format!(
            "miri_replay_{}",
            site.id
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                .collect::<String>()
        );
        let mut assignments = String::new();
        for (k, v) in witness {
            assignments.push_str(&format!("    // witness: {k} = {v}\n"));
        }
        let harness_source = format!(
            "#[test]\nfn {test_name}() {{\n{assignments}    // Invoke `{}` with the counterexample values above under `cargo +nightly miri test`.\n}}\n",
            site.function
        );
        Self {
            site_id: site.id.clone(),
            function: site.function.clone(),
            command: vec![
                "cargo".into(),
                "+nightly".into(),
                "miri".into(),
                "test".into(),
                "--".into(),
                test_name,
            ],
            counterexample: witness.clone(),
            harness_source,
        }
    }

    /// Check whether `cargo miri` is installed and runnable in the current environment.
    pub fn is_miri_available() -> bool {
        Command::new("cargo")
            .args(["miri", "--version"])
            .output()
            .is_ok_and(|out| out.status.success())
    }

    /// Invoke `cargo miri` if available in the environment; returns `available: false` cleanly
    /// when Miri is absent rather than failing.
    pub fn run_if_available(&self, manifest_dir: Option<&Path>) -> MiriReplayOutcome {
        if !Self::is_miri_available() {
            return MiriReplayOutcome {
                available: false,
                executed: false,
                detected_ub: false,
                exit_code: None,
                stderr: "cargo miri is not installed in this environment".into(),
            };
        }
        let mut cmd = Command::new(&self.command[0]);
        cmd.args(&self.command[1..]);
        if let Some(dir) = manifest_dir {
            cmd.current_dir(dir);
        }
        match cmd.output() {
            Ok(out) => {
                let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                let detected_ub = !out.status.success()
                    && (stderr.contains("Undefined Behavior") || stderr.contains("error: "));
                MiriReplayOutcome {
                    available: true,
                    executed: true,
                    detected_ub,
                    exit_code: out.status.code(),
                    stderr,
                }
            }
            Err(err) => MiriReplayOutcome {
                available: true,
                executed: false,
                detected_ub: false,
                exit_code: None,
                stderr: err.to_string(),
            },
        }
    }
}

/// Per-site result in a [`SafetyReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SiteCheckResult {
    pub site: SafetySite,
    pub status: SiteStatus,
    pub verdict: Option<Verdict>,
    pub miri_plan: Option<MiriReplayPlan>,
}

/// Aggregate safety verification report returned by [`check_rust_safety_with`] / [`check_rust_safety`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SafetyReport {
    pub functions_analyzed: Vec<String>,
    pub results: Vec<SiteCheckResult>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
    pub all_proven: bool,
}

/// Explicit Stage-1 scope assumptions attached verbatim to every [`SafetyExtraction`] and
/// [`SafetyReport`] (mirroring `core/c/safety.ts`'s premise discipline).
pub fn stage1_rust_assumptions() -> Vec<String> {
    vec![
        "Integer & width model (assumption): Analyzed functions use Rust primitive integers (u8/u16/u32/u64/usize, i8/i16/i32/i64/isize) and slices/fixed arrays (&[T], &mut [T], [T; N]). Unsigned widths up to 32 bits and signed widths up to 32 bits are modeled with exact bounds (offset-shifted naturals for signed types); 64-bit overflow sites use conservative safe-integer limits (2^50 unsigned, +/-2^48 signed) within the kernel's exact integer domain (<= 2^53 - 1).".into(),
        "Borrowing, aliasing & sequentiality (assumption): Safe slice/array references satisfy Rust's borrow-checker validity, alignment, and non-aliasing guarantees, executing sequentially with no concurrent or interior-mutable (UnsafeCell) modification of tracked indices or slice lengths.".into(),
        "Closed-world Stage-1 AST scope & fail-closed refusals (checked): Extraction operates on parsed Rust AST items within the supplied source without cross-crate type inference or macro expansion. Unsupported unsafe or memory-manipulating constructs (raw pointer parameters/casts/derefs, ptr::read/write/offset/copy, transmute/transmute_copy, asm!/global_asm!, extern FFI blocks/calls, unions, mutable statics, from_raw_parts/set_len/assume_init, and unbounded loops containing unsafe blocks) are explicitly refused in `refusals` rather than approximated.".into(),
        "First-fault obligation & Miri replay scope: Each SafetySite emits a gdp_wired_ir::Goal asserting domain bounds, tracked SSA bindings, active branch/assert path conditions, and the fault condition. Kernel refutation proves the fault unreachable under the stated premises; satisfiable goals report Broken with a concrete witness and MiriReplayPlan.".into(),
    ]
}

// --- Internal AST Extractor State & Type Representation ------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct IntType {
    signed: bool,
    width: u8,
}

impl IntType {
    fn from_ident(name: &str) -> Option<Self> {
        match name {
            "u8" => Some(Self { signed: false, width: 8 }),
            "u16" => Some(Self { signed: false, width: 16 }),
            "u32" => Some(Self { signed: false, width: 32 }),
            "u64" | "usize" => Some(Self { signed: false, width: 64 }),
            "i8" => Some(Self { signed: true, width: 8 }),
            "i16" => Some(Self { signed: true, width: 16 }),
            "i32" => Some(Self { signed: true, width: 32 }),
            "i64" | "isize" => Some(Self { signed: true, width: 64 }),
            _ => None,
        }
    }

    fn unsigned_max(self) -> u64 {
        debug_assert!(!self.signed);
        match self.width {
            8 => u8::MAX as u64,
            16 => u16::MAX as u64,
            32 => u32::MAX as u64,
            _ => CONSERVATIVE_U64_MAX,
        }
    }

    fn signed_bias(self) -> u64 {
        debug_assert!(self.signed);
        match self.width {
            8 => 1u64 << 7,
            16 => 1u64 << 15,
            32 => 1u64 << 31,
            _ => CONSERVATIVE_I64_BIAS,
        }
    }

    /// Upper bound for the encoded natural variable (`0..=max_encoded`).
    fn encoded_upper_bound(self) -> Option<u64> {
        if self.signed {
            Some(self.signed_bias() * 2 - 1)
        } else if self.width <= 32 {
            Some(self.unsigned_max())
        } else {
            None
        }
    }
}

#[derive(Clone, Debug)]
enum VarKind {
    Int { ir_name: String, ty: IntType },
    Slice { len_var: String, fixed_len: Option<u64> },
    Bool { ir_name: String },
    RawPtr,
}

#[derive(Clone, Debug)]
struct SymVal {
    expr: E,
    ty: Option<IntType>,
    /// For signed expressions, whether `expr` is already offset by `ty.signed_bias()`.
    biased: bool,
}

impl SymVal {
    fn unsigned(expr: E, ty: Option<IntType>) -> Self {
        Self {
            expr,
            ty,
            biased: false,
        }
    }

    fn signed_biased(expr: E, ty: IntType) -> Self {
        Self {
            expr,
            ty: Some(ty),
            biased: true,
        }
    }
}

struct LineLocator<'a> {
    lines: Vec<&'a str>,
    cursor: usize,
}

impl<'a> LineLocator<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            lines: source.lines().collect(),
            cursor: 0,
        }
    }

    fn find_fn_line(&mut self, fn_ident: &str) -> usize {
        let needle = format!("fn {fn_ident}");
        for (idx, line) in self.lines.iter().enumerate().skip(self.cursor) {
            if line.contains(&needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        for (idx, line) in self.lines.iter().enumerate() {
            if line.contains(&needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        1
    }

    fn find_next(&mut self, needle: &str, fallback_line: usize) -> usize {
        for (idx, line) in self.lines.iter().enumerate().skip(self.cursor) {
            if line.contains(needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        fallback_line
    }
}

struct FnAnalyzer<'a, 'b> {
    fn_name: String,
    fn_line: usize,
    locator: &'a mut LineLocator<'b>,
    vars: BTreeMap<String, VarKind>,
    ssa_counters: BTreeMap<String, usize>,
    domain_hyps: Vec<C>,
    path_hyps: Vec<C>,
    sites: &'a mut Vec<SafetySite>,
    refusals: &'a mut Vec<String>,
    site_counter: &'a mut usize,
    in_unsafe_block: bool,
}

impl<'a, 'b> FnAnalyzer<'a, 'b> {
    fn fresh_ssa(&mut self, base: &str) -> String {
        let c = self.ssa_counters.entry(base.to_string()).or_insert(0);
        *c += 1;
        format!("{base}${}", *c)
    }

    fn add_refusal(&mut self, msg: impl Into<String>) {
        let m = msg.into();
        if !self.refusals.contains(&m) {
            self.refusals.push(m);
        }
    }

    fn emit_site(
        &mut self,
        kind: SafetySiteKind,
        needle: &str,
        fault_cond: C,
        description: String,
    ) {
        *self.site_counter += 1;
        let id = format!("site_{}_{}", self.fn_name.replace("::", "_"), *self.site_counter);
        let span_line = self.locator.find_next(needle, self.fn_line);
        let mut hyps = self.domain_hyps.clone();
        hyps.extend(self.path_hyps.clone());
        hyps.push(fault_cond);
        let goal = Goal::new(id.clone(), hyps);
        self.sites.push(SafetySite {
            id,
            kind,
            function: self.fn_name.clone(),
            span_line,
            obligation_goal: goal,
            description,
        });
    }

    fn bind_param(&mut self, name: String, ty: &Type) {
        match classify_type(ty) {
            ClassifiedType::Int(it) => {
                if let Some(ub) = it.encoded_upper_bound() {
                    self.domain_hyps.push(C::le(E::var(&name), E::konst(ub)));
                }
                self.vars.insert(
                    name.clone(),
                    VarKind::Int {
                        ir_name: name,
                        ty: it,
                    },
                );
            }
            ClassifiedType::Slice { fixed_len } => {
                let len_var = format!("{name}_len");
                if let Some(n) = fixed_len {
                    self.domain_hyps.push(C::eq(E::var(&len_var), E::konst(n)));
                }
                self.vars.insert(
                    name,
                    VarKind::Slice {
                        len_var,
                        fixed_len,
                    },
                );
            }
            ClassifiedType::Bool => {
                self.domain_hyps.push(C::le(E::var(&name), E::konst(1)));
                self.vars
                    .insert(name.clone(), VarKind::Bool { ir_name: name });
            }
            ClassifiedType::RawPtr => {
                self.vars.insert(name.clone(), VarKind::RawPtr);
                self.add_refusal(format!(
                    "function `{}` takes raw pointer parameter `{name}` (pointer aliasing/provenance is outside Stage-1 safety scope)",
                    self.fn_name
                ));
            }
            ClassifiedType::Unsupported => {}
        }
    }

    fn walk_block(&mut self, block: &Block) {
        let saved_path_len = self.path_hyps.len();
        let saved_vars = self.vars.clone();
        for stmt in &block.stmts {
            self.walk_stmt(stmt);
        }
        self.path_hyps.truncate(saved_path_len);
        self.vars = saved_vars;
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Local(local) => {
                let declared_ty = match &local.pat {
                    Pat::Type(pt) => Some(pt.ty.as_ref()),
                    _ => None,
                };
                if let Some(ty) = declared_ty {
                    if matches!(classify_type(ty), ClassifiedType::RawPtr) {
                        self.add_refusal(format!(
                            "function `{}` declares a raw pointer local (outside Stage-1 scope)",
                            self.fn_name
                        ));
                    }
                }
                let ident = pat_ident(&local.pat);
                if let Some(init) = &local.init {
                    self.walk_expr(&init.expr);
                    if let Some(name) = ident {
                        let hint_ty = declared_ty.and_then(|t| match classify_type(t) {
                            ClassifiedType::Int(it) => Some(it),
                            _ => None,
                        });
                        if let Some(sv) = self.eval_sym_expr(&init.expr, hint_ty) {
                            let ir_name = self.fresh_ssa(&name);
                            let ty = sv.ty.or(hint_ty).unwrap_or(IntType {
                                signed: false,
                                width: 64,
                            });
                            if let Some(ub) = ty.encoded_upper_bound() {
                                self.domain_hyps.push(C::le(E::var(&ir_name), E::konst(ub)));
                            }
                            self.path_hyps.push(C::eq(E::var(&ir_name), sv.expr));
                            self.vars.insert(name, VarKind::Int { ir_name, ty });
                        } else if let Some(ty) = declared_ty {
                            self.bind_param(name, ty);
                        } else {
                            // Bind unmodeled local initializer to a fresh unconstrained SSA var so
                            // downstream safety sites referencing it are never silently skipped.
                            let ir_name = self.fresh_ssa(&name);
                            let ty = self.infer_int_type(&init.expr).unwrap_or(IntType {
                                signed: false,
                                width: 64,
                            });
                            if let Some(ub) = ty.encoded_upper_bound() {
                                self.domain_hyps.push(C::le(E::var(&ir_name), E::konst(ub)));
                            }
                            self.vars.insert(name, VarKind::Int { ir_name, ty });
                        }
                    }
                    if let Some((_, div_expr)) = &init.diverge {
                        self.walk_expr(div_expr);
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                // Handle early-return `if cond { return ...; }` refining subsequent path conditions!
                if let Expr::If(eif) = expr {
                    self.walk_if(eif, true);
                } else {
                    self.walk_expr(expr);
                }
            }
            Stmt::Macro(sm) => {
                self.walk_macro(&sm.mac, true);
            }
            Stmt::Item(item) => {
                self.check_nested_item(item);
            }
        }
    }

    fn check_nested_item(&mut self, item: &Item) {
        match item {
            Item::ForeignMod(_) => self.add_refusal(format!(
                "function `{}` contains an extern FFI block (outside Stage-1 scope)",
                self.fn_name
            )),
            Item::Union(u) => self.add_refusal(format!(
                "function `{}` declares union `{}` (outside Stage-1 scope)",
                self.fn_name, u.ident
            )),
            Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::None) => {
                self.add_refusal(format!(
                    "function `{}` declares mutable static `{}` (outside Stage-1 scope)",
                    self.fn_name, s.ident
                ));
            }
            _ => {}
        }
    }

    fn walk_if(&mut self, eif: &ExprIf, allow_early_return_refinement: bool) {
        self.walk_expr(&eif.cond);
        let cond_c = self.eval_sym_cond(&eif.cond);

        // Then branch
        let before_then = self.path_hyps.len();
        let vars_before = self.vars.clone();
        if let Some(c) = &cond_c {
            self.path_hyps.push(c.clone());
        }
        self.walk_block(&eif.then_branch);
        self.path_hyps.truncate(before_then);
        self.vars = vars_before.clone();

        // Else branch
        if let Some((_, else_expr)) = &eif.else_branch {
            let before_else = self.path_hyps.len();
            if let Some(c) = &cond_c {
                self.path_hyps.push(C::not(c.clone()));
            }
            self.walk_expr(else_expr);
            self.path_hyps.truncate(before_else);
            self.vars = vars_before;
        } else if allow_early_return_refinement && block_unconditionally_diverges(&eif.then_branch) {
            // `if cond { return ...; }` guarantees `!cond` on the fall-through path!
            if let Some(c) = cond_c {
                self.path_hyps.push(C::not(c));
            }
        }
    }

    fn walk_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Unsafe(u) => {
                let prev = self.in_unsafe_block;
                self.in_unsafe_block = true;
                self.walk_block(&u.block);
                self.in_unsafe_block = prev;
            }
            Expr::Block(b) => self.walk_block(&b.block),
            Expr::If(eif) => self.walk_if(eif, false),
            Expr::Paren(p) => self.walk_expr(&p.expr),
            Expr::Group(g) => self.walk_expr(&g.expr),
            Expr::Reference(r) => self.walk_expr(&r.expr),
            Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    self.walk_expr(e);
                }
            }
            Expr::Unary(u) => self.walk_unary(u),
            Expr::Cast(c) => self.walk_cast(c),
            Expr::Binary(b) => self.walk_binary(b),
            Expr::Assign(a) => self.walk_assign(a),
            Expr::MethodCall(mc) => self.walk_method_call(mc),
            Expr::Call(call) => self.walk_call(call),
            Expr::Index(idx) => self.walk_index(idx),
            Expr::Macro(em) => self.walk_macro(&em.mac, false),
            Expr::ForLoop(fl) => self.walk_for_loop(fl),
            Expr::While(wl) => {
                self.walk_expr(&wl.cond);
                if block_contains_unsafe_or_checked_op(&wl.body) {
                    self.add_refusal(format!(
                        "function `{}` contains a `while` loop with unsafe/checked operations (requires an explicit loop invariant; outside Stage-1 scope)",
                        self.fn_name
                    ));
                }
            }
            Expr::Loop(lp) => {
                if block_contains_unsafe_or_checked_op(&lp.body) {
                    self.add_refusal(format!(
                        "function `{}` contains an unbounded `loop` with unsafe/checked operations (outside Stage-1 scope)",
                        self.fn_name
                    ));
                }
            }
            Expr::Match(m) => {
                self.walk_expr(&m.expr);
                for arm in &m.arms {
                    if let Some((_, guard)) = &arm.guard {
                        self.walk_expr(guard);
                    }
                    self.walk_expr(&arm.body);
                }
            }
            Expr::Tuple(t) => {
                for e in &t.elems {
                    self.walk_expr(e);
                }
            }
            Expr::Array(a) => {
                for e in &a.elems {
                    self.walk_expr(e);
                }
            }
            Expr::Field(f) => self.walk_expr(&f.base),
            Expr::Let(l) => self.walk_expr(&l.expr),
            Expr::Try(t) => self.walk_expr(&t.expr),
            Expr::Range(r) => {
                if let Some(s) = &r.start {
                    self.walk_expr(s);
                }
                if let Some(e) = &r.end {
                    self.walk_expr(e);
                }
            }
            _ => {}
        }
    }

    fn walk_unary(&mut self, u: &ExprUnary) {
        if matches!(u.op, UnOp::Deref(_)) {
            // Allow `*arr.get_unchecked(i)` (deref of `&T` returned by slice `get_unchecked`).
            let is_safe_slice_ref_deref = match strip_parens(&u.expr) {
                Expr::MethodCall(mc) => {
                    let mname = mc.method.to_string();
                    mname == "get_unchecked" || mname == "get_unchecked_mut"
                }
                Expr::Path(p) => {
                    let ident = path_last_ident(p);
                    ident.is_some_and(|n| !matches!(self.vars.get(&n), Some(VarKind::RawPtr)))
                        && !self.in_unsafe_block
                }
                _ => false,
            };
            let is_raw_ptr_expr = self.is_raw_pointer_expr(&u.expr);
            if is_raw_ptr_expr || (self.in_unsafe_block && !is_safe_slice_ref_deref) {
                self.add_refusal(format!(
                    "function `{}` performs a raw pointer dereference (outside Stage-1 safety scope)",
                    self.fn_name
                ));
            }
        }
        self.walk_expr(&u.expr);
    }

    fn is_raw_pointer_expr(&self, expr: &Expr) -> bool {
        match strip_parens(expr) {
            Expr::Path(p) => path_last_ident(p)
                .is_some_and(|n| matches!(self.vars.get(&n), Some(VarKind::RawPtr))),
            Expr::Cast(c) => matches!(classify_type(&c.ty), ClassifiedType::RawPtr),
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                matches!(
                    m.as_str(),
                    "as_ptr"
                        | "as_mut_ptr"
                        | "add"
                        | "sub"
                        | "offset"
                        | "wrapping_add"
                        | "wrapping_sub"
                        | "wrapping_offset"
                        | "cast"
                ) && (m == "as_ptr" || m == "as_mut_ptr" || self.is_raw_pointer_expr(&mc.receiver))
            }
            _ => false,
        }
    }

    fn walk_cast(&mut self, c: &ExprCast) {
        if matches!(classify_type(&c.ty), ClassifiedType::RawPtr) {
            self.add_refusal(format!(
                "function `{}` casts to a raw pointer (outside Stage-1 safety scope)",
                self.fn_name
            ));
        }
        self.walk_expr(&c.expr);
    }

    fn walk_assign(&mut self, a: &ExprAssign) {
        self.walk_expr(&a.right);
        if let Expr::Path(p) = strip_parens(&a.left) {
            if let Some(name) = path_last_ident(p) {
                let old_ty = match self.vars.get(&name) {
                    Some(VarKind::Int { ty, .. }) => Some(*ty),
                    _ => None,
                };
                if let Some(sv) = self.eval_sym_expr(&a.right, old_ty) {
                    let ir_name = self.fresh_ssa(&name);
                    let ty = sv.ty.or(old_ty).unwrap_or(IntType {
                        signed: false,
                        width: 64,
                    });
                    if let Some(ub) = ty.encoded_upper_bound() {
                        self.domain_hyps.push(C::le(E::var(&ir_name), E::konst(ub)));
                    }
                    self.path_hyps.push(C::eq(E::var(&ir_name), sv.expr));
                    self.vars.insert(name, VarKind::Int { ir_name, ty });
                } else {
                    // Invalidate tracked variable to a fresh unconstrained SSA symbol (sound!).
                    let ir_name = self.fresh_ssa(&name);
                    let ty = old_ty.unwrap_or(IntType {
                        signed: false,
                        width: 64,
                    });
                    if let Some(ub) = ty.encoded_upper_bound() {
                        self.domain_hyps.push(C::le(E::var(&ir_name), E::konst(ub)));
                    }
                    self.vars.insert(name, VarKind::Int { ir_name, ty });
                }
            }
        }
    }

    fn walk_binary(&mut self, b: &ExprBinary) {
        self.walk_expr(&b.left);
        self.walk_expr(&b.right);

        // Compound assignment (`x += e`, `x -= e`): SSA-rename `x` soundly!
        if matches!(
            b.op,
            BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_)
        ) {
            if let Expr::Path(p) = strip_parens(&b.left) {
                if let Some(name) = path_last_ident(p) {
                    let old_info = self.vars.get(&name).cloned();
                    if let Some(VarKind::Int { ir_name: old_ir, ty }) = old_info {
                        let rhs = self.eval_sym_expr(&b.right, Some(ty));
                        let new_ir = self.fresh_ssa(&name);
                        if let Some(ub) = ty.encoded_upper_bound() {
                            self.domain_hyps.push(C::le(E::var(&new_ir), E::konst(ub)));
                        }
                        if let Some(rv) = rhs {
                            if !ty.signed {
                                let combined = match b.op {
                                    BinOp::AddAssign(_) => Some(E::add(E::var(&old_ir), rv.expr)),
                                    BinOp::SubAssign(_) => Some(E::sub(E::var(&old_ir), rv.expr)),
                                    _ => None,
                                };
                                if let Some(rhs_e) = combined {
                                    self.path_hyps.push(C::eq(E::var(&new_ir), rhs_e));
                                }
                            }
                        }
                        self.vars
                            .insert(name, VarKind::Int { ir_name: new_ir, ty });
                    }
                }
            }
            return;
        }

        match b.op {
            BinOp::Div(_) | BinOp::Rem(_) => {
                let op_str = if matches!(b.op, BinOp::Div(_)) { "/" } else { "%" };
                let lhs_ty = self.infer_int_type(&b.left);
                let rhs_ty = self.infer_int_type(&b.right);
                let ty = lhs_ty.or(rhs_ty);
                if let Some(d_sv) = self.eval_sym_expr(&b.right, ty) {
                    let fault = if let Some(it) = ty.filter(|t| t.signed) {
                        let bias = it.signed_bias();
                        let div_zero = C::eq(d_sv.expr.clone(), E::konst(bias));
                        if let Some(l_sv) = self.eval_sym_expr(&b.left, Some(it)) {
                            let min_div_neg1 = C::and(vec![
                                C::eq(l_sv.expr, E::konst(0)),
                                C::eq(d_sv.expr, E::konst(bias - 1)),
                            ]);
                            C::or(vec![div_zero, min_div_neg1])
                        } else {
                            div_zero
                        }
                    } else {
                        C::eq(d_sv.expr, E::konst(0))
                    };
                    self.emit_site(
                        SafetySiteKind::DivOrRemByZero,
                        op_str,
                        fault,
                        format!("division/remainder `{op_str}` divisor must be non-zero"),
                    );
                }
            }
            BinOp::Add(_) | BinOp::Sub(_) | BinOp::Mul(_) => {
                let lhs_ty = self.infer_int_type(&b.left);
                let rhs_ty = self.infer_int_type(&b.right);
                if let Some(it) = lhs_ty.or(rhs_ty).filter(|t| t.signed) {
                    let (op_name, needle) = match b.op {
                        BinOp::Add(_) => ("add", "+"),
                        BinOp::Sub(_) => ("sub", "-"),
                        BinOp::Mul(_) => ("mul", "*"),
                        _ => unreachable!(),
                    };
                    if let (Some(lv), Some(rv)) = (
                        self.eval_sym_expr(&b.left, Some(it)),
                        self.eval_sym_expr(&b.right, Some(it)),
                    ) {
                        if let Some(fault) = signed_overflow_fault(op_name, it, lv.expr, rv.expr) {
                            self.emit_site(
                                SafetySiteKind::SignedOverflow {
                                    op: op_name.to_string(),
                                    width: it.width,
                                },
                                needle,
                                fault,
                                format!(
                                    "signed i{} `{op_name}` must not overflow",
                                    it.width
                                ),
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn walk_index(&mut self, idx: &ExprIndex) {
        self.walk_expr(&idx.expr);
        self.walk_expr(&idx.index);
        if let Some(len_e) = self.slice_len_expr(&idx.expr) {
            if let Some(i_sv) = self.eval_sym_expr(&idx.index, None) {
                // Fault: `idx >= len`, i.e., `len <= idx`.
                let fault = C::le(len_e, i_sv.expr);
                self.emit_site(
                    SafetySiteKind::UncheckedIndex,
                    "[",
                    fault,
                    "slice/array indexing `arr[i]` requires `i < arr.len()`".into(),
                );
            }
        }
    }

    fn walk_method_call(&mut self, mc: &ExprMethodCall) {
        let mname = mc.method.to_string();
        self.walk_expr(&mc.receiver);
        for arg in &mc.args {
            self.walk_expr(arg);
        }

        // Refuse raw pointer methods explicitly!
        if matches!(
            mname.as_str(),
            "as_ptr"
                | "as_mut_ptr"
                | "from_raw_parts"
                | "from_raw_parts_mut"
                | "set_len"
                | "assume_init"
                | "assume_init_read"
                | "assume_init_ref"
                | "assume_init_mut"
                | "assume_init_drop"
                | "read"
                | "write"
                | "offset"
                | "copy_to"
                | "copy_from"
                | "copy_to_nonoverlapping"
                | "copy_from_nonoverlapping"
        ) {
            self.add_refusal(format!(
                "function `{}` calls unsupported low-level method `.{mname}(...)` (outside Stage-1 safety scope)",
                self.fn_name
            ));
            return;
        }
        if matches!(mname.as_str(), "add" | "sub") && self.is_raw_pointer_expr(&mc.receiver) {
            self.add_refusal(format!(
                "function `{}` performs raw pointer arithmetic `.{mname}(...)` (outside Stage-1 scope)",
                self.fn_name
            ));
            return;
        }

        match mname.as_str() {
            "get_unchecked" | "get_unchecked_mut" => {
                if let Some(len_e) = self.slice_len_expr(&mc.receiver) {
                    if let Some(arg) = mc.args.first() {
                        if let Expr::Range(r) = strip_parens(arg) {
                            if let Some(fault) = self.range_bounds_fault(r, len_e) {
                                self.emit_site(
                                    SafetySiteKind::SliceGetUnchecked,
                                    &mname,
                                    fault,
                                    format!("`{mname}(range)` requires `start <= end <= len`"),
                                );
                            }
                        } else if let Some(idx_sv) = self.eval_sym_expr(arg, None) {
                            let fault = C::le(len_e, idx_sv.expr);
                            self.emit_site(
                                SafetySiteKind::SliceGetUnchecked,
                                &mname,
                                fault,
                                format!("`{mname}(idx)` requires `idx < slice.len()`"),
                            );
                        }
                    }
                }
            }
            "unchecked_add" | "unchecked_sub" | "unchecked_mul" | "unchecked_shl"
            | "unchecked_shr" => {
                let op = mname.trim_start_matches("unchecked_").to_string();
                let ty = self
                    .infer_int_type(&mc.receiver)
                    .or_else(|| mc.args.first().and_then(|a| self.infer_int_type(a)))
                    .unwrap_or(IntType {
                        signed: false,
                        width: 64,
                    });
                if let (Some(lv), Some(rv)) = (
                    self.eval_sym_expr(&mc.receiver, Some(ty)),
                    mc.args
                        .first()
                        .and_then(|a| self.eval_sym_expr(a, if op == "shl" || op == "shr" { None } else { Some(ty) })),
                ) {
                    let fault = if op == "shl" || op == "shr" {
                        Some(C::le(E::konst(ty.width as u64), rv.expr))
                    } else if ty.signed {
                        signed_overflow_fault(&op, ty, lv.expr, rv.expr)
                    } else {
                        unsigned_unchecked_fault(&op, ty, lv.expr, rv.expr)
                    };
                    if let Some(f) = fault {
                        self.emit_site(
                            SafetySiteKind::UncheckedArithmetic { op: op.clone() },
                            &mname,
                            f,
                            format!(
                                "`{mname}` on {}{} must not overflow/underflow",
                                if ty.signed { "i" } else { "u" },
                                ty.width
                            ),
                        );
                    }
                }
            }
            "wrapping_div" | "wrapping_rem" => {
                let ty = self
                    .infer_int_type(&mc.receiver)
                    .or_else(|| mc.args.first().and_then(|a| self.infer_int_type(a)));
                if let Some(rv) = mc.args.first().and_then(|a| self.eval_sym_expr(a, ty)) {
                    let fault = if let Some(it) = ty.filter(|t| t.signed) {
                        C::eq(rv.expr, E::konst(it.signed_bias()))
                    } else {
                        C::eq(rv.expr, E::konst(0))
                    };
                    self.emit_site(
                        SafetySiteKind::DivOrRemByZero,
                        &mname,
                        fault,
                        format!("`{mname}` divisor must be non-zero"),
                    );
                }
            }
            _ => {}
        }
    }

    fn walk_call(&mut self, call: &ExprCall) {
        self.walk_expr(&call.func);
        for arg in &call.args {
            self.walk_expr(arg);
        }

        if let Expr::Path(ep) = strip_parens(&call.func) {
            let full = path_to_string(ep);
            let last = path_last_ident(ep).unwrap_or_default();

            if last == "transmute" || last == "transmute_copy" {
                self.add_refusal(format!(
                    "function `{}` calls `{full}` (type-punning transmute is outside Stage-1 safety scope)",
                    self.fn_name
                ));
                return;
            }
            if matches!(
                last.as_str(),
                "from_raw_parts"
                    | "from_raw_parts_mut"
                    | "read"
                    | "write"
                    | "copy"
                    | "copy_nonoverlapping"
                    | "drop_in_place"
                    | "zeroed"
                    | "uninitialized"
            ) {
                self.add_refusal(format!(
                    "function `{}` calls low-level memory intrinsic `{full}` (outside Stage-1 safety scope)",
                    self.fn_name
                ));
                return;
            }
            if last == "unreachable_unchecked" {
                self.emit_site(
                    SafetySiteKind::UnreachableUnchecked,
                    "unreachable_unchecked",
                    C::true_c(),
                    "path reaching `unreachable_unchecked()` must be unsatisfiable".into(),
                );
            }
        }
    }

    fn walk_macro(&mut self, mac: &syn::Macro, is_stmt: bool) {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
            self.add_refusal(format!(
                "function `{}` uses inline assembly macro `{name}!` (outside Stage-1 safety scope)",
                self.fn_name
            ));
            return;
        }
        // `assert!(cond)` refines the subsequent path condition when placed as a statement!
        // (`debug_assert!` is deliberately NOT assumed because it is stripped in release builds.)
        if is_stmt && name == "assert" {
            if let Ok(cond_expr) = syn::parse2::<Expr>(mac.tokens.clone()) {
                if let Some(c) = self.eval_sym_cond(&cond_expr) {
                    self.path_hyps.push(c);
                }
            }
        }
    }

    fn walk_for_loop(&mut self, fl: &ExprForLoop) {
        self.walk_expr(&fl.expr);
        if let (Some(var_name), Expr::Range(r)) = (pat_ident(&fl.pat), strip_parens(&fl.expr)) {
            if let (Some(start_e), Some(end_e)) = (&r.start, &r.end) {
                if let (Some(sv), Some(ev)) = (
                    self.eval_sym_expr(start_e, None),
                    self.eval_sym_expr(end_e, None),
                ) {
                    let saved_path = self.path_hyps.len();
                    let saved_vars = self.vars.clone();
                    let ir_name = self.fresh_ssa(&var_name);
                    let ty = IntType {
                        signed: false,
                        width: 64,
                    };
                    self.vars.insert(
                        var_name,
                        VarKind::Int {
                            ir_name: ir_name.clone(),
                            ty,
                        },
                    );
                    self.path_hyps.push(C::le(sv.expr, E::var(&ir_name)));
                    let upper_c = match r.limits {
                        RangeLimits::HalfOpen(_) => C::lt(E::var(&ir_name), ev.expr),
                        RangeLimits::Closed(_) => C::le(E::var(&ir_name), ev.expr),
                    };
                    self.path_hyps.push(upper_c);
                    self.walk_block(&fl.body);
                    self.path_hyps.truncate(saved_path);
                    self.vars = saved_vars;
                    return;
                }
            }
        }
        if block_contains_unsafe_or_checked_op(&fl.body) {
            self.add_refusal(format!(
                "function `{}` contains an unmodeled `for` loop with unsafe/checked operations (outside Stage-1 scope)",
                self.fn_name
            ));
        }
    }

    fn range_bounds_fault(&self, r: &ExprRange, len_e: E) -> Option<C> {
        let start = match &r.start {
            Some(s) => self.eval_sym_expr(s, None)?.expr,
            None => E::konst(0),
        };
        let end = match &r.end {
            Some(e) => {
                let ev = self.eval_sym_expr(e, None)?.expr;
                match r.limits {
                    RangeLimits::HalfOpen(_) => ev,
                    RangeLimits::Closed(_) => E::add(ev, E::konst(1)),
                }
            }
            None => len_e.clone(),
        };
        // Fault: `end > len || start > end` i.e. `len < end || end < start`.
        Some(C::or(vec![C::lt(len_e, end.clone()), C::lt(end, start)]))
    }

    fn slice_len_expr(&self, expr: &Expr) -> Option<E> {
        match strip_parens(expr) {
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                match self.vars.get(&name)? {
                    VarKind::Slice { len_var, fixed_len } => Some(match fixed_len {
                        Some(n) => E::konst(*n),
                        None => E::var(len_var),
                    }),
                    _ => None,
                }
            }
            Expr::Reference(r) => self.slice_len_expr(&r.expr),
            _ => None,
        }
    }

    fn infer_int_type(&self, expr: &Expr) -> Option<IntType> {
        match strip_parens(expr) {
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                match self.vars.get(&name)? {
                    VarKind::Int { ty, .. } => Some(*ty),
                    _ => None,
                }
            }
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                let suffix = li.suffix();
                if suffix.is_empty() {
                    None
                } else {
                    IntType::from_ident(suffix)
                }
            }
            Expr::Unary(ExprUnary {
                op: UnOp::Neg(_),
                expr,
                ..
            }) => self.infer_int_type(expr),
            Expr::Cast(c) => match classify_type(&c.ty) {
                ClassifiedType::Int(it) => Some(it),
                _ => None,
            },
            Expr::MethodCall(mc) if mc.method == "len" => Some(IntType {
                signed: false,
                width: 64,
            }),
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if m.starts_with("unchecked_")
                    || m.starts_with("wrapping_")
                    || m.starts_with("saturating_")
                {
                    self.infer_int_type(&mc.receiver)
                        .or_else(|| mc.args.first().and_then(|a| self.infer_int_type(a)))
                } else {
                    None
                }
            }
            Expr::Unsafe(u) => single_block_expr(&u.block).and_then(|e| self.infer_int_type(e)),
            Expr::Block(b) => single_block_expr(&b.block).and_then(|e| self.infer_int_type(e)),
            Expr::Binary(b) => self
                .infer_int_type(&b.left)
                .or_else(|| self.infer_int_type(&b.right)),
            _ => None,
        }
    }

    fn eval_sym_expr(&self, expr: &Expr, expected_ty: Option<IntType>) -> Option<SymVal> {
        match strip_parens(expr) {
            Expr::Unsafe(u) => {
                single_block_expr(&u.block).and_then(|e| self.eval_sym_expr(e, expected_ty))
            }
            Expr::Block(b) => {
                single_block_expr(&b.block).and_then(|e| self.eval_sym_expr(e, expected_ty))
            }
            Expr::MethodCall(mc)
                if matches!(
                    mc.method.to_string().as_str(),
                    "unchecked_add" | "unchecked_sub" | "unchecked_mul"
                ) =>
            {
                let ty = expected_ty
                    .or_else(|| self.infer_int_type(&mc.receiver))
                    .or_else(|| mc.args.first().and_then(|a| self.infer_int_type(a)));
                let lv = self.eval_sym_expr(&mc.receiver, ty)?;
                let rv = mc.args.first().and_then(|a| self.eval_sym_expr(a, ty))?;
                if lv.biased || rv.biased {
                    let it = ty.filter(|t| t.signed)?;
                    let bias = it.signed_bias();
                    match mc.method.to_string().as_str() {
                        "unchecked_add" => Some(SymVal::signed_biased(
                            E::sub(E::add(lv.expr, rv.expr), E::konst(bias)),
                            it,
                        )),
                        "unchecked_sub" => Some(SymVal::signed_biased(
                            E::sub(E::add(lv.expr, E::konst(bias)), rv.expr),
                            it,
                        )),
                        _ => None,
                    }
                } else {
                    match mc.method.to_string().as_str() {
                        "unchecked_add" => {
                            Some(SymVal::unsigned(E::add(lv.expr, rv.expr), ty))
                        }
                        "unchecked_sub" => {
                            Some(SymVal::unsigned(E::sub(lv.expr, rv.expr), ty))
                        }
                        "unchecked_mul" => {
                            let prod = match (&lv.expr, &rv.expr) {
                                (E::Const { value }, rhs) => E::mul(*value, rhs.clone()),
                                (lhs, E::Const { value }) => E::mul(*value, lhs.clone()),
                                (lhs, rhs) => E::prod(lhs.clone(), rhs.clone()),
                            };
                            Some(SymVal::unsigned(prod, ty))
                        }
                        _ => None,
                    }
                }
            }
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                match self.vars.get(&name)? {
                    VarKind::Int { ir_name, ty } => {
                        if ty.signed {
                            Some(SymVal::signed_biased(E::var(ir_name), *ty))
                        } else {
                            Some(SymVal::unsigned(E::var(ir_name), Some(*ty)))
                        }
                    }
                    VarKind::Bool { ir_name } => Some(SymVal::unsigned(E::var(ir_name), None)),
                    _ => None,
                }
            }
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                let val = li.base10_parse::<u64>().ok()?;
                let suffix_ty = if li.suffix().is_empty() {
                    expected_ty
                } else {
                    IntType::from_ident(li.suffix())
                };
                if let Some(it) = suffix_ty.filter(|t| t.signed) {
                    let biased = it.signed_bias().checked_add(val)?;
                    Some(SymVal::signed_biased(E::konst(biased), it))
                } else {
                    Some(SymVal::unsigned(E::konst(val), suffix_ty))
                }
            }
            Expr::Unary(ExprUnary {
                op: UnOp::Neg(_),
                expr: inner,
                ..
            }) => {
                if let Expr::Lit(ExprLit {
                    lit: Lit::Int(li), ..
                }) = strip_parens(inner)
                {
                    let mag = li.base10_parse::<u64>().ok()?;
                    let it = if !li.suffix().is_empty() {
                        IntType::from_ident(li.suffix())?
                    } else {
                        expected_ty.filter(|t| t.signed)?
                    };
                    let biased = it.signed_bias().checked_sub(mag)?;
                    return Some(SymVal::signed_biased(E::konst(biased), it));
                }
                None
            }
            Expr::MethodCall(mc) if mc.method == "len" && mc.args.is_empty() => {
                let len_e = self.slice_len_expr(&mc.receiver)?;
                Some(SymVal::unsigned(
                    len_e,
                    Some(IntType {
                        signed: false,
                        width: 64,
                    }),
                ))
            }
            Expr::Cast(c) => match classify_type(&c.ty) {
                ClassifiedType::Int(it) if !it.signed => {
                    let inner = self.eval_sym_expr(&c.expr, None)?;
                    if inner.biased {
                        None
                    } else {
                        Some(SymVal::unsigned(inner.expr, Some(it)))
                    }
                }
                _ => None,
            },
            Expr::Binary(b) => {
                let ty = expected_ty
                    .or_else(|| self.infer_int_type(&b.left))
                    .or_else(|| self.infer_int_type(&b.right));
                let lv = self.eval_sym_expr(&b.left, ty)?;
                let rv = self.eval_sym_expr(&b.right, ty)?;
                if lv.biased || rv.biased {
                    let it = ty.filter(|t| t.signed)?;
                    let bias = it.signed_bias();
                    match b.op {
                        BinOp::Add(_) => Some(SymVal::signed_biased(
                            E::sub(E::add(lv.expr, rv.expr), E::konst(bias)),
                            it,
                        )),
                        BinOp::Sub(_) => Some(SymVal::signed_biased(
                            E::sub(E::add(lv.expr, E::konst(bias)), rv.expr),
                            it,
                        )),
                        _ => None,
                    }
                } else {
                    match b.op {
                        BinOp::Add(_) => Some(SymVal::unsigned(E::add(lv.expr, rv.expr), ty)),
                        BinOp::Sub(_) => Some(SymVal::unsigned(E::sub(lv.expr, rv.expr), ty)),
                        BinOp::Mul(_) => {
                            let prod = match (&lv.expr, &rv.expr) {
                                (E::Const { value }, rhs) => E::mul(*value, rhs.clone()),
                                (lhs, E::Const { value }) => E::mul(*value, lhs.clone()),
                                (lhs, rhs) => E::prod(lhs.clone(), rhs.clone()),
                            };
                            Some(SymVal::unsigned(prod, ty))
                        }
                        _ => None,
                    }
                }
            }
            _ => None,
        }
    }

    fn eval_sym_cond(&self, expr: &Expr) -> Option<C> {
        match strip_parens(expr) {
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => {
                    let l = self.eval_sym_cond(&b.left)?;
                    let r = self.eval_sym_cond(&b.right)?;
                    Some(C::and(vec![l, r]))
                }
                BinOp::Or(_) => {
                    let l = self.eval_sym_cond(&b.left)?;
                    let r = self.eval_sym_cond(&b.right)?;
                    Some(C::or(vec![l, r]))
                }
                BinOp::Lt(_)
                | BinOp::Le(_)
                | BinOp::Gt(_)
                | BinOp::Ge(_)
                | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let ty = self
                        .infer_int_type(&b.left)
                        .or_else(|| self.infer_int_type(&b.right));
                    let lv = self.eval_sym_expr(&b.left, ty)?;
                    let rv = self.eval_sym_expr(&b.right, ty)?;
                    Some(match b.op {
                        BinOp::Lt(_) => C::lt(lv.expr, rv.expr),
                        BinOp::Le(_) => C::le(lv.expr, rv.expr),
                        BinOp::Gt(_) => C::lt(rv.expr, lv.expr),
                        BinOp::Ge(_) => C::le(rv.expr, lv.expr),
                        BinOp::Eq(_) => C::eq(lv.expr, rv.expr),
                        BinOp::Ne(_) => C::not(C::eq(lv.expr, rv.expr)),
                        _ => unreachable!(),
                    })
                }
                _ => None,
            },
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Some(C::not(self.eval_sym_cond(inner)?)),
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(if lb.value { C::true_c() } else { C::false_c() }),
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                if let Some(VarKind::Bool { ir_name }) = self.vars.get(&name) {
                    Some(C::eq(E::var(ir_name), E::konst(1)))
                } else {
                    None
                }
            }
            Expr::MethodCall(mc) if mc.method == "is_empty" && mc.args.is_empty() => {
                let len_e = self.slice_len_expr(&mc.receiver)?;
                Some(C::eq(len_e, E::konst(0)))
            }
            _ => None,
        }
    }
}

fn unsigned_unchecked_fault(op: &str, ty: IntType, a: E, b: E) -> Option<C> {
    let max = ty.unsigned_max();
    match op {
        "add" => Some(C::lt(E::konst(max), E::add(a, b))),
        "sub" => Some(C::lt(a, b)),
        "mul" => {
            let prod = match (&a, &b) {
                (E::Const { value }, rhs) => E::mul(*value, rhs.clone()),
                (lhs, E::Const { value }) => E::mul(*value, lhs.clone()),
                (lhs, rhs) => E::prod(lhs.clone(), rhs.clone()),
            };
            Some(C::lt(E::konst(max), prod))
        }
        _ => None,
    }
}

fn signed_overflow_fault(op: &str, ty: IntType, a_nat: E, b_nat: E) -> Option<C> {
    let bias = ty.signed_bias();
    match op {
        // In-range iff bias <= a_nat + b_nat <= 3*bias - 1.
        "add" => {
            let sum = E::add(a_nat, b_nat);
            Some(C::or(vec![
                C::lt(sum.clone(), E::konst(bias)),
                C::le(E::konst(bias * 3), sum),
            ]))
        }
        // In-range iff b_nat <= a_nat + bias && a_nat < b_nat + bias.
        "sub" => Some(C::or(vec![
            C::lt(E::add(a_nat.clone(), E::konst(bias)), b_nat.clone()),
            C::le(E::add(b_nat, E::konst(bias)), a_nat),
        ])),
        // Linear signed constant multiply: k * (x_nat - bias) in [-bias, bias - 1].
        "mul" => {
            let (var_e, k_nat) = match (&a_nat, &b_nat) {
                (E::Const { value }, other) => (other.clone(), *value),
                (other, E::Const { value }) => (other.clone(), *value),
                _ => return None,
            };
            let k_signed = k_nat as i128 - bias as i128;
            if k_signed == 0 {
                return Some(C::false_c());
            }
            let k_abs = k_signed.unsigned_abs() as u64;
            let k_x = E::mul(k_abs, var_e);
            if k_signed > 0 {
                // -bias <= k*(x - bias) <= bias - 1  <=>  (k-1)*bias <= k*x <= (k+1)*bias - 1
                let lo = (k_abs - 1).checked_mul(bias)?;
                let hi_excl = (k_abs + 1).checked_mul(bias)?;
                Some(C::or(vec![
                    C::lt(k_x.clone(), E::konst(lo)),
                    C::le(E::konst(hi_excl), k_x),
                ]))
            } else {
                // -bias <= -k_abs*(x - bias) <= bias - 1 <=> (k_abs-1)*bias + 1 <= k_abs*x <= (k_abs+1)*bias
                let lo = (k_abs - 1).checked_mul(bias)?.checked_add(1)?;
                let hi_incl = (k_abs + 1).checked_mul(bias)?;
                Some(C::or(vec![
                    C::lt(k_x.clone(), E::konst(lo)),
                    C::lt(E::konst(hi_incl), k_x),
                ]))
            }
        }
        _ => None,
    }
}

enum ClassifiedType {
    Int(IntType),
    Slice { fixed_len: Option<u64> },
    Bool,
    RawPtr,
    Unsupported,
}

fn classify_type(ty: &Type) -> ClassifiedType {
    match ty {
        Type::Ptr(_) => ClassifiedType::RawPtr,
        Type::Path(tp) => {
            let Some(seg) = tp.path.segments.last() else {
                return ClassifiedType::Unsupported;
            };
            let name = seg.ident.to_string();
            if name == "bool" {
                return ClassifiedType::Bool;
            }
            if let Some(it) = IntType::from_ident(&name) {
                return ClassifiedType::Int(it);
            }
            if name == "Vec" || name == "Box" {
                if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                    if let Some(GenericArgument::Type(Type::Slice(_))) = ab.args.first() {
                        return ClassifiedType::Slice { fixed_len: None };
                    }
                }
                if name == "Vec" {
                    return ClassifiedType::Slice { fixed_len: None };
                }
            }
            ClassifiedType::Unsupported
        }
        Type::Slice(_) => ClassifiedType::Slice { fixed_len: None },
        Type::Array(arr) => {
            let fixed_len = match &arr.len {
                Expr::Lit(ExprLit {
                    lit: Lit::Int(li), ..
                }) => li.base10_parse::<u64>().ok(),
                _ => None,
            };
            ClassifiedType::Slice { fixed_len }
        }
        Type::Reference(tr) => match tr.elem.as_ref() {
            Type::Slice(_) => ClassifiedType::Slice { fixed_len: None },
            Type::Array(arr) => {
                let fixed_len = match &arr.len {
                    Expr::Lit(ExprLit {
                        lit: Lit::Int(li), ..
                    }) => li.base10_parse::<u64>().ok(),
                    _ => None,
                };
                ClassifiedType::Slice { fixed_len }
            }
            inner => classify_type(inner),
        },
        Type::Group(g) => classify_type(&g.elem),
        Type::Paren(p) => classify_type(&p.elem),
        _ => ClassifiedType::Unsupported,
    }
}

fn strip_parens(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(p) => expr = &p.expr,
            Expr::Group(g) => expr = &g.expr,
            _ => return expr,
        }
    }
}

fn single_block_expr(block: &Block) -> Option<&Expr> {
    if block.stmts.len() == 1 {
        if let Stmt::Expr(e, None) = &block.stmts[0] {
            return Some(e);
        }
    }
    None
}

fn pat_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Type(pt) => pat_ident(&pt.pat),
        Pat::Reference(pr) => pat_ident(&pr.pat),
        _ => None,
    }
}

fn path_last_ident(ep: &ExprPath) -> Option<String> {
    ep.path.segments.last().map(|s| s.ident.to_string())
}

fn path_to_string(ep: &ExprPath) -> String {
    ep.path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn block_unconditionally_diverges(block: &Block) -> bool {
    let Some(last) = block.stmts.last() else {
        return false;
    };
    match last {
        Stmt::Expr(e, _) => expr_diverges(e),
        Stmt::Macro(sm) => {
            let name = sm
                .mac
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            matches!(name.as_str(), "panic" | "unreachable" | "todo" | "unimplemented")
        }
        _ => false,
    }
}

fn expr_diverges(expr: &Expr) -> bool {
    match strip_parens(expr) {
        Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
        Expr::Macro(ExprMacro { mac, .. }) => {
            let name = mac
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            matches!(name.as_str(), "panic" | "unreachable" | "todo" | "unimplemented")
        }
        Expr::Block(b) => block_unconditionally_diverges(&b.block),
        _ => false,
    }
}

fn block_contains_unsafe_or_checked_op(block: &Block) -> bool {
    use syn::visit::{self, Visit};
    struct Detector(bool);
    impl<'ast> Visit<'ast> for Detector {
        fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
            self.0 = true;
        }
        fn visit_expr_method_call(&mut self, mc: &'ast ExprMethodCall) {
            let m = mc.method.to_string();
            if m.contains("unchecked") {
                self.0 = true;
            }
            visit::visit_expr_method_call(self, mc);
        }
        fn visit_expr_binary(&mut self, b: &'ast ExprBinary) {
            if matches!(b.op, BinOp::Div(_) | BinOp::Rem(_)) {
                self.0 = true;
            }
            visit::visit_expr_binary(self, b);
        }
        fn visit_expr_index(&mut self, i: &'ast ExprIndex) {
            self.0 = true;
            visit::visit_expr_index(self, i);
        }
    }
    let mut d = Detector(false);
    d.visit_block(block);
    d.0
}

#[allow(clippy::too_many_arguments)]
fn analyze_fn_item(
    qualified_name: String,
    fn_ident: &str,
    sig: &syn::Signature,
    block: &Block,
    locator: &mut LineLocator<'_>,
    functions_analyzed: &mut Vec<String>,
    sites: &mut Vec<SafetySite>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    functions_analyzed.push(qualified_name.clone());
    let fn_line = locator.find_fn_line(fn_ident);

    if sig.abi.is_some() {
        refusals.push(format!(
            "function `{qualified_name}` declares an extern ABI (FFI is outside Stage-1 safety scope)"
        ));
    }

    let mut analyzer = FnAnalyzer {
        fn_name: qualified_name,
        fn_line,
        locator,
        vars: BTreeMap::new(),
        ssa_counters: BTreeMap::new(),
        domain_hyps: Vec::new(),
        path_hyps: Vec::new(),
        sites,
        refusals,
        site_counter,
        in_unsafe_block: false,
    };

    for input in &sig.inputs {
        if let FnArg::Typed(pt) = input {
            if let Some(name) = pat_ident(&pt.pat) {
                analyzer.bind_param(name, &pt.ty);
            }
        }
    }

    analyzer.walk_block(block);
}

fn walk_items(
    items: &[Item],
    prefix: &str,
    locator: &mut LineLocator<'_>,
    functions_analyzed: &mut Vec<String>,
    sites: &mut Vec<SafetySite>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    for item in items {
        match item {
            Item::Fn(f) => {
                let ident = f.sig.ident.to_string();
                let qname = if prefix.is_empty() {
                    ident.clone()
                } else {
                    format!("{prefix}::{ident}")
                };
                analyze_fn_item(
                    qname,
                    &ident,
                    &f.sig,
                    &f.block,
                    locator,
                    functions_analyzed,
                    sites,
                    refusals,
                    site_counter,
                );
            }
            Item::Impl(imp) => {
                let self_name = match imp.self_ty.as_ref() {
                    Type::Path(tp) => tp
                        .path
                        .segments
                        .last()
                        .map(|s| s.ident.to_string())
                        .unwrap_or_else(|| "Impl".to_string()),
                    _ => "Impl".to_string(),
                };
                let impl_prefix = if prefix.is_empty() {
                    self_name
                } else {
                    format!("{prefix}::{self_name}")
                };
                for ii in &imp.items {
                    if let ImplItem::Fn(m) = ii {
                        let ident = m.sig.ident.to_string();
                        let qname = format!("{impl_prefix}::{ident}");
                        analyze_fn_item(
                            qname,
                            &ident,
                            &m.sig,
                            &m.block,
                            locator,
                            functions_analyzed,
                            sites,
                            refusals,
                            site_counter,
                        );
                    }
                }
            }
            Item::Mod(m) => {
                if let Some((_, content)) = &m.content {
                    let mod_prefix = if prefix.is_empty() {
                        m.ident.to_string()
                    } else {
                        format!("{prefix}::{}", m.ident)
                    };
                    walk_items(
                        content,
                        &mod_prefix,
                        locator,
                        functions_analyzed,
                        sites,
                        refusals,
                        site_counter,
                    );
                }
            }
            Item::ForeignMod(_) => {
                refusals.push("extern FFI block is outside Stage-1 safety scope".into());
            }
            Item::Union(u) => {
                refusals.push(format!(
                    "union `{}` is outside Stage-1 safety scope",
                    u.ident
                ));
            }
            Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::None) => {
                refusals.push(format!(
                    "mutable static `{}` is outside Stage-1 safety scope",
                    s.ident
                ));
            }
            Item::Macro(im) => {
                let name = im
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
                    refusals.push(format!(
                        "top-level inline assembly macro `{name}!` is outside Stage-1 safety scope"
                    ));
                }
            }
            _ => {}
        }
    }
}

/// Extract Stage-1 Rust `unsafe` / arithmetic safety obligations from Rust `source` using `syn 2`.
///
/// Never approximates unsupported constructs: raw pointers, `transmute`, inline `asm!`, FFI
/// `extern` blocks, unions, mutable statics, and unbounded `unsafe` loops are explicitly refused
/// in [`SafetyExtraction::refusals`].
pub fn extract_rust_safety_obligations(source: &str) -> SafetyExtraction {
    let assumptions = stage1_rust_assumptions();
    let file = match syn::parse_file(source) {
        Ok(f) => f,
        Err(err) => {
            return SafetyExtraction {
                functions_analyzed: Vec::new(),
                sites: Vec::new(),
                refusals: vec![format!("failed to parse Rust source: {err}")],
                assumptions,
            };
        }
    };

    let mut locator = LineLocator::new(source);
    let mut functions_analyzed = Vec::new();
    let mut sites = Vec::new();
    let mut refusals = Vec::new();
    let mut site_counter = 0usize;

    walk_items(
        &file.items,
        "",
        &mut locator,
        &mut functions_analyzed,
        &mut sites,
        &mut refusals,
        &mut site_counter,
    );

    // Deduplicate refusal messages deterministically while preserving order.
    let mut seen_refusals = BTreeSet::new();
    refusals.retain(|r| seen_refusals.insert(r.clone()));

    SafetyExtraction {
        functions_analyzed,
        sites,
        refusals,
        assumptions,
    }
}

/// Prove a single Stage-1 safety [`Goal`] using `gdp-wired-solver` and independently verify the
/// proof tree in `gdp-wired-kernel::check`.
pub fn prove_safety_goal(goal: &Goal) -> Verdict {
    prove_qf_goal(goal)
}

/// Extract Stage-1 Rust safety obligations from `source` and verify every site using `prove_goal`.
///
/// Fails closed:
/// - Any refusal in [`SafetyExtraction::refusals`] prevents `all_proven` from being `true`.
/// - A site is marked [`SiteStatus::Proven`] only when `verdict.proven && verdict.checked`.
/// - Any site with `stuck == Some("sat")` is marked [`SiteStatus::Broken`] and carries a
///   [`MiriReplayPlan`] with its counterexample witness.
pub fn check_rust_safety_with(
    source: &str,
    prove_goal: impl Fn(&Goal) -> Verdict,
) -> SafetyReport {
    let extraction = extract_rust_safety_obligations(source);
    let mut results = Vec::with_capacity(extraction.sites.len());

    for site in extraction.sites {
        let verdict = prove_goal(&site.obligation_goal);
        let (status, miri_plan) = if verdict.proven && verdict.checked {
            (SiteStatus::Proven, None)
        } else if verdict.stuck.as_deref() == Some("sat") {
            let wit = verdict.witness.clone().unwrap_or_default();
            let plan = MiriReplayPlan::build_for_site(&site, &wit);
            (SiteStatus::Broken, Some(plan))
        } else if verdict.stuck.as_deref() == Some("refused") {
            (SiteStatus::Refused, None)
        } else {
            (SiteStatus::Unproven, None)
        };
        results.push(SiteCheckResult {
            site,
            status,
            verdict: Some(verdict),
            miri_plan,
        });
    }

    let all_proven = extraction.refusals.is_empty()
        && results.iter().all(|r| r.status == SiteStatus::Proven);

    SafetyReport {
        functions_analyzed: extraction.functions_analyzed,
        results,
        refusals: extraction.refusals,
        assumptions: extraction.assumptions,
        all_proven,
    }
}

/// Convenience entry point running [`check_rust_safety_with`] using the built-in kernel-checked
/// [`prove_safety_goal`] prover.
pub fn check_rust_safety(source: &str) -> SafetyReport {
    check_rust_safety_with(source, prove_safety_goal)
}
