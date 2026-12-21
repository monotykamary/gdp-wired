//! Zero-runtime-overhead proof-carrying `unsafe` primitives.
//!
//! Unlike [`crate::unsafe_safety::RingBuffer`] (which steps a live `Gate`/`Env`/`BTreeMap` on
//! every operation as an executable reference), every primitive in this module verifies its
//! formal machine invariants or bit-vector theorem **once at construction time** (cached via
//! `OnceLock` or checked via a caller-supplied [`ProofVerifier`]) and runs **zero** `Gate`,
//! `Guard`, `Env`, or `BTreeMap` code on hot paths (`push`, `pop`, `peek`, `get`, `insert`,
//! `remove`).
//!
//! ## Primitives
//! 1. [`FastRingBuffer<T>`]: fixed-capacity ring buffer backed by
//!    [`crate::unsafe_safety::ring_buffer_machine`], verified via `gdp-wired-kernel::check_laws`.
//! 2. [`PowerOfTwoRingBuffer<T>`]: power-of-two ring buffer backed by BOTH
//!    [`ring_buffer_machine`] AND a 32-bit RUP-kernel-verified bit-vector theorem
//!    [`power_of_two_mask_bv_claim`] proving `(cap > 0 && (cap & (cap - 1)) == 0) => (idx & (cap - 1)) < cap`.
//! 3. [`VerifiedSmallVec<T, N>`]: stack-allocated `[MaybeUninit<T>; N]` vector backed by
//!    [`small_vec_machine`] with ghost map `init: Map<Nat, Nat>`, unwind-safe
//!    [`VerifiedSmallVec::extend_from_iter`], and exact [`Drop`].
//! 4. [`VerifiedSlab<T>`]: fixed-capacity O(1) index arena backed by [`slab_machine`] proving
//!    `live <= cap`, `forall s: occupied[s] <= 1`, and `slot < cap` on access, with exact [`Drop`].

use crate::authz::prove_machine_laws;
use crate::unsafe_safety::ring_buffer_machine;
use gdp_wired_gdp::{ProofVerifier, Unproven};
use gdp_wired_ir::{
    Law, Machine, RuleBuilder, SAFE_MAX, StepLaw, Term, Verdict, WorkBudget, all, when,
};
use gdp_wired_solver::{
    BvCond, BvExpr, BvVerdict, ProveOptions, prove_bv_law, prove_laws, prove_step_laws,
};
use std::fmt;
use std::mem::MaybeUninit;
use std::sync::OnceLock;

const SAFE_MAX_U64: u64 = SAFE_MAX as u64;

const SMALL_VEC_OP_PUSH: u64 = 0;
const SMALL_VEC_OP_POP: u64 = 1;
const SMALL_VEC_OP_READ: u64 = 2;
const SMALL_VEC_OP_CLEAR: u64 = 3;

const SLAB_OP_INSERT: u64 = 0;
const SLAB_OP_REMOVE: u64 = 1;
const SLAB_OP_GET: u64 = 2;

#[inline]
fn refused(what: &str, why: impl Into<String>) -> Unproven {
    Unproven::new(
        what,
        Verdict::failed(None, "refused", Some(why.into()), None),
    )
}

#[inline]
#[allow(clippy::result_large_err)]
fn require_checked_verdict(what: &str, verdict: Verdict) -> Result<(), Unproven> {
    if verdict.proven && verdict.checked && verdict.assumes.is_empty() {
        Ok(())
    } else {
        Err(Unproven::new(what, verdict))
    }
}

// =================================================================================================
// Cached Kernel-Verified Proofs (Computed Once Per Process)
// =================================================================================================

fn cached_fast_ring_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws) = ring_buffer_machine();
        prove_machine_laws(&m, &laws)
    })
}

fn cached_pow2_mask_bv_verdict() -> &'static BvVerdict {
    static VERDICT: OnceLock<BvVerdict> = OnceLock::new();
    VERDICT.get_or_init(verify_power_of_two_mask_bv)
}

fn cached_small_vec_parametric_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(|| {
        let (m, laws, step_laws) = small_vec_parametric_machine();
        let mut opts = ProveOptions::default();
        prove_step_laws(&m, &laws, &step_laws, &mut opts)
    })
}

fn cached_slab_verdict() -> &'static Verdict {
    static VERDICT: OnceLock<Verdict> = OnceLock::new();
    VERDICT.get_or_init(verify_slab_machine)
}

// =================================================================================================
// 1. FastRingBuffer<T>
// =================================================================================================

/// Zero-runtime-overhead fixed-capacity ring buffer backed by [`ring_buffer_machine`]
/// (kernel-verified once via `OnceLock` or a caller-supplied [`ProofVerifier`]).
///
/// Hot paths (`push`, `pop`, `peek`) perform zero `Gate`, `Env`, or `BTreeMap` work and use
/// branchless modular wraparound matching `ring_buffer_machine()` 1-for-1.
pub struct FastRingBuffer<T> {
    buf: Box<[MaybeUninit<T>]>,
    cap: usize,
    head: usize,
    tail: usize,
    len: usize,
}

impl<T> FastRingBuffer<T> {
    /// Construct a kernel-verified [`FastRingBuffer<T>`] with fixed `capacity >= 1`.
    ///
    /// # Panics
    /// Panics if `capacity == 0` or kernel verification fails. Use [`FastRingBuffer::try_new`]
    /// for fallible construction.
    pub fn new(capacity: usize) -> Self {
        Self::try_new(capacity).expect("FastRingBuffer::new requires capacity >= 1")
    }

    /// Fallibly construct a [`FastRingBuffer<T>`], refusing `capacity == 0` or any unchecked
    /// verdict fail-closed.
    #[allow(clippy::result_large_err)]
    pub fn try_new(capacity: usize) -> Result<Self, Unproven> {
        Self::validate_capacity(capacity)?;
        require_checked_verdict("FastRingBuffer", cached_fast_ring_verdict().clone())?;
        Ok(Self::alloc(capacity))
    }

    /// Construct a [`FastRingBuffer<T>`] verified fresh by a caller-supplied [`ProofVerifier`].
    #[allow(clippy::result_large_err)]
    pub fn try_new_with_verifier<V: ProofVerifier + ?Sized>(
        capacity: usize,
        verifier: &V,
    ) -> Result<Self, Unproven> {
        Self::validate_capacity(capacity)?;
        let (m, laws) = ring_buffer_machine();
        let verdict = verifier.verify_laws(&m, &laws);
        require_checked_verdict("FastRingBuffer", verdict)?;
        Ok(Self::alloc(capacity))
    }

    #[allow(clippy::result_large_err)]
    fn validate_capacity(capacity: usize) -> Result<(), Unproven> {
        if capacity == 0 {
            return Err(refused(
                "FastRingBuffer",
                "capacity must be >= 1 (violates ring_buffer_machine precondition `cap >= 1`)",
            ));
        }
        if (capacity as u64) > SAFE_MAX_U64 {
            return Err(refused(
                "FastRingBuffer",
                "capacity exceeds safe integer bound 2^53 - 1",
            ));
        }
        Ok(())
    }

    fn alloc(capacity: usize) -> Self {
        let mut vec = Vec::with_capacity(capacity);
        vec.resize_with(capacity, MaybeUninit::uninit);
        Self {
            buf: vec.into_boxed_slice(),
            cap: capacity,
            head: 0,
            tail: 0,
            len: 0,
        }
    }

    /// Push `value` onto the back of the ring buffer, returning `Err(value)` if full.
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), T> {
        if self.len == self.cap {
            return Err(value);
        }
        let idx = self.tail;
        // SAFETY: `ring_buffer_machine()` is kernel-verified to maintain `len <= cap`,
        // `tail < cap == self.buf.len()`, and `(head + len == tail) || (head + len == tail + cap)`.
        // Because `self.len < self.cap`, slot `idx` is strictly in bounds and uninitialized.
        unsafe {
            self.buf.get_unchecked_mut(idx).write(value);
        }
        let next = idx + 1;
        self.tail = if next == self.cap { 0 } else { next };
        self.len += 1;
        Ok(())
    }

    /// Pop the front element from the ring buffer, returning `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let idx = self.head;
        let next = idx + 1;
        self.head = if next == self.cap { 0 } else { next };
        self.len -= 1;
        // SAFETY: `ring_buffer_machine()` is kernel-verified to maintain
        // `head < cap == self.buf.len()` and initialized elements at `[head, head + len) mod cap`.
        // Advancing `head` and decrementing `len` before returning transfers ownership cleanly so
        // slot `idx` is never read or dropped again.
        Some(unsafe { self.buf.get_unchecked(idx).assume_init_read() })
    }

    /// Borrow the front element without removing it, returning `None` if empty.
    #[inline]
    pub fn peek(&self) -> Option<&T> {
        if self.len == 0 {
            return None;
        }
        // SAFETY: `head < cap == self.buf.len()` and `len > 0` guarantees slot `head` holds an
        // initialized `T` for the lifetime of `&self`.
        Some(unsafe { self.buf.get_unchecked(self.head).assume_init_ref() })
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

impl<T> Drop for FastRingBuffer<T> {
    fn drop(&mut self) {
        // Drain every live element through `pop()` so every initialized `T` is dropped exactly
        // once and uninitialized slots are never touched.
        while self.pop().is_some() {}
    }
}

impl<T> fmt::Debug for FastRingBuffer<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FastRingBuffer")
            .field("cap", &self.cap)
            .field("head", &self.head)
            .field("tail", &self.tail)
            .field("len", &self.len)
            .finish()
    }
}

// =================================================================================================
// 2. PowerOfTwoRingBuffer<T> (RUP-Certified 32-bit Bit-Vector Mask Theorem)
// =================================================================================================

/// Build the 32-bit bit-vector safety claim for power-of-two bitmask indexing:
///
/// `(cap > 0 && (cap & (cap - 1)) == 0) => (idx & (cap - 1)) < cap`.
pub fn power_of_two_mask_bv_claim() -> BvCond {
    let cap = BvExpr::u32_var("cap");
    let idx = BvExpr::u32_var("idx");
    let zero = BvExpr::konst(0, 32);
    let one = BvExpr::konst(1, 32);
    let mask = BvExpr::sub(cap.clone(), one);

    let is_pow2 = BvCond::and(
        BvCond::ugt(cap.clone(), zero.clone()),
        BvCond::eq(BvExpr::bit_and(cap.clone(), mask.clone()), zero),
    );
    let masked_in_bounds = BvCond::ult(BvExpr::bit_and(idx, mask), cap);
    BvCond::implies(is_pow2, masked_in_bounds)
}

/// Prove [`power_of_two_mask_bv_claim`] via `gdp_wired_solver::prove_bv_law`, which mandates
/// independent RUP proof verification by `gdp_wired_kernel::rup::check_rup`.
pub fn verify_power_of_two_mask_bv() -> BvVerdict {
    let claim = power_of_two_mask_bv_claim();
    let mut budget = WorkBudget::unlimited();
    prove_bv_law("power_of_two_mask_in_bounds", &claim, true, &mut budget)
}

/// Zero-runtime-overhead power-of-two ring buffer using bitwise `& mask` indexing certified by
/// BOTH [`verify_power_of_two_mask_bv`] (RUP-kernel-checked 32-bit BV theorem) and
/// [`ring_buffer_machine`] (kernel-checked inductive wraparound invariants).
pub struct PowerOfTwoRingBuffer<T> {
    buf: Box<[MaybeUninit<T>]>,
    cap: usize,
    mask: usize,
    head: usize,
    tail: usize,
    len: usize,
}

impl<T> PowerOfTwoRingBuffer<T> {
    /// Construct a kernel-verified [`PowerOfTwoRingBuffer<T>`] with power-of-two `capacity >= 1`.
    ///
    /// # Panics
    /// Panics if `capacity` is not a 32-bit power of two (`capacity == 0`, not a power of two, or
    /// `> 2^31`) or if verification fails. Use [`PowerOfTwoRingBuffer::try_new`] for fallible
    /// construction.
    pub fn new(capacity: usize) -> Self {
        Self::try_new(capacity)
            .expect("PowerOfTwoRingBuffer::new requires power-of-two capacity >= 1")
    }

    /// Fallibly construct a [`PowerOfTwoRingBuffer<T>`], verifying both the 32-bit RUP bit-vector
    /// mask theorem and [`ring_buffer_machine`].
    #[allow(clippy::result_large_err)]
    pub fn try_new(capacity: usize) -> Result<Self, Unproven> {
        Self::validate_capacity(capacity)?;
        Self::require_bv_proven()?;
        require_checked_verdict("PowerOfTwoRingBuffer", cached_fast_ring_verdict().clone())?;
        Ok(Self::alloc(capacity))
    }

    /// Construct a [`PowerOfTwoRingBuffer<T>`] verifying [`ring_buffer_machine`] through a
    /// caller-supplied [`ProofVerifier`] alongside the RUP-checked BV mask theorem.
    #[allow(clippy::result_large_err)]
    pub fn try_new_with_verifier<V: ProofVerifier + ?Sized>(
        capacity: usize,
        verifier: &V,
    ) -> Result<Self, Unproven> {
        Self::validate_capacity(capacity)?;
        Self::require_bv_proven()?;
        let (m, laws) = ring_buffer_machine();
        let verdict = verifier.verify_laws(&m, &laws);
        require_checked_verdict("PowerOfTwoRingBuffer", verdict)?;
        Ok(Self::alloc(capacity))
    }

    #[allow(clippy::result_large_err)]
    fn validate_capacity(capacity: usize) -> Result<(), Unproven> {
        if capacity == 0 || !capacity.is_power_of_two() {
            return Err(refused(
                "PowerOfTwoRingBuffer",
                format!("capacity {capacity} must be a non-zero power of two"),
            ));
        }
        if u32::try_from(capacity).is_err() {
            return Err(refused(
                "PowerOfTwoRingBuffer",
                format!("capacity {capacity} exceeds 32-bit BV proof domain"),
            ));
        }
        Ok(())
    }

    #[allow(clippy::result_large_err)]
    fn require_bv_proven() -> Result<(), Unproven> {
        match cached_pow2_mask_bv_verdict() {
            BvVerdict::Proven {
                checked: true,
                rup_steps,
                ..
            } if *rup_steps > 0 => Ok(()),
            other => Err(refused(
                "PowerOfTwoRingBuffer",
                format!("32-bit BV mask theorem not kernel-verified: {other:?}"),
            )),
        }
    }

    fn alloc(capacity: usize) -> Self {
        let mut vec = Vec::with_capacity(capacity);
        vec.resize_with(capacity, MaybeUninit::uninit);
        Self {
            buf: vec.into_boxed_slice(),
            cap: capacity,
            mask: capacity - 1,
            head: 0,
            tail: 0,
            len: 0,
        }
    }

    /// Push `value` onto the back of the ring buffer, returning `Err(value)` if full.
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), T> {
        if self.len == self.cap {
            return Err(value);
        }
        let idx = self.tail & self.mask;
        // SAFETY: `verify_power_of_two_mask_bv()` is RUP-kernel-verified to prove
        // `(cap > 0 && (cap & (cap - 1)) == 0) => (idx & (cap - 1)) < cap`, guaranteeing
        // `idx < self.cap == self.buf.len()`. Combined with `ring_buffer_machine()`,
        // `self.len < self.cap` guarantees slot `idx` is currently uninitialized.
        unsafe {
            self.buf.get_unchecked_mut(idx).write(value);
        }
        self.tail = self.tail.wrapping_add(1) & self.mask;
        self.len += 1;
        Ok(())
    }

    /// Pop the front element from the ring buffer, returning `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let idx = self.head & self.mask;
        self.head = self.head.wrapping_add(1) & self.mask;
        self.len -= 1;
        // SAFETY: `verify_power_of_two_mask_bv()` proves `idx < self.cap == self.buf.len()`,
        // and `self.len > 0` before decrementing guarantees slot `idx` holds an initialized `T`.
        Some(unsafe { self.buf.get_unchecked(idx).assume_init_read() })
    }

    /// Borrow the front element without removing it, returning `None` if empty.
    #[inline]
    pub fn peek(&self) -> Option<&T> {
        if self.len == 0 {
            return None;
        }
        let idx = self.head & self.mask;
        // SAFETY: `verify_power_of_two_mask_bv()` proves `idx < self.cap == self.buf.len()`,
        // and `self.len > 0` guarantees slot `idx` is initialized for `&self`.
        Some(unsafe { self.buf.get_unchecked(idx).assume_init_ref() })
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

impl<T> Drop for PowerOfTwoRingBuffer<T> {
    fn drop(&mut self) {
        while self.pop().is_some() {}
    }
}

impl<T> fmt::Debug for PowerOfTwoRingBuffer<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PowerOfTwoRingBuffer")
            .field("cap", &self.cap)
            .field("mask", &self.mask)
            .field("head", &self.head)
            .field("tail", &self.tail)
            .field("len", &self.len)
            .finish()
    }
}

// =================================================================================================
// 3. VerifiedSmallVec<T, const N: usize>
// =================================================================================================

fn build_small_vec_machine(cap: Option<u64>) -> (Machine, Vec<Law>, Vec<StepLaw>) {
    let name = match cap {
        Some(c) => format!("verified_small_vec_{c}"),
        None => "verified_small_vec".to_string(),
    };
    let mut rb = RuleBuilder::new(name);
    let cap_term = match cap {
        Some(c) => Term::konst(c),
        None => rb.param("cap"),
    };

    let op = rb.input("op");
    let idx = rb.input("idx");
    rb.assume(op.at_most(SMALL_VEC_OP_CLEAR));

    let len = rb.state("len", 0u64);
    let init = rb.map("init", 0);

    let do_push = rb.flag(
        "do_push",
        op.eq_to(SMALL_VEC_OP_PUSH).and(len.lt(cap_term.clone())),
    );
    let do_pop = rb.flag("do_pop", op.eq_to(SMALL_VEC_OP_POP).and(len.gt(0u64)));
    let do_read = rb.flag("do_read", op.eq_to(SMALL_VEC_OP_READ).and(idx.lt(&len)));
    let do_clear = rb.flag("do_clear", op.eq_to(SMALL_VEC_OP_CLEAR));

    rb.set_state(
        &len,
        when(
            do_push.clone(),
            len.clone() + 1,
            when(
                do_pop.clone(),
                len.clone() - 1,
                when(do_clear.clone(), 0u64, len.clone()),
            ),
        ),
    );

    let k = Term::var("k");
    rb.set_map(init.set_each(
        "k",
        when(
            do_push.clone().and(k.eq_to(&len)),
            1u64,
            when(
                do_pop.clone().and((k.clone() + 1).eq_to(&len)),
                0u64,
                when(do_clear, 0u64, init.at(&k)),
            ),
        ),
    ));

    let i = Term::var("i");
    let laws = vec![
        rb.law("len_le_cap", len.at_most(cap_term.clone())),
        rb.forall_law(
            "prefix_initialized",
            "i",
            i.lt(&len).implies(init.at(&i).eq_to(1u64)),
        ),
        rb.forall_law(
            "suffix_uninitialized",
            "i",
            i.at_least(&len).implies(init.at(&i).eq_to(0u64)),
        ),
    ];

    let step_laws = vec![
        rb.step_law(
            "read_in_bounds_and_init",
            Some(do_read),
            idx.lt(&len).and(init.at(&idx).eq_to(1u64)),
        ),
        rb.step_law(
            "push_writes_uninit_slot",
            Some(do_push),
            len.lt(cap_term).and(init.at(&len).eq_to(0u64)),
        ),
        rb.step_law(
            "pop_reads_init_slot",
            Some(do_pop),
            len.gt(0u64).and(init.at(len.clone() - 1).eq_to(1u64)),
        ),
    ];

    (rb.build(), laws, step_laws)
}

fn small_vec_parametric_machine() -> (Machine, Vec<Law>, Vec<StepLaw>) {
    build_small_vec_machine(None)
}

/// Export the verified `VerifiedSmallVec` state machine for fixed capacity `cap`, using ghost map
/// `init: Map<Nat, Nat> = 0` to prove:
/// - `len <= cap`,
/// - `forall i: (i < len => init[i] == 1)`,
/// - `forall i: (i >= len => init[i] == 0)`,
/// - plus step laws certifying that `read` and `pop` only access initialized slots and `push`
///   only writes uninitialized in-bounds slots.
pub fn small_vec_machine(cap: u64) -> (Machine, Vec<Law>, Vec<StepLaw>) {
    build_small_vec_machine(Some(cap))
}

/// Prove [`small_vec_machine`] for `cap` through `gdp_wired_solver::prove_step_laws` and
/// independently verify the assembled proof in `gdp_wired_kernel::check_step_laws`.
pub fn verify_small_vec_machine(cap: u64) -> Verdict {
    let (m, laws, step_laws) = small_vec_machine(cap);
    let mut opts = ProveOptions::default();
    prove_step_laws(&m, &laws, &step_laws, &mut opts)
}

/// Stack-allocated fixed-capacity vector (`[MaybeUninit<T>; N]`) backed by kernel-verified
/// [`small_vec_machine`] prefix-initialization invariants.
///
/// Zero runtime verification overhead on hot paths; [`VerifiedSmallVec::extend_from_iter`] is
/// unwind-safe (updating `len` strictly after initializing each slot), and [`Drop`] drops every
/// initialized element exactly once.
pub struct VerifiedSmallVec<T, const N: usize> {
    buf: [MaybeUninit<T>; N],
    len: usize,
}

impl<T, const N: usize> VerifiedSmallVec<T, N> {
    /// Construct an empty, kernel-verified [`VerifiedSmallVec<T, N>`].
    ///
    /// # Panics
    /// Panics if `N` exceeds `SAFE_MAX` or kernel verification fails.
    pub fn new() -> Self {
        Self::try_new().expect("VerifiedSmallVec::new failed kernel verification")
    }

    /// Fallibly construct an empty [`VerifiedSmallVec<T, N>`] using the process-cached
    /// kernel-checked verdict for the parametric `small_vec_machine`.
    #[allow(clippy::result_large_err)]
    pub fn try_new() -> Result<Self, Unproven> {
        Self::validate_cap()?;
        require_checked_verdict(
            "VerifiedSmallVec",
            cached_small_vec_parametric_verdict().clone(),
        )?;
        Ok(Self::empty_unverified())
    }

    /// Construct a [`VerifiedSmallVec<T, N>`] verified fresh by a caller-supplied
    /// [`ProofVerifier`].
    #[allow(clippy::result_large_err)]
    pub fn try_new_with_verifier<V: ProofVerifier + ?Sized>(verifier: &V) -> Result<Self, Unproven> {
        Self::validate_cap()?;
        let (m, laws, step_laws) = small_vec_machine(N as u64);
        let verdict = verifier.verify_steps(&m, &laws, &step_laws);
        require_checked_verdict("VerifiedSmallVec", verdict)?;
        Ok(Self::empty_unverified())
    }

    #[allow(clippy::result_large_err)]
    fn validate_cap() -> Result<(), Unproven> {
        if (N as u64) > SAFE_MAX_U64 {
            return Err(refused(
                "VerifiedSmallVec",
                "const capacity N exceeds safe integer bound 2^53 - 1",
            ));
        }
        Ok(())
    }

    #[inline]
    fn empty_unverified() -> Self {
        Self {
            buf: [const { MaybeUninit::uninit() }; N],
            len: 0,
        }
    }

    /// Push `value` onto the back of the vector, returning `Err(value)` if full (`len == N`).
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), T> {
        if self.len == N {
            return Err(value);
        }
        let idx = self.len;
        // SAFETY: `small_vec_machine` is kernel-verified to preserve `len <= N` and
        // `forall i >= len: init[i] == 0`. Because `idx == self.len < N`, slot `idx` is strictly
        // in bounds and uninitialized. `self.len` is incremented only after writing `value`.
        unsafe {
            self.buf.get_unchecked_mut(idx).write(value);
        }
        self.len = idx + 1;
        Ok(())
    }

    /// Pop the last element from the vector, returning `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let idx = self.len - 1;
        self.len = idx;
        // SAFETY: `small_vec_machine` proves `len <= N` and `init[len - 1] == 1` whenever
        // `len > 0`. Decrementing `self.len` before reading transfers ownership cleanly so slot
        // `idx` is never read or dropped twice (even if the caller panics while dropping `T`).
        Some(unsafe { self.buf.get_unchecked(idx).assume_init_read() })
    }

    /// Borrow element `idx` if `idx < self.len()`.
    #[inline]
    pub fn get(&self, idx: usize) -> Option<&T> {
        if idx >= self.len {
            return None;
        }
        // SAFETY: `small_vec_machine` proves `idx < len => idx < N && init[idx] == 1`.
        Some(unsafe { self.buf.get_unchecked(idx).assume_init_ref() })
    }

    /// Mutably borrow element `idx` if `idx < self.len()`.
    #[inline]
    pub fn get_mut(&mut self, idx: usize) -> Option<&mut T> {
        if idx >= self.len {
            return None;
        }
        // SAFETY: `small_vec_machine` proves `idx < len => idx < N && init[idx] == 1`, and
        // `&mut self` guarantees exclusive mutable access.
        Some(unsafe { self.buf.get_unchecked_mut(idx).assume_init_mut() })
    }

    /// View the initialized prefix `[0..self.len())` as a shared slice `&[T]`.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: `small_vec_machine` proves `len <= N` and `forall i < len: init[i] == 1`.
        // `MaybeUninit<T>` is `#[repr(transparent)]` over `T`, so the prefix of length `self.len`
        // is a valid, contiguous, initialized `[T]`.
        unsafe { std::slice::from_raw_parts(self.buf.as_ptr().cast::<T>(), self.len) }
    }

    /// View the initialized prefix `[0..self.len())` as a mutable slice `&mut [T]`.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: `small_vec_machine` proves `len <= N` and `forall i < len: init[i] == 1`, and
        // `&mut self` guarantees exclusive access to the initialized prefix.
        unsafe { std::slice::from_raw_parts_mut(self.buf.as_mut_ptr().cast::<T>(), self.len) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        N
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.len == N
    }

    /// Drop every initialized element and reset `len` to `0`.
    pub fn clear(&mut self) {
        while self.pop().is_some() {}
    }

    /// Append items from `iter` up to remaining capacity, returning the number of items pushed.
    ///
    /// **Unwind-safe**: `self.len` is updated strictly *after* writing each element into its
    /// `MaybeUninit<T>` slot. If `iter.next()` panics midway through, `self.len` equals the exact
    /// number of initialized elements, so [`Drop`] drops every initialized element once and never
    /// touches any uninitialized slot.
    pub fn extend_from_iter<I: IntoIterator<Item = T>>(&mut self, iter: I) -> usize {
        let mut added = 0usize;
        let mut it = iter.into_iter();
        while self.len < N {
            let Some(item) = it.next() else {
                break;
            };
            let idx = self.len;
            // SAFETY: `idx == self.len < N` and `small_vec_machine` proves `init[idx] == 0`.
            // Writing `item` before advancing `self.len` maintains the prefix-initialized
            // invariant across any panic in subsequent `it.next()` calls.
            unsafe {
                self.buf.get_unchecked_mut(idx).write(item);
            }
            self.len = idx + 1;
            added += 1;
        }
        added
    }
}

impl<T, const N: usize> Default for VerifiedSmallVec<T, N> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const N: usize> Drop for VerifiedSmallVec<T, N> {
    fn drop(&mut self) {
        while self.pop().is_some() {}
    }
}

impl<T, const N: usize> fmt::Debug for VerifiedSmallVec<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedSmallVec")
            .field("len", &self.len)
            .field("capacity", &N)
            .finish()
    }
}

// =================================================================================================
// 4. VerifiedSlab<T>
// =================================================================================================

/// Export the verified `VerifiedSlab` state machine and its inductive safety laws:
/// - `live <= cap`,
/// - `forall s: occupied[s] <= 1`,
/// - `forall s: s >= cap => occupied[s] == 0`,
/// - `bad_access == 0` (every `insert`, `remove`, and `get` satisfies `slot < cap` and exact
///   occupancy preconditions).
pub fn slab_machine() -> (Machine, Vec<Law>) {
    let mut rb = RuleBuilder::new("verified_slab");
    let cap = rb.param("cap");
    let op = rb.input("op");
    let slot = rb.input("slot");
    rb.assume(op.at_most(SLAB_OP_GET));

    let live = rb.state("live", 0u64);
    let bad_access = rb.state("bad_access", 0u64);
    let occupied = rb.map("occupied", 0);

    let do_insert = rb.flag(
        "do_insert",
        op.eq_to(SLAB_OP_INSERT)
            .and(slot.lt(&cap))
            .and(live.lt(&cap))
            .and(occupied.at(&slot).eq_to(0u64)),
    );
    let do_remove = rb.flag(
        "do_remove",
        op.eq_to(SLAB_OP_REMOVE)
            .and(slot.lt(&cap))
            .and(live.gt(0u64))
            .and(occupied.at(&slot).eq_to(1u64)),
    );
    let do_get = rb.flag(
        "do_get",
        op.eq_to(SLAB_OP_GET)
            .and(slot.lt(&cap))
            .and(occupied.at(&slot).eq_to(1u64)),
    );

    rb.set_state(
        &live,
        when(
            do_insert.clone(),
            live.clone() + 1,
            when(do_remove.clone(), live.clone() - 1, live.clone()),
        ),
    );

    rb.set_map(occupied.set(
        &slot,
        when(
            do_insert.clone(),
            1u64,
            when(do_remove.clone(), 0u64, occupied.at(&slot)),
        ),
    ));

    let access_ok = all([
        do_insert
            .implies(slot.lt(&cap).and(occupied.at(&slot).eq_to(0u64))),
        do_remove
            .implies(slot.lt(&cap).and(occupied.at(&slot).eq_to(1u64))),
        do_get.implies(slot.lt(&cap).and(occupied.at(&slot).eq_to(1u64))),
    ]);
    rb.set_state(&bad_access, when(access_ok, bad_access.clone(), 1u64));

    let s = Term::var("s");
    let laws = vec![
        rb.law("live_le_cap", live.at_most(&cap)),
        rb.forall_law("occupied_at_most_one", "s", occupied.at(&s).at_most(1u64)),
        rb.forall_law(
            "out_of_bounds_unoccupied",
            "s",
            s.at_least(&cap).implies(occupied.at(&s).eq_to(0u64)),
        ),
        rb.law("access_in_bounds_and_valid", bad_access.eq_to(0u64)),
    ];

    (rb.build(), laws)
}

/// Prove [`slab_machine`] through `gdp_wired_solver::prove_laws` and independently verify the
/// resulting `LawsProof` in `gdp_wired_kernel::check_laws`.
pub fn verify_slab_machine() -> Verdict {
    let (m, laws) = slab_machine();
    let mut opts = ProveOptions::default();
    prove_laws(&m, &laws, &mut opts)
}

/// Fixed-capacity O(1) index-based arena backed by kernel-verified [`slab_machine`] invariants.
///
/// Tracks initialized slots via an explicit `occupied: Box<[bool]>` table and a pre-allocated
/// `free_list` of unoccupied indices `< cap`. Drops only occupied slots on [`Drop`].
pub struct VerifiedSlab<T> {
    slots: Box<[MaybeUninit<T>]>,
    occupied: Box<[bool]>,
    free_list: Vec<usize>,
    cap: usize,
    live: usize,
}

impl<T> VerifiedSlab<T> {
    /// Construct a kernel-verified [`VerifiedSlab<T>`] with fixed `capacity`.
    ///
    /// # Panics
    /// Panics if `capacity > SAFE_MAX` or kernel verification fails. Use
    /// [`VerifiedSlab::try_new`] for fallible construction.
    pub fn new(capacity: usize) -> Self {
        Self::try_new(capacity).expect("VerifiedSlab::new failed kernel verification")
    }

    /// Fallibly construct a [`VerifiedSlab<T>`] using the process-cached kernel-checked verdict
    /// for [`slab_machine`].
    #[allow(clippy::result_large_err)]
    pub fn try_new(capacity: usize) -> Result<Self, Unproven> {
        Self::validate_capacity(capacity)?;
        require_checked_verdict("VerifiedSlab", cached_slab_verdict().clone())?;
        Ok(Self::alloc(capacity))
    }

    /// Construct a [`VerifiedSlab<T>`] verified fresh by a caller-supplied [`ProofVerifier`].
    #[allow(clippy::result_large_err)]
    pub fn try_new_with_verifier<V: ProofVerifier + ?Sized>(
        capacity: usize,
        verifier: &V,
    ) -> Result<Self, Unproven> {
        Self::validate_capacity(capacity)?;
        let (m, laws) = slab_machine();
        let verdict = verifier.verify_laws(&m, &laws);
        require_checked_verdict("VerifiedSlab", verdict)?;
        Ok(Self::alloc(capacity))
    }

    #[allow(clippy::result_large_err)]
    fn validate_capacity(capacity: usize) -> Result<(), Unproven> {
        if (capacity as u64) > SAFE_MAX_U64 {
            return Err(refused(
                "VerifiedSlab",
                "capacity exceeds safe integer bound 2^53 - 1",
            ));
        }
        Ok(())
    }

    fn alloc(capacity: usize) -> Self {
        let mut slots = Vec::with_capacity(capacity);
        slots.resize_with(capacity, MaybeUninit::uninit);
        let occupied = vec![false; capacity].into_boxed_slice();
        // Pop from the back to allocate slots 0, 1, 2, ... in ascending order initially.
        let free_list: Vec<usize> = (0..capacity).rev().collect();
        Self {
            slots: slots.into_boxed_slice(),
            occupied,
            free_list,
            cap: capacity,
            live: 0,
        }
    }

    /// Insert `value` into a free slot, returning `Ok(slot_index)` or `Err(value)` if full.
    #[inline]
    pub fn insert(&mut self, value: T) -> Result<usize, T> {
        let Some(slot) = self.free_list.pop() else {
            return Err(value);
        };
        debug_assert!(slot < self.cap && !self.occupied[slot]);
        // SAFETY: `free_list` contains every unoccupied index strictly less than
        // `self.cap == self.slots.len() == self.occupied.len()` at most once. Writing `value`
        // before setting `occupied[slot] = true` preserves the `slab_machine()` invariant that
        // every occupied slot is initialized.
        unsafe {
            self.slots.get_unchecked_mut(slot).write(value);
            *self.occupied.get_unchecked_mut(slot) = true;
        }
        self.live += 1;
        Ok(slot)
    }

    /// Borrow the value in `slot`, returning `None` if `slot >= capacity` or unoccupied.
    #[inline]
    pub fn get(&self, slot: usize) -> Option<&T> {
        if slot >= self.cap {
            return None;
        }
        // SAFETY: `slot < self.cap == self.occupied.len() == self.slots.len()`. When
        // `occupied[slot]` is true, `slab_machine()` guarantees `slots[slot]` is initialized.
        unsafe {
            if !*self.occupied.get_unchecked(slot) {
                return None;
            }
            Some(self.slots.get_unchecked(slot).assume_init_ref())
        }
    }

    /// Mutably borrow the value in `slot`, returning `None` if `slot >= capacity` or unoccupied.
    #[inline]
    pub fn get_mut(&mut self, slot: usize) -> Option<&mut T> {
        if slot >= self.cap {
            return None;
        }
        // SAFETY: `slot < self.cap == self.occupied.len() == self.slots.len()`, and `&mut self`
        // guarantees exclusive mutable access to `slots[slot]`.
        unsafe {
            if !*self.occupied.get_unchecked(slot) {
                return None;
            }
            Some(self.slots.get_unchecked_mut(slot).assume_init_mut())
        }
    }

    /// Remove and return the value stored in `slot`, returning `None` if `slot >= capacity` or
    /// unoccupied. The freed slot index is immediately available for reuse by [`VerifiedSlab::insert`].
    #[inline]
    pub fn remove(&mut self, slot: usize) -> Option<T> {
        if slot >= self.cap {
            return None;
        }
        // SAFETY: `slot < self.cap == self.occupied.len() == self.slots.len()`. Clearing
        // `occupied[slot]` and decrementing `live` before transferring ownership out of
        // `slots[slot]` prevents any double-drop even if the caller drops or panics on `T`.
        let value = unsafe {
            let occ = self.occupied.get_unchecked_mut(slot);
            if !*occ {
                return None;
            }
            *occ = false;
            self.live -= 1;
            self.slots.get_unchecked(slot).assume_init_read()
        };
        self.free_list.push(slot);
        Some(value)
    }

    /// Return `true` iff `slot < self.capacity()` and currently holds an initialized element.
    #[inline]
    pub fn contains(&self, slot: usize) -> bool {
        if slot >= self.cap {
            return false;
        }
        // SAFETY: `slot < self.cap == self.occupied.len()`.
        unsafe { *self.occupied.get_unchecked(slot) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.live
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.cap
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.live == self.cap
    }
}

impl<T> Drop for VerifiedSlab<T> {
    fn drop(&mut self) {
        for slot in 0..self.cap {
            // SAFETY: `slot < self.cap == self.occupied.len() == self.slots.len()`. Marking
            // `occupied[slot] = false` prior to `assume_init_drop()` ensures that even if a `T`
            // destructor unwinds, no slot can ever be dropped twice and unoccupied slots are
            // never touched.
            unsafe {
                let occ = self.occupied.get_unchecked_mut(slot);
                if *occ {
                    *occ = false;
                    self.live -= 1;
                    self.slots.get_unchecked_mut(slot).assume_init_drop();
                }
            }
        }
    }
}

impl<T> fmt::Debug for VerifiedSlab<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedSlab")
            .field("live", &self.live)
            .field("cap", &self.cap)
            .finish()
    }
}
