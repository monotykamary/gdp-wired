//! Integration tests for zero-runtime-overhead proof-carrying `unsafe` primitives in
//! `gdp_wired_workflows::fast_primitives`.

use gdp_wired_gdp::FnVerifier;
use gdp_wired_ir::Verdict;
use gdp_wired_solver::BvVerdict;
use gdp_wired_workflows::authz::prove_machine_laws;
use gdp_wired_workflows::fast_primitives::{
    FastRingBuffer, PowerOfTwoRingBuffer, VerifiedSlab, VerifiedSmallVec,
    power_of_two_mask_bv_claim, slab_machine, small_vec_machine, verify_power_of_two_mask_bv,
    verify_slab_machine, verify_small_vec_machine,
};
use gdp_wired_workflows::unsafe_safety::ring_buffer_machine;
use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Deterministic LCG for stress testing without external RNG dependencies.
struct Lcg(u64);

impl Lcg {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 32) as u32
    }
}

/// Drop-accounting witness that panics immediately on double-drop and tracks exact live/dropped
/// counts via atomics (so it is `Send + Sync + UnwindSafe`).
#[derive(Debug)]
struct DropCounter {
    id: usize,
    live: Arc<AtomicUsize>,
    drops: Arc<AtomicUsize>,
    dropped: bool,
}

impl DropCounter {
    fn new(id: usize, live: &Arc<AtomicUsize>, drops: &Arc<AtomicUsize>) -> Self {
        live.fetch_add(1, Ordering::SeqCst);
        Self {
            id,
            live: Arc::clone(live),
            drops: Arc::clone(drops),
            dropped: false,
        }
    }
}

impl Drop for DropCounter {
    fn drop(&mut self) {
        assert!(!self.dropped, "double-drop detected for DropCounter({})", self.id);
        self.dropped = true;
        self.live.fetch_sub(1, Ordering::SeqCst);
        self.drops.fetch_add(1, Ordering::SeqCst);
    }
}

// =================================================================================================
// 1. Kernel-Proof Assertions for All Machines & BV Claim
// =================================================================================================

#[test]
fn kernel_proofs_succeed_for_all_fast_primitive_machines() {
    // 1. `ring_buffer_machine` (checked by `gdp_wired_kernel::check_laws`).
    let (ring_m, ring_laws) = ring_buffer_machine();
    let ring_v = prove_machine_laws(&ring_m, &ring_laws);
    assert!(
        ring_v.proven && ring_v.checked && ring_v.assumes.is_empty(),
        "ring_buffer_machine must be kernel-proven: {ring_v:?}"
    );

    // 2. `power_of_two_mask_bv_claim` (checked by `gdp_wired_kernel::rup::check_rup`).
    let _claim = power_of_two_mask_bv_claim();
    match verify_power_of_two_mask_bv() {
        BvVerdict::Proven {
            checked,
            clauses,
            rup_steps,
            ..
        } => {
            assert!(checked, "BV verdict must be kernel-RUP-checked");
            assert!(clauses > 0, "BV CNF must be non-empty");
            assert!(rup_steps > 0, "RUP proof must have > 0 steps");
        }
        other => panic!("expected BvVerdict::Proven {{ checked: true, .. }}, got {other:?}"),
    }

    // 3. `small_vec_machine` (checked by `gdp_wired_kernel::check_step_laws`).
    for cap in [0u64, 1, 8, 64] {
        let (sv_m, sv_laws, sv_steps) = small_vec_machine(cap);
        assert_eq!(sv_laws.len(), 3);
        assert_eq!(sv_steps.len(), 3);
        assert!(!sv_m.name.is_empty());
        let sv_v = verify_small_vec_machine(cap);
        assert!(
            sv_v.proven && sv_v.checked && sv_v.assumes.is_empty(),
            "small_vec_machine({cap}) must be kernel-proven: {sv_v:?}"
        );
    }

    // 4. `slab_machine` (checked by `gdp_wired_kernel::check_laws`).
    let (slab_m, slab_laws) = slab_machine();
    assert_eq!(slab_m.name, "verified_slab");
    assert_eq!(slab_laws.len(), 4);
    let slab_v = verify_slab_machine();
    assert!(
        slab_v.proven && slab_v.checked && slab_v.assumes.is_empty(),
        "slab_machine must be kernel-proven: {slab_v:?}"
    );
}

// =================================================================================================
// 2. FastRingBuffer<T>: Wraparound Stress vs VecDeque Oracle + Drop Accounting + Fail-Closed
// =================================================================================================

#[test]
fn fast_ring_buffer_fail_closed_and_verifier_hooks() {
    // Refuses capacity == 0.
    assert!(FastRingBuffer::<u64>::try_new(0).is_err());

    // Refuses unchecked verdict (`proven: true, checked: false`).
    let unchecked = FnVerifier::new(|_, _, _| {
        let mut v = Verdict::proven_checked(None);
        v.checked = false;
        v
    });
    assert!(FastRingBuffer::<u64>::try_new_with_verifier(4, &unchecked).is_err());

    // Refuses failed verdict.
    let failed = FnVerifier::new(|_, _, _| Verdict::failed(None, "sat", None, None));
    assert!(FastRingBuffer::<u64>::try_new_with_verifier(4, &failed).is_err());

    // Accepts clean checked verdict.
    let ok = FnVerifier::new(|_, _, _| Verdict::proven_checked(None));
    let mut ring = FastRingBuffer::<u64>::try_new_with_verifier(4, &ok).unwrap();
    assert_eq!(ring.capacity(), 4);
    assert!(ring.is_empty());
    assert!(ring.push(7).is_ok());
    assert_eq!(ring.pop(), Some(7));
}

#[test]
fn fast_ring_buffer_wraparound_oracle_and_exact_drops() {
    let live = Arc::new(AtomicUsize::new(0));
    let drops = Arc::new(AtomicUsize::new(0));
    let mut rng = Lcg::new(0xDEAD_BEEF_CAFE_1234);

    for cap in [1usize, 2, 3, 5, 16] {
        let mut ring = FastRingBuffer::new(cap);
        let mut oracle: VecDeque<usize> = VecDeque::with_capacity(cap);
        let mut next_id = 0usize;
        let mut created = 0usize;
        let drops_before = drops.load(Ordering::SeqCst);

        for _ in 0..500 {
            let op = rng.next_u32() % 3;
            match op {
                0 | 1 => {
                    // Push attempt.
                    let id = next_id;
                    next_id += 1;
                    created += 1;
                    let item = DropCounter::new(id, &live, &drops);
                    if oracle.len() == cap {
                        assert!(ring.is_full());
                        let returned = ring.push(item).expect_err("full ring must return Err(val)");
                        assert_eq!(returned.id, id);
                        drop(returned);
                    } else {
                        assert!(ring.push(item).is_ok());
                        oracle.push_back(id);
                    }
                }
                _ => {
                    // Pop attempt.
                    assert_eq!(ring.peek().map(|x| x.id), oracle.front().copied());
                    let popped = ring.pop();
                    let expected = oracle.pop_front();
                    assert_eq!(popped.as_ref().map(|x| x.id), expected);
                    drop(popped);
                }
            }
            assert_eq!(ring.len(), oracle.len());
            assert_eq!(ring.is_empty(), oracle.is_empty());
            assert_eq!(ring.is_full(), oracle.len() == cap);
            assert_eq!(live.load(Ordering::SeqCst), oracle.len());
        }

        // Leave the ring partially full on purpose and drop it to verify exact Drop draining.
        drop(ring);
        assert_eq!(live.load(Ordering::SeqCst), 0);
        assert_eq!(drops.load(Ordering::SeqCst) - drops_before, created);
    }
}

// =================================================================================================
// 3. PowerOfTwoRingBuffer<T>: Wraparound Stress vs VecDeque Oracle + Drop Accounting + Validation
// =================================================================================================

#[test]
fn power_of_two_ring_buffer_rejects_non_powers_of_two() {
    for bad in [0usize, 3, 5, 6, 7, 9, 12, 15, 100] {
        assert!(
            PowerOfTwoRingBuffer::<u64>::try_new(bad).is_err(),
            "capacity {bad} must be rejected"
        );
    }

    // Refuses unchecked custom verifier.
    let unchecked = FnVerifier::new(|_, _, _| {
        let mut v = Verdict::proven_checked(None);
        v.checked = false;
        v
    });
    assert!(PowerOfTwoRingBuffer::<u64>::try_new_with_verifier(8, &unchecked).is_err());
}

#[test]
fn power_of_two_ring_buffer_wraparound_oracle_and_exact_drops() {
    let live = Arc::new(AtomicUsize::new(0));
    let drops = Arc::new(AtomicUsize::new(0));
    let mut rng = Lcg::new(0x1337_C0DE_9876_5432);

    for cap in [1usize, 2, 4, 8, 32] {
        let mut ring = PowerOfTwoRingBuffer::new(cap);
        let mut oracle: VecDeque<usize> = VecDeque::with_capacity(cap);
        let mut next_id = 0usize;
        let mut created = 0usize;
        let drops_before = drops.load(Ordering::SeqCst);

        for _ in 0..600 {
            let op = rng.next_u32() % 3;
            match op {
                0 | 1 => {
                    let id = next_id;
                    next_id += 1;
                    created += 1;
                    let item = DropCounter::new(id, &live, &drops);
                    if oracle.len() == cap {
                        assert!(ring.is_full());
                        let returned = ring.push(item).expect_err("full pow2 ring must reject");
                        assert_eq!(returned.id, id);
                        drop(returned);
                    } else {
                        assert!(ring.push(item).is_ok());
                        oracle.push_back(id);
                    }
                }
                _ => {
                    assert_eq!(ring.peek().map(|x| x.id), oracle.front().copied());
                    let popped = ring.pop();
                    let expected = oracle.pop_front();
                    assert_eq!(popped.as_ref().map(|x| x.id), expected);
                    drop(popped);
                }
            }
            assert_eq!(ring.len(), oracle.len());
            assert_eq!(ring.capacity(), cap);
            assert_eq!(ring.is_empty(), oracle.is_empty());
            assert_eq!(ring.is_full(), oracle.len() == cap);
            assert_eq!(live.load(Ordering::SeqCst), oracle.len());
        }

        // Drop while partially full and verify every live element is dropped exactly once.
        drop(ring);
        assert_eq!(live.load(Ordering::SeqCst), 0);
        assert_eq!(drops.load(Ordering::SeqCst) - drops_before, created);
    }
}

// =================================================================================================
// 4. VerifiedSmallVec<T, const N: usize>: Operations, Drops, & Panic/Unwind Safety
// =================================================================================================

#[test]
fn verified_small_vec_operations_and_exact_drops() {
    let live = Arc::new(AtomicUsize::new(0));
    let drops = Arc::new(AtomicUsize::new(0));

    // Zero-capacity edge case.
    let mut zero: VerifiedSmallVec<DropCounter, 0> = VerifiedSmallVec::new();
    assert!(zero.is_empty());
    assert!(zero.is_full());
    assert_eq!(zero.capacity(), 0);
    assert!(zero.as_slice().is_empty());
    let rejected = zero
        .push(DropCounter::new(999, &live, &drops))
        .expect_err("zero-cap small vec must reject push");
    drop(rejected);
    assert_eq!(live.load(Ordering::SeqCst), 0);
    assert_eq!(drops.load(Ordering::SeqCst), 1);

    // Custom verifier rejection & acceptance.
    let unchecked = FnVerifier::new(|_, _, _| {
        let mut v = Verdict::proven_checked(None);
        v.checked = false;
        v
    });
    assert!(VerifiedSmallVec::<u32, 4>::try_new_with_verifier(&unchecked).is_err());

    // Normal push/pop/get/get_mut/as_slice/as_mut_slice/clear.
    let mut sv: VerifiedSmallVec<DropCounter, 4> = VerifiedSmallVec::new();
    assert_eq!(sv.capacity(), 4);
    assert!(sv.is_empty());

    for id in 0..4 {
        assert!(sv.push(DropCounter::new(id, &live, &drops)).is_ok());
    }
    assert!(sv.is_full());
    assert_eq!(sv.len(), 4);
    assert_eq!(live.load(Ordering::SeqCst), 4);

    // Overflow push returns Err(value).
    let extra = sv
        .push(DropCounter::new(100, &live, &drops))
        .expect_err("full small vec must return Err");
    assert_eq!(extra.id, 100);
    drop(extra);
    assert_eq!(live.load(Ordering::SeqCst), 4);

    // `get`, `get_mut`, `as_slice`, `as_mut_slice`.
    assert_eq!(sv.get(0).map(|x| x.id), Some(0));
    assert_eq!(sv.get(3).map(|x| x.id), Some(3));
    assert!(sv.get(4).is_none());
    sv.get_mut(2).unwrap().id = 22;
    assert_eq!(
        sv.as_slice().iter().map(|x| x.id).collect::<Vec<_>>(),
        vec![0, 1, 22, 3]
    );
    sv.as_mut_slice()[1].id = 11;
    assert_eq!(sv.get(1).unwrap().id, 11);

    // `pop`.
    let popped = sv.pop().unwrap();
    assert_eq!(popped.id, 3);
    drop(popped);
    assert_eq!(sv.len(), 3);
    assert_eq!(live.load(Ordering::SeqCst), 3);

    // `clear` drops all 3 remaining elements cleanly.
    sv.clear();
    assert!(sv.is_empty());
    assert_eq!(live.load(Ordering::SeqCst), 0);

    // `extend_from_iter` stops cleanly at capacity without leaking or over-pulling.
    let mut sv_num: VerifiedSmallVec<usize, 3> = VerifiedSmallVec::new();
    let mut pulls = 0usize;
    let added = sv_num.extend_from_iter((10..20).inspect(|_| pulls += 1));
    assert_eq!(added, 3);
    assert_eq!(pulls, 3);
    assert_eq!(sv_num.as_slice(), &[10, 11, 12]);
}

#[test]
fn verified_small_vec_extend_from_iter_is_unwind_safe() {
    let live = Arc::new(AtomicUsize::new(0));
    let drops = Arc::new(AtomicUsize::new(0));

    struct PanickingIter {
        next_id: usize,
        panic_at: usize,
        live: Arc<AtomicUsize>,
        drops: Arc<AtomicUsize>,
    }

    impl Iterator for PanickingIter {
        type Item = DropCounter;

        fn next(&mut self) -> Option<Self::Item> {
            if self.next_id == self.panic_at {
                panic!("simulated iterator panic at item {}", self.next_id);
            }
            let id = self.next_id;
            self.next_id += 1;
            Some(DropCounter::new(id, &self.live, &self.drops))
        }
    }

    // Push 2 items before extending, then have the iterator yield 3 items and panic on the 4th
    // (total initialized = 5 out of capacity 8, leaving 3 slots uninitialized).
    let live_clone = Arc::clone(&live);
    let drops_clone = Arc::clone(&drops);
    let result = catch_unwind(AssertUnwindSafe(move || {
        let mut sv: VerifiedSmallVec<DropCounter, 8> = VerifiedSmallVec::new();
        assert!(sv.push(DropCounter::new(0, &live_clone, &drops_clone)).is_ok());
        assert!(sv.push(DropCounter::new(1, &live_clone, &drops_clone)).is_ok());
        let iter = PanickingIter {
            next_id: 2,
            panic_at: 5,
            live: Arc::clone(&live_clone),
            drops: Arc::clone(&drops_clone),
        };
        let _ = sv.extend_from_iter(iter);
    }));

    assert!(result.is_err(), "panicking iterator must unwind");
    // Every one of the 5 initialized items (ids 0, 1, 2, 3, 4) must have been dropped exactly
    // once during unwinding, and the 3 uninitialized slots (5, 6, 7) must never have been dropped!
    assert_eq!(live.load(Ordering::SeqCst), 0);
    assert_eq!(drops.load(Ordering::SeqCst), 5);
}

// =================================================================================================
// 5. VerifiedSlab<T>: Insert/Get/Remove/Reuse, Bounds/Double-Remove Safety, & Partial-Full Drop
// =================================================================================================

#[test]
fn verified_slab_lifecycle_reuse_bounds_and_partial_drop() {
    let live = Arc::new(AtomicUsize::new(0));
    let drops = Arc::new(AtomicUsize::new(0));

    // Refuses unchecked custom verifier.
    let unchecked = FnVerifier::new(|_, _, _| {
        let mut v = Verdict::proven_checked(None);
        v.checked = false;
        v
    });
    assert!(VerifiedSlab::<u64>::try_new_with_verifier(4, &unchecked).is_err());

    // Zero-capacity slab works safely and rejects inserts.
    let mut empty_slab: VerifiedSlab<DropCounter> = VerifiedSlab::new(0);
    assert!(empty_slab.is_empty());
    assert!(empty_slab.is_full());
    assert!(!empty_slab.contains(0));
    assert!(empty_slab.get(0).is_none());
    assert!(empty_slab.remove(0).is_none());
    let rej = empty_slab
        .insert(DropCounter::new(0, &live, &drops))
        .expect_err("0-cap slab must reject insert");
    drop(rej);
    assert_eq!(live.load(Ordering::SeqCst), 0);
    assert_eq!(drops.load(Ordering::SeqCst), 1);

    let drops_before = drops.load(Ordering::SeqCst);
    let mut slab: VerifiedSlab<DropCounter> = VerifiedSlab::new(4);
    assert_eq!(slab.capacity(), 4);
    assert!(slab.is_empty());

    // Fill all 4 slots.
    let s0 = slab.insert(DropCounter::new(10, &live, &drops)).unwrap();
    let s1 = slab.insert(DropCounter::new(20, &live, &drops)).unwrap();
    let s2 = slab.insert(DropCounter::new(30, &live, &drops)).unwrap();
    let s3 = slab.insert(DropCounter::new(40, &live, &drops)).unwrap();
    assert_eq!([s0, s1, s2, s3], [0, 1, 2, 3]);
    assert_eq!(slab.len(), 4);
    assert!(slab.is_full());

    // Full slab returns Err(value).
    let overflow = slab
        .insert(DropCounter::new(50, &live, &drops))
        .expect_err("full slab must reject insert");
    assert_eq!(overflow.id, 50);
    drop(overflow);

    // `get`, `get_mut`, `contains`, out-of-bounds checks.
    assert!(slab.contains(s2));
    assert!(!slab.contains(4));
    assert!(!slab.contains(usize::MAX));
    assert!(slab.get(4).is_none());
    assert!(slab.get_mut(4).is_none());
    assert!(slab.remove(4).is_none());
    slab.get_mut(s2).unwrap().id = 300;
    assert_eq!(slab.get(s2).unwrap().id, 300);

    // Remove slot `s1` and verify double-remove returns `None`.
    let removed = slab.remove(s1).unwrap();
    assert_eq!(removed.id, 20);
    drop(removed);
    assert!(!slab.contains(s1));
    assert!(slab.get(s1).is_none());
    assert!(slab.get_mut(s1).is_none());
    assert!(slab.remove(s1).is_none());
    assert_eq!(slab.len(), 3);
    assert_eq!(live.load(Ordering::SeqCst), 3);

    // Reuse freed slot `s1`.
    let reused = slab.insert(DropCounter::new(200, &live, &drops)).unwrap();
    assert_eq!(reused, s1);
    assert!(slab.contains(reused));
    assert_eq!(slab.get(reused).unwrap().id, 200);
    assert_eq!(slab.len(), 4);

    // Remove two non-contiguous slots (`s0` and `s2`) so the slab is partially occupied when dropped.
    drop(slab.remove(s0).unwrap());
    drop(slab.remove(s2).unwrap());
    assert_eq!(slab.len(), 2);
    assert_eq!(live.load(Ordering::SeqCst), 2);
    assert!(!slab.contains(s0));
    assert!(slab.contains(s1));
    assert!(!slab.contains(s2));
    assert!(slab.contains(s3));

    // Dropping the partially full slab drops ONLY the 2 occupied slots (`s1` and `s3`).
    drop(slab);
    assert_eq!(live.load(Ordering::SeqCst), 0);
    // Total created after `drops_before`: 4 initial + 1 overflow + 1 reused = 6.
    assert_eq!(drops.load(Ordering::SeqCst) - drops_before, 6);
}
