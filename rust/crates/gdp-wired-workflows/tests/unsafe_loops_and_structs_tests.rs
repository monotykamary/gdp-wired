//! Integration tests for Track 3 (`unsafe_loops_and_structs`):
//! - Part A: Inductive `while`/`loop` `unsafe` safety verifier (`check_rust_loop_safety`)
//! - Part B: Struct representation invariants, `MaybeUninit` init-bitmap & unwind-safety verifier
//!   (`verify_unsafe_struct_rust`)

use gdp_wired_workflows::unsafe_loops_and_structs::{
    LoopSiteKind, StructObligationKind, check_rust_loop_safety, loop_safety_assumptions,
    struct_safety_assumptions, verify_unsafe_struct_rust,
};
use gdp_wired_workflows::unsafe_safety::SiteStatus;

// =================================================================================================
// Part A: Inductive `while` / `loop` `unsafe` Safety Tests
// =================================================================================================

#[test]
fn loop_forward_scan_get_unchecked_proven_without_manual_invariants() {
    let src = r#"
        fn sum_forward(arr: &[u64]) -> u64 {
            let mut i: usize = 0;
            let mut sum: u64 = 0;
            while i < arr.len() {
                let v = unsafe { *arr.get_unchecked(i) };
                sum = sum.wrapping_add(v);
                i += 1;
            }
            sum
        }
    "#;

    let report = check_rust_loop_safety(src);
    assert!(
        report.refusals.is_empty(),
        "expected no refusals, got: {:?}",
        report.refusals
    );
    assert_eq!(report.functions_analyzed, vec!["sum_forward"]);
    assert!(!report.assumptions.is_empty());
    assert_eq!(report.assumptions, loop_safety_assumptions());
    assert_eq!(report.results.len(), 1);
    let r = &report.results[0];
    assert_eq!(r.kind, LoopSiteKind::LoopGetUnchecked);
    assert_eq!(r.status, SiteStatus::Proven);
    assert!(r.verdict.as_ref().is_some_and(|v| v.proven && v.checked));
    assert!(r.counterexample_trace.is_none());
    assert!(report.all_proven);
}

#[test]
fn loop_binary_search_proven_inductively_for_all_lengths() {
    let src = r#"
        fn lower_bound(arr: &[u64], target: u64) -> usize {
            let mut lo: usize = 0;
            let mut hi: usize = arr.len();
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if unsafe { *arr.get_unchecked(mid) } < target {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            lo
        }
    "#;

    let report = check_rust_loop_safety(src);
    assert!(
        report.refusals.is_empty(),
        "expected no refusals, got: {:?}",
        report.refusals
    );
    assert_eq!(report.results.len(), 1);
    let r = &report.results[0];
    assert_eq!(r.kind, LoopSiteKind::LoopGetUnchecked);
    assert_eq!(
        r.status,
        SiteStatus::Proven,
        "binary search get_unchecked(mid) must be proven inductively, got: {r:?}"
    );
    assert!(r.verdict.as_ref().is_some_and(|v| v.proven && v.checked));
    assert!(
        !r.inferred_invariants.is_empty(),
        "expected Houdini to discover helper invariants (e.g. hi <= arr_len)"
    );
    assert!(report.all_proven);
}

#[test]
fn loop_strided_scan_proven() {
    let src = r#"
        fn strided_sum4(arr: &[u64]) -> u64 {
            let mut i: usize = 0;
            let mut acc: u64 = 0;
            while i + 4 <= arr.len() {
                let x = unsafe { *arr.get_unchecked(i + 3) };
                acc = acc.wrapping_add(x);
                i += 4;
            }
            acc
        }
    "#;

    let report = check_rust_loop_safety(src);
    assert!(
        report.refusals.is_empty(),
        "expected no refusals, got: {:?}",
        report.refusals
    );
    assert_eq!(report.results.len(), 1);
    assert_eq!(report.results[0].kind, LoopSiteKind::LoopGetUnchecked);
    assert_eq!(report.results[0].status, SiteStatus::Proven);
    assert!(report.results[0].verdict.as_ref().is_some_and(|v| v.proven && v.checked));
    assert!(report.all_proven);
}

#[test]
fn loop_two_pointer_both_ends_proven() {
    let src = r#"
        fn two_pointer_fold(arr: &[u64]) -> u64 {
            let mut l: usize = 0;
            let mut r: usize = arr.len();
            let mut acc: u64 = 0;
            while l < r {
                let a = unsafe { *arr.get_unchecked(l) };
                let b = unsafe { *arr.get_unchecked(r - 1) };
                acc = acc.wrapping_add(a).wrapping_add(b);
                l += 1;
                r -= 1;
            }
            acc
        }
    "#;

    let report = check_rust_loop_safety(src);
    assert!(
        report.refusals.is_empty(),
        "expected no refusals, got: {:?}",
        report.refusals
    );
    assert_eq!(report.results.len(), 2);
    for r in &report.results {
        assert_eq!(r.kind, LoopSiteKind::LoopGetUnchecked);
        assert_eq!(
            r.status,
            SiteStatus::Proven,
            "two-pointer site must be proven: {r:?}"
        );
        assert!(r.verdict.as_ref().is_some_and(|v| v.proven && v.checked));
    }
    assert!(report.all_proven);
}

#[test]
fn loop_explicit_break_exit_proven() {
    let src = r#"
        fn loop_break_scan(arr: &[u64]) -> u64 {
            let mut i: usize = 0;
            let mut acc: u64 = 0;
            loop {
                if i >= arr.len() {
                    break;
                }
                let x = unsafe { *arr.get_unchecked(i) };
                acc = acc.wrapping_add(x);
                i += 1;
            }
            acc
        }
    "#;

    let report = check_rust_loop_safety(src);
    assert!(report.refusals.is_empty(), "refusals: {:?}", report.refusals);
    assert_eq!(report.results.len(), 1);
    assert_eq!(report.results[0].status, SiteStatus::Proven);
    assert!(report.all_proven);
}

#[test]
fn loop_broken_off_by_one_reports_counterexample() {
    let src = r#"
        fn off_by_one_scan(arr: &[u64]) -> u64 {
            let mut i: usize = 0;
            let mut acc: u64 = 0;
            while i <= arr.len() {
                let v = unsafe { *arr.get_unchecked(i) };
                acc = acc.wrapping_add(v);
                i += 1;
            }
            acc
        }
    "#;

    let report = check_rust_loop_safety(src);
    assert!(report.refusals.is_empty(), "refusals: {:?}", report.refusals);
    assert!(!report.all_proven);
    assert_eq!(report.results.len(), 1);
    let r = &report.results[0];
    assert_eq!(r.kind, LoopSiteKind::LoopGetUnchecked);
    assert_eq!(r.status, SiteStatus::Broken);
    let trace = r
        .counterexample_trace
        .as_ref()
        .expect("broken off-by-one loop must produce a concrete counterexample trace");
    assert!(
        !trace.is_empty(),
        "counterexample trace must contain concrete state snapshots"
    );
}

#[test]
fn loop_refuses_unmodeled_index_update_and_raw_pointers_fail_closed() {
    let src = r#"
        fn unmodeled_loop(arr: &[u64]) {
            let mut i: usize = 0;
            while i < arr.len() {
                let _ = unsafe { *arr.get_unchecked(i) };
                i = opaque_next_index(i);
            }
        }
    "#;
    let report = check_rust_loop_safety(src);
    assert!(!report.refusals.is_empty());
    assert!(!report.all_proven);

    let raw_ptr_src = r#"
        fn raw_ptr_loop(p: *const u64, n: usize) {
            let mut i: usize = 0;
            while i < n {
                let _ = unsafe { *p.add(i) };
                i += 1;
            }
        }
    "#;
    let raw_report = check_rust_loop_safety(raw_ptr_src);
    assert!(!raw_report.refusals.is_empty());
    assert!(!raw_report.all_proven);
}

// =================================================================================================
// Part B: Struct Invariants, `MaybeUninit` Init-Bitmap & Unwind-Safety Tests
// =================================================================================================

#[test]
fn struct_minivec_verified_all_proven() {
    let src = r#"
        /// invariant: self.len <= self.cap
        /// invariant: forall i: i < self.len => self.init[i] == 1
        struct MiniVec<T> {
            buf: [MaybeUninit<T>; 16],
            len: usize,
            cap: usize,
        }

        impl<T: Clone> MiniVec<T> {
            pub fn new() -> Self {
                Self {
                    buf: [const { MaybeUninit::uninit() }; 16],
                    len: 0,
                    cap: 16,
                }
            }

            pub fn push(&mut self, val: T) -> bool {
                if self.len >= self.cap {
                    return false;
                }
                unsafe {
                    self.buf.get_unchecked_mut(self.len).write(val);
                }
                self.len += 1;
                true
            }

            pub fn pop(&mut self) -> Option<T> {
                if self.len == 0 {
                    return None;
                }
                self.len -= 1;
                Some(unsafe { self.buf.get_unchecked(self.len).assume_init_read() })
            }

            pub fn get(&self, idx: usize) -> Option<&T> {
                if idx >= self.len {
                    return None;
                }
                Some(unsafe { self.buf.get_unchecked(idx).assume_init_ref() })
            }

            pub fn push_cloned(&mut self, val: &T) -> bool {
                if self.len >= self.cap {
                    return false;
                }
                let c = val.clone();
                unsafe {
                    self.buf.get_unchecked_mut(self.len).write(c);
                }
                self.len += 1;
                true
            }

            pub fn push_via_set_len(&mut self, val: T) -> bool {
                if self.len >= self.cap {
                    return false;
                }
                unsafe {
                    self.buf.get_unchecked_mut(self.len).write(val);
                    self.set_len(self.len + 1);
                }
                true
            }
        }
    "#;

    let report = verify_unsafe_struct_rust(src);
    assert!(
        report.refusals.is_empty(),
        "expected no refusals, got: {:?}",
        report.refusals
    );
    assert_eq!(report.structs_analyzed, vec!["MiniVec"]);
    assert_eq!(report.assumptions, struct_safety_assumptions());
    assert!(
        report.results.iter().any(|r| matches!(
            &r.kind,
            StructObligationKind::UnwindInvariantSafety { method, .. } if method == "push_cloned"
        )),
        "expected UnwindInvariantSafety check on push_cloned::val.clone()"
    );
    for r in &report.results {
        assert_eq!(
            r.status,
            SiteStatus::Proven,
            "obligation `{}` ({:?}) failed: {:?}",
            r.id,
            r.kind,
            r.verdict
        );
        assert!(r.verdict.as_ref().is_some_and(|v| v.proven && v.checked));
    }
    assert!(report.all_proven);
}

#[test]
fn struct_push_broken_unwind_detects_panic_invariant_violation() {
    let src = r#"
        /// invariant: self.len <= self.cap
        /// invariant: forall i: i < self.len => self.init[i] == 1
        struct MiniVec<T> {
            buf: [MaybeUninit<T>; 16],
            len: usize,
            cap: usize,
        }

        impl<T: Clone> MiniVec<T> {
            pub fn push_broken_unwind(&mut self, val: &T) -> bool {
                if self.len >= self.cap {
                    return false;
                }
                self.len += 1;
                let c = val.clone();
                unsafe {
                    self.buf.get_unchecked_mut(self.len - 1).write(c);
                }
                true
            }
        }
    "#;

    let report = verify_unsafe_struct_rust(src);
    assert!(report.refusals.is_empty(), "refusals: {:?}", report.refusals);
    assert!(!report.all_proven);
    let broken_unwind = report.results.iter().find(|r| {
        matches!(
            &r.kind,
            StructObligationKind::UnwindInvariantSafety { method, .. }
                if method == "push_broken_unwind"
        ) && r.status == SiteStatus::Broken
    });
    assert!(
        broken_unwind.is_some(),
        "expected Broken UnwindInvariantSafety on push_broken_unwind, got: {:?}",
        report.results
    );
}

#[test]
fn struct_double_pop_read_detects_uninit_double_read() {
    let src = r#"
        /// invariant: self.len <= self.cap
        /// invariant: self.init_prefix(self.len)
        struct MiniVec<T> {
            buf: [MaybeUninit<T>; 16],
            len: usize,
            cap: usize,
        }

        impl<T> MiniVec<T> {
            pub fn double_pop_read(&mut self, idx: usize) -> Option<(T, T)> {
                if idx >= self.len {
                    return None;
                }
                let a = unsafe { self.buf.get_unchecked(idx).assume_init_read() };
                let b = unsafe { self.buf.get_unchecked(idx).assume_init_read() };
                Some((a, b))
            }
        }
    "#;

    let report = verify_unsafe_struct_rust(src);
    assert!(report.refusals.is_empty(), "refusals: {:?}", report.refusals);
    assert!(!report.all_proven);

    let read_sites: Vec<_> = report
        .results
        .iter()
        .filter(|r| {
            matches!(
                &r.kind,
                StructObligationKind::MethodUnsafeSite { method, site_kind }
                    if method == "double_pop_read" && site_kind == "assume_init_read"
            )
        })
        .collect();
    assert_eq!(read_sites.len(), 2);
    assert_eq!(read_sites[0].status, SiteStatus::Proven);
    assert_eq!(
        read_sites[1].status,
        SiteStatus::Broken,
        "second assume_init_read on same slot must be Broken (init[idx] == 0)"
    );
}

#[test]
fn struct_bad_set_len_without_init_reports_broken() {
    let src = r#"
        /// invariant: self.len <= self.cap
        /// invariant: forall i: i < self.len => self.init[i] == 1
        struct MiniVec<T> {
            buf: [MaybeUninit<T>; 16],
            len: usize,
            cap: usize,
        }

        impl<T> MiniVec<T> {
            pub fn bad_set_len(&mut self) {
                if self.len < self.cap {
                    unsafe {
                        self.set_len(self.len + 1);
                    }
                }
            }
        }
    "#;

    let report = verify_unsafe_struct_rust(src);
    assert!(report.refusals.is_empty(), "refusals: {:?}", report.refusals);
    assert!(!report.all_proven);

    let broken_set_len = report.results.iter().find(|r| {
        matches!(
            &r.kind,
            StructObligationKind::MethodUnsafeSite { method, site_kind }
                if method == "bad_set_len" && site_kind == "set_len"
        ) && r.status == SiteStatus::Broken
    });
    assert!(
        broken_set_len.is_some(),
        "expected Broken MethodUnsafeSite(set_len) on bad_set_len, got: {:?}",
        report.results
    );
}

#[test]
fn struct_refuses_raw_pointers_and_unions_fail_closed() {
    let src = r#"
        /// invariant: self.len <= self.cap
        struct RawBuf<T> {
            ptr: *mut T,
            len: usize,
            cap: usize,
        }

        union UnsafeUnion {
            a: u64,
            b: usize,
        }
    "#;
    let report = verify_unsafe_struct_rust(src);
    assert!(report.refusals.len() >= 2);
    assert!(!report.all_proven);
}
