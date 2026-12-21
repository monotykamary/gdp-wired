//! Integration tests for exact fixed-width (`1..=64` bit) Bit-Vector SAT + RUP/DRAT
//! Rust `unsafe` safety obligation extraction & zero-trust verification
//! (`gdp_wired_workflows::unsafe_bv`).

use gdp_wired_ir::WorkBudget;
use gdp_wired_kernel::rup::check_rup;
use gdp_wired_solver::bv::{BvVerdict, blast_bv_claim, eval_bv_cond};
use gdp_wired_workflows::unsafe_bv::{
    BvSafetyKind, BvSiteStatus, bv_safety_assumptions, check_rust_bv_safety,
    check_rust_bv_safety_with_budget, extract_rust_bv_obligations,
};

/// Independently re-verify every `Proven` site in `report` directly against
/// `gdp_wired_kernel::rup::check_rup` (zero solver trust).
fn assert_all_proven_and_kernel_checked(src: &str, expected_min_sites: usize) {
    let report = check_rust_bv_safety(src);
    assert!(
        report.refusals.is_empty(),
        "expected no refusals, got: {:?}",
        report.refusals
    );
    assert!(
        report.results.len() >= expected_min_sites,
        "expected at least {expected_min_sites} sites, got {}",
        report.results.len()
    );
    assert!(
        report.all_proven,
        "expected all_proven == true, got report: {report:#?}"
    );
    for r in &report.results {
        assert_eq!(r.status, BvSiteStatus::Proven, "site `{}` failed", r.site.id);
        assert!(r.kernel_checked, "site `{}` must be kernel_checked", r.site.id);
        assert!(r.rup_steps > 0, "site `{}` must have non-empty RUP proof", r.site.id);
        assert!(r.counterexample.is_none());
        match &r.verdict {
            BvVerdict::Proven {
                checked: true,
                proof,
                ..
            } => {
                let blasted = blast_bv_claim(&r.site.claim, r.site.check_traps)
                    .expect("claim must bit-blast cleanly");
                assert!(
                    check_rup(&blasted.cnf, proof),
                    "RUP proof for `{}` failed independent kernel re-check",
                    r.site.id
                );
            }
            other => panic!("expected kernel-checked Proven verdict, got {other:?}"),
        }
    }
}

// =================================================================================================
// 1. Bitwise & Power-of-Two Slice Bounds (`BitwiseSliceBounds`)
// =================================================================================================

#[test]
fn bitwise_slice_bounds_power_of_two_and_fixed_arrays_proven() {
    let src = r#"
        pub fn ring_lookup(arr: &[u8], i: usize) -> u8 {
            if arr.len().is_power_of_two() {
                unsafe { *arr.get_unchecked(i & (arr.len() - 1)) }
            } else {
                0
            }
        }

        pub fn cap_power_of_two_lookup(arr: &[u64], cap: usize, i: usize) -> u64 {
            if cap > 0 && (cap & (cap - 1)) == 0 && arr.len() == cap {
                let mask = cap - 1;
                let idx = i & mask;
                unsafe { *arr.get_unchecked(idx) }
            } else {
                0
            }
        }

        pub fn lut_256_mask_and_shift(table: &[u8; 256], x: u32) -> u8 {
            let lo = unsafe { *table.get_unchecked((x & 0xFF) as usize) };
            let hi = table[(x >> 24) as usize];
            lo ^ hi
        }
    "#;

    let report = check_rust_bv_safety(src);
    assert_all_proven_and_kernel_checked(src, 4);
    assert_eq!(report.functions_analyzed.len(), 3);
    assert!(
        report
            .results
            .iter()
            .all(|r| r.site.kind == BvSafetyKind::BitwiseSliceBounds)
    );
}

#[test]
fn bitwise_slice_bounds_broken_masks_and_shifts_produce_counterexamples() {
    // Case A: missing `is_power_of_two()` / non-empty guard -> `arr.len() == 0` underflows `len - 1`!
    let unguarded = r#"
        pub fn broken_empty_mask(arr: &[u8], i: usize) -> u8 {
            unsafe { *arr.get_unchecked(i & (arr.len() - 1)) }
        }
    "#;
    let r_a = check_rust_bv_safety(unguarded);
    assert!(!r_a.all_proven);
    assert_eq!(r_a.results.len(), 1);
    assert_eq!(r_a.results[0].status, BvSiteStatus::Broken);
    assert!(!r_a.results[0].kernel_checked);
    let ce_a = r_a.results[0].counterexample.as_ref().expect("counterexample");
    assert_eq!(ce_a["arr_len"], 0);

    // Case B: off-by-one mask `i & arr.len()` (missing `- 1`) even when power-of-two!
    let off_by_one = r#"
        pub fn broken_mask_no_minus_one(arr: &[u8], i: usize) -> u8 {
            if arr.len().is_power_of_two() {
                unsafe { *arr.get_unchecked(i & arr.len()) }
            } else {
                0
            }
        }
    "#;
    let r_b = check_rust_bv_safety(off_by_one);
    assert!(!r_b.all_proven);
    assert_eq!(r_b.results[0].status, BvSiteStatus::Broken);
    let ce_b = r_b.results[0].counterexample.as_ref().expect("counterexample");
    let len_b = ce_b["arr_len"];
    let i_b = ce_b["i"];
    assert!(len_b.is_power_of_two());
    assert!((i_b & len_b) >= len_b);

    // Case C: fixed array `[u8; 128]` indexed by `(x & 0xFF) as usize` (mask wider than array!)
    let wide_mask = r#"
        pub fn broken_lut_128(table: &[u8; 128], x: u32) -> u8 {
            unsafe { *table.get_unchecked((x & 0xFF) as usize) }
        }
    "#;
    let r_c = check_rust_bv_safety(wide_mask);
    assert!(!r_c.all_proven);
    assert_eq!(r_c.results[0].status, BvSiteStatus::Broken);
    let ce_c = r_c.results[0].counterexample.as_ref().expect("counterexample");
    assert!((ce_c["x"] & 0xFF) >= 128);

    // Case D: insufficient right shift `(x >> 23) as usize` on `[u8; 256]` (range 0..=511!)
    let bad_shift = r#"
        pub fn broken_shift_23(table: &[u8; 256], x: u32) -> u8 {
            unsafe { *table.get_unchecked((x >> 23) as usize) }
        }
    "#;
    let r_d = check_rust_bv_safety(bad_shift);
    assert!(!r_d.all_proven);
    assert_eq!(r_d.results[0].status, BvSiteStatus::Broken);
    let ce_d = r_d.results[0].counterexample.as_ref().expect("counterexample");
    assert!((ce_d["x"] >> 23) >= 256);
}

// =================================================================================================
// 2. Exact 64-bit & Fixed-Width Unchecked Arithmetic + Signed Overflow
// =================================================================================================

#[test]
fn exact_u64_and_i64_unchecked_arithmetic_near_max_proven() {
    // Full 64-bit bounds near u64::MAX / i64::MAX (impossible under Stage-1 QF_LIA 2^50 cap!)
    let src = r#"
        pub fn safe_u64_add_near_max(a: u64, b: u64) -> u64 {
            if a <= u64::MAX - b {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }

        pub fn safe_u64_sub(a: u64, b: u64) -> u64 {
            if a >= b {
                unsafe { a.unchecked_sub(b) }
            } else {
                0
            }
        }

        pub fn safe_u64_mul_pow2(a: u64) -> u64 {
            if a <= (u64::MAX >> 3) {
                unsafe { a.unchecked_mul(8) }
            } else {
                0
            }
        }

        pub fn safe_u64_shl(x: u64, k: u32) -> u64 {
            if k < 64 {
                unsafe { x.unchecked_shl(k) }
            } else {
                0
            }
        }

        pub fn safe_i64_add_near_max(a: i64, b: i64) -> i64 {
            if a >= 0 && b >= 0 && a <= i64::MAX - b {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }

        pub fn safe_i64_sub_nonneg(a: i64, b: i64) -> i64 {
            if a >= 0 && b >= 0 {
                unsafe { a.unchecked_sub(b) }
            } else {
                0
            }
        }

        pub fn safe_u8_add(a: u8, b: u8) -> u8 {
            if a <= u8::MAX - b {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }
    "#;

    assert_all_proven_and_kernel_checked(src, 7);
    let report = check_rust_bv_safety(src);
    assert!(report.results.iter().any(|r| {
        r.site.kind
            == BvSafetyKind::ExactUncheckedArithmetic {
                op: "add".into(),
                width: 64,
                signed: false,
            }
    }));
    assert!(report.results.iter().any(|r| {
        r.site.kind
            == BvSafetyKind::ExactUncheckedArithmetic {
                op: "add".into(),
                width: 64,
                signed: true,
            }
    }));
    assert!(report.results.iter().any(|r| {
        r.site.kind
            == BvSafetyKind::ExactUncheckedArithmetic {
                op: "shl".into(),
                width: 64,
                signed: false,
            }
    }));
}

#[test]
fn exact_u64_i64_and_shift_overflow_broken_produce_verified_witnesses() {
    // Broken u64 add near u64::MAX (off by 1!)
    let bad_u64 = r#"
        pub fn broken_u64_add(a: u64, b: u64) -> u64 {
            if a <= u64::MAX - 1 && b <= 2 {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }
    "#;
    let ru = check_rust_bv_safety(bad_u64);
    assert!(!ru.all_proven);
    assert_eq!(ru.results[0].status, BvSiteStatus::Broken);
    let ce_u = ru.results[0].counterexample.as_ref().expect("counterexample");
    assert!(ce_u["a"] < u64::MAX);
    assert!(ce_u["b"] <= 2);
    assert!((ce_u["a"] as u128) + (ce_u["b"] as u128) > (u64::MAX as u128));
    assert!(!eval_bv_cond(&ru.results[0].site.claim, ce_u).unwrap().value);

    // Broken i64 add near i64::MAX
    let bad_i64 = r#"
        pub fn broken_i64_add(a: i64, b: i64) -> i64 {
            if a >= 0 && b >= 1 {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }
    "#;
    let ri = check_rust_bv_safety(bad_i64);
    assert!(!ri.all_proven);
    assert_eq!(ri.results[0].status, BvSiteStatus::Broken);
    let ce_i = ri.results[0].counterexample.as_ref().expect("counterexample");
    let ai = ce_i["a"] as i64;
    let bi = ce_i["b"] as i64;
    assert!(ai >= 0 && bi >= 1);
    assert!(ai.checked_add(bi).is_none());

    // Broken shift by 64 (`k <= 64` instead of `k < 64`)
    let bad_shift = r#"
        pub fn broken_shl_64(x: u64, k: u32) -> u64 {
            if k <= 64 {
                unsafe { x.unchecked_shl(k) }
            } else {
                0
            }
        }
    "#;
    let rs = check_rust_bv_safety(bad_shift);
    assert!(!rs.all_proven);
    assert_eq!(rs.results[0].status, BvSiteStatus::Broken);
    let ce_s = rs.results[0].counterexample.as_ref().expect("counterexample");
    assert_eq!(ce_s["k"], 64);
}

// =================================================================================================
// 3. `NonZero*::new_unchecked` (`NonZeroUnchecked`)
// =================================================================================================

#[test]
fn nonzero_unchecked_safe_and_broken() {
    let safe_src = r#"
        pub fn nonzero_or_one(x: u32) -> std::num::NonZeroU32 {
            unsafe { std::num::NonZeroU32::new_unchecked(x | 1) }
        }

        pub fn nonzero_guarded(x: u32) -> Option<std::num::NonZeroU32> {
            if x != 0 {
                Some(unsafe { std::num::NonZeroU32::new_unchecked(x) })
            } else {
                None
            }
        }

        pub fn nonzero_early_return(x: u64) -> Option<std::num::NonZeroU64> {
            if x == 0 {
                return None;
            }
            Some(unsafe { std::num::NonZeroU64::new_unchecked(x) })
        }

        pub fn nonzero_signed_neg(x: i64) -> Option<std::num::NonZeroI64> {
            if x < 0 {
                Some(unsafe { std::num::NonZeroI64::new_unchecked(x) })
            } else {
                None
            }
        }

        pub fn nonzero_generic(x: u16) -> std::num::NonZero<u16> {
            unsafe { std::num::NonZero::<u16>::new_unchecked(x | 1) }
        }
    "#;

    assert_all_proven_and_kernel_checked(safe_src, 5);
    let safe_report = check_rust_bv_safety(safe_src);
    assert!(safe_report.results.iter().all(|r| matches!(
        r.site.kind,
        BvSafetyKind::NonZeroUnchecked { .. }
    )));

    let broken_src = r#"
        pub fn nonzero_unguarded(x: u32) -> std::num::NonZeroU32 {
            unsafe { std::num::NonZeroU32::new_unchecked(x) }
        }
    "#;
    let broken_report = check_rust_bv_safety(broken_src);
    assert!(!broken_report.all_proven);
    assert_eq!(broken_report.results.len(), 1);
    assert_eq!(broken_report.results[0].status, BvSiteStatus::Broken);
    let ce = broken_report.results[0]
        .counterexample
        .as_ref()
        .expect("counterexample");
    assert_eq!(ce["x"], 0);
}

// =================================================================================================
// 4. `char::from_u32_unchecked` (`CharFromU32Unchecked`)
// =================================================================================================

#[test]
fn char_from_u32_unchecked_safe_and_surrogate_counterexample() {
    let safe_src = r#"
        pub fn ascii_char(x: u32) -> char {
            unsafe { char::from_u32_unchecked(x & 0x7F) }
        }

        pub fn guarded_unicode_scalar(x: u32) -> Option<char> {
            if x <= 0x10_FFFF && (x < 0xD800 || x > 0xDFFF) {
                Some(unsafe { std::char::from_u32_unchecked(x) })
            } else {
                None
            }
        }

        pub fn guarded_range_contains(x: u32) -> Option<char> {
            if x <= 0x10_FFFF && !(0xD800..=0xDFFF).contains(&x) {
                Some(unsafe { char::from_u32_unchecked(x) })
            } else {
                None
            }
        }
    "#;

    assert_all_proven_and_kernel_checked(safe_src, 3);
    let safe_report = check_rust_bv_safety(safe_src);
    assert!(
        safe_report
            .results
            .iter()
            .all(|r| r.site.kind == BvSafetyKind::CharFromU32Unchecked)
    );

    // Missing surrogate exclusion -> solver MUST return a surrogate witness in `0xD800..=0xDFFF`!
    let missing_surrogate = r#"
        pub fn broken_surrogate(x: u32) -> Option<char> {
            if x <= 0x10_FFFF {
                Some(unsafe { char::from_u32_unchecked(x) })
            } else {
                None
            }
        }
    "#;
    let r_surr = check_rust_bv_safety(missing_surrogate);
    assert!(!r_surr.all_proven);
    assert_eq!(r_surr.results.len(), 1);
    assert_eq!(r_surr.results[0].status, BvSiteStatus::Broken);
    let ce = r_surr.results[0]
        .counterexample
        .as_ref()
        .expect("counterexample");
    let cp = ce["x"];
    assert!(
        (0xD800..=0xDFFF).contains(&cp),
        "expected surrogate code point in 0xD800..=0xDFFF, got {cp:#X}"
    );

    // Missing `<= 0x10FFFF` upper bound -> solver MUST return a witness `> 0x10FFFF`!
    let missing_upper = r#"
        pub fn broken_above_max(x: u32) -> Option<char> {
            if x < 0xD800 || x > 0xDFFF {
                Some(unsafe { char::from_u32_unchecked(x) })
            } else {
                None
            }
        }
    "#;
    let r_hi = check_rust_bv_safety(missing_upper);
    assert!(!r_hi.all_proven);
    assert_eq!(r_hi.results[0].status, BvSiteStatus::Broken);
    let ce_hi = r_hi.results[0]
        .counterexample
        .as_ref()
        .expect("counterexample");
    assert!(ce_hi["x"] > 0x10_FFFF);
}

// =================================================================================================
// 5. `Layout::from_size_align_unchecked` & `AlignmentMath`
// =================================================================================================

#[test]
fn layout_from_size_align_unchecked_and_alignment_math_safe_and_broken() {
    let safe_src = r#"
        pub fn safe_layout_exact(size: usize, align: usize) -> std::alloc::Layout {
            assert!(align.is_power_of_two());
            assert!(size <= (isize::MAX as usize) - (align - 1));
            unsafe { std::alloc::Layout::from_size_align_unchecked(size, align) }
        }

        pub fn safe_layout_fixed_align(size: usize, align: usize) -> Option<std::alloc::Layout> {
            if align == 16 && size <= 4096 {
                Some(unsafe { Layout::from_size_align_unchecked(size, align) })
            } else {
                None
            }
        }

        pub fn safe_align_up(x: usize, align: usize) -> usize {
            if align.is_power_of_two() && x <= usize::MAX - (align - 1) {
                (x + (align - 1)) & !(align - 1)
            } else {
                0
            }
        }
    "#;

    assert_all_proven_and_kernel_checked(safe_src, 3);
    let safe_report = check_rust_bv_safety(safe_src);
    assert!(
        safe_report
            .results
            .iter()
            .any(|r| r.site.kind == BvSafetyKind::LayoutFromSizeAlignUnchecked)
    );
    assert!(
        safe_report
            .results
            .iter()
            .any(|r| r.site.kind == BvSafetyKind::AlignmentMath { width: 64 })
    );

    // Broken Layout: missing power-of-two check on `align`!
    let bad_align = r#"
        pub fn broken_layout_align(size: usize, align: usize) -> Option<Layout> {
            if align > 0 && align <= 64 && size <= 1024 {
                Some(unsafe { Layout::from_size_align_unchecked(size, align) })
            } else {
                None
            }
        }
    "#;
    let r_align = check_rust_bv_safety(bad_align);
    assert!(!r_align.all_proven);
    assert_eq!(r_align.results[0].status, BvSiteStatus::Broken);
    let ce_a = r_align.results[0]
        .counterexample
        .as_ref()
        .expect("counterexample");
    assert!(ce_a["align"] > 0 && !ce_a["align"].is_power_of_two());

    // Broken Layout: missing size upper bound (size can overflow `isize::MAX - (align - 1)`)!
    let bad_size = r#"
        pub fn broken_layout_size(size: usize, align: usize) -> Option<Layout> {
            if align.is_power_of_two() {
                Some(unsafe { Layout::from_size_align_unchecked(size, align) })
            } else {
                None
            }
        }
    "#;
    let r_size = check_rust_bv_safety(bad_size);
    assert!(!r_size.all_proven);
    assert_eq!(r_size.results[0].status, BvSiteStatus::Broken);
    let ce_s = r_size.results[0]
        .counterexample
        .as_ref()
        .expect("counterexample");
    let align_v = ce_s["align"];
    assert!(align_v.is_power_of_two());
    assert!(ce_s["size"] > (i64::MAX as u64) - (align_v - 1));

    // Broken AlignmentMath: missing `is_power_of_two()` on `align`!
    let bad_align_up = r#"
        pub fn broken_align_up(x: usize, align: usize) -> usize {
            if align > 0 && x <= usize::MAX - (align - 1) {
                (x + (align - 1)) & !(align - 1)
            } else {
                0
            }
        }
    "#;
    let r_au = check_rust_bv_safety(bad_align_up);
    assert!(!r_au.all_proven);
    assert_eq!(r_au.results[0].status, BvSiteStatus::Broken);
    let ce_au = r_au.results[0]
        .counterexample
        .as_ref()
        .expect("counterexample");
    assert!(!ce_au["align"].is_power_of_two());
}

// =================================================================================================
// 6. `#[repr(u8)]` Unit Enum Discriminant `transmute` & Fail-Closed Transmute Refusals
// =================================================================================================

#[test]
fn repr_u8_unit_enum_discriminant_transmute_safe_broken_and_refused() {
    let safe_src = r#"
        #[repr(u8)]
        pub enum Mode {
            A,
            B,
            C,
            D,
        }

        #[repr(u8)]
        pub enum Flag {
            Read = 1,
            Write = 2,
            Exec = 4,
            Admin,
        }

        pub fn mode_from_masked(x: u8) -> Mode {
            unsafe { std::mem::transmute::<u8, Mode>(x & 0x03) }
        }

        pub fn flag_from_explicit_guard(x: u8) -> Option<Flag> {
            if x == 1 || x == 2 || x == 4 || x == 5 {
                let f: Flag = unsafe { std::mem::transmute(x) };
                Some(f)
            } else {
                None
            }
        }

        pub fn mode_from_match(x: u8) -> Mode {
            match x {
                0..=3 => unsafe { std::mem::transmute(x) },
                _ => Mode::A,
            }
        }
    "#;

    assert_all_proven_and_kernel_checked(safe_src, 3);
    let safe_report = check_rust_bv_safety(safe_src);
    assert!(safe_report.results.iter().any(|r| {
        r.site.kind
            == BvSafetyKind::EnumDiscriminantTransmute {
                enum_name: "Mode".into(),
                width: 8,
            }
    }));
    assert!(safe_report.results.iter().any(|r| {
        r.site.kind
            == BvSafetyKind::EnumDiscriminantTransmute {
                enum_name: "Flag".into(),
                width: 8,
            }
    }));

    // Broken: `x <= 4` when Mode's max discriminant is 3 -> counterexample `x == 4`!
    let broken_src = r#"
        #[repr(u8)]
        pub enum Mode {
            A,
            B,
            C,
            D,
        }

        pub fn broken_mode(x: u8) -> Option<Mode> {
            if x <= 4 {
                Some(unsafe { std::mem::transmute::<u8, Mode>(x) })
            } else {
                None
            }
        }
    "#;
    let r_broken = check_rust_bv_safety(broken_src);
    assert!(!r_broken.all_proven);
    assert!(r_broken.refusals.is_empty());
    assert_eq!(r_broken.results.len(), 1);
    assert_eq!(r_broken.results[0].status, BvSiteStatus::Broken);
    let ce = r_broken.results[0]
        .counterexample
        .as_ref()
        .expect("counterexample");
    assert_eq!(ce["x"], 4);

    // Refused: `transmute::<u32, f32>` (float target!)
    let refused_float = r#"
        pub fn float_bits(x: u32) -> f32 {
            unsafe { std::mem::transmute::<u32, f32>(x) }
        }
    "#;
    let r_float = check_rust_bv_safety(refused_float);
    assert!(!r_float.all_proven);
    assert!(!r_float.refusals.is_empty());
    assert!(r_float.results.is_empty());

    // Refused: non-unit enum with payload fields
    let refused_non_unit = r#"
        #[repr(u8)]
        pub enum Tagged {
            Empty,
            Payload(u8),
        }

        pub fn bad_non_unit(x: u8) -> Tagged {
            unsafe { std::mem::transmute::<u8, Tagged>(x & 1) }
        }
    "#;
    let r_non_unit = check_rust_bv_safety(refused_non_unit);
    assert!(!r_non_unit.all_proven);
    assert!(!r_non_unit.refusals.is_empty());

    // Refused: width mismatch (`u16` -> `#[repr(u8)]` enum)
    let refused_width = r#"
        #[repr(u8)]
        pub enum Mode { A, B }

        pub fn bad_width(x: u16) -> Mode {
            unsafe { std::mem::transmute::<u16, Mode>(x & 1) }
        }
    "#;
    let r_width = check_rust_bv_safety(refused_width);
    assert!(!r_width.all_proven);
    assert!(!r_width.refusals.is_empty());
}

// =================================================================================================
// 7. Fail-Closed Refusals, SSA Compound Bitwise Ops, & WorkBudget Handling
// =================================================================================================

#[test]
fn fail_closed_refusals_for_pointers_asm_ffi_union_static_mut_and_unsafe_loops() {
    let cases = [
        (
            "raw_ptr_param",
            r#"pub unsafe fn f(p: *const u8) -> u8 { *p }"#,
        ),
        (
            "raw_ptr_cast",
            r#"pub fn f(x: usize) -> *const u8 { x as *const u8 }"#,
        ),
        (
            "inline_asm",
            r#"pub fn f() { unsafe { core::arch::asm!("nop"); } }"#,
        ),
        (
            "extern_ffi",
            r#"extern "C" { fn ext(x: u32) -> u32; }"#,
        ),
        (
            "union_decl",
            r#"pub union U { a: u32, b: f32 }"#,
        ),
        (
            "static_mut",
            r#"static mut COUNTER: u64 = 0;"#,
        ),
        (
            "while_with_unsafe",
            r#"
            pub fn f(arr: &[u8], mut i: usize) -> u8 {
                let mut acc = 0u8;
                while i < arr.len() {
                    acc ^= unsafe { *arr.get_unchecked(i) };
                    i += 1;
                }
                acc
            }
            "#,
        ),
        (
            "loop_with_unsafe",
            r#"
            pub fn f(x: u32) -> std::num::NonZeroU32 {
                loop {
                    return unsafe { std::num::NonZeroU32::new_unchecked(x | 1) };
                }
            }
            "#,
        ),
    ];

    for (label, src) in cases {
        let ext = extract_rust_bv_obligations(src);
        assert!(
            !ext.refusals.is_empty(),
            "case `{label}` must produce a refusal"
        );
        let rep = check_rust_bv_safety(src);
        assert!(
            !rep.all_proven,
            "case `{label}` must force all_proven == false"
        );
    }
}

#[test]
fn ssa_compound_bitwise_assignments_and_budget_exhaustion() {
    let ssa_src = r#"
        pub fn ssa_mask_and_nonzero(mut x: u32, table: &[u8; 128]) -> (u8, std::num::NonZeroU32) {
            x &= 0x7F;
            let byte = unsafe { *table.get_unchecked(x as usize) };
            x |= 1;
            let nz = unsafe { std::num::NonZeroU32::new_unchecked(x) };
            (byte, nz)
        }
    "#;

    assert_all_proven_and_kernel_checked(ssa_src, 2);

    // Assumptions list is always populated and mentions RUP verification & 64-bit usize.
    let assumptions = bv_safety_assumptions();
    assert!(!assumptions.is_empty());
    assert!(assumptions.iter().any(|a| a.contains("check_rup")));

    // Exhausted work budget must fail closed cleanly (never falsely Proven!).
    let hard_src = r#"
        pub fn safe_u64_add(a: u64, b: u64) -> u64 {
            if a <= u64::MAX - b {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }
    "#;
    let mut zero_budget = WorkBudget::new(0);
    zero_budget.charge(1);
    let exhausted = check_rust_bv_safety_with_budget(hard_src, zero_budget);
    assert!(!exhausted.all_proven);
    assert_eq!(exhausted.results.len(), 1);
    assert_eq!(exhausted.results[0].status, BvSiteStatus::Unproven);
    assert!(!exhausted.results[0].kernel_checked);
}
