use gdp_wired_ir::{RuleBuilder, all, when};
use gdp_wired_workflows::unsafe_concurrency::{
    ConcurrentProtocolSpec, arc_refcount_protocol, concurrent_protocol_assumptions,
    once_lock_protocol, rwlock_protocol, spsc_ring_protocol, verify_concurrent_protocol,
};
use gdp_wired_workflows::unsafe_mir::{
    MirSiteKind, check_mir_text, check_rust_mir_safety, mir_safety_assumptions,
};
use gdp_wired_workflows::unsafe_safety::SiteStatus;

// =================================================================================================
// Stage-2 Stable `rustc --emit=mir` End-to-End Tests
// =================================================================================================

#[test]
fn mir_ptr_read_offset_proven() {
    let src = r#"
pub fn ptr_read_offset(s: &[u32], i: usize) -> u32 {
    if i < s.len() {
        unsafe { *s.as_ptr().add(i) }
    } else {
        0
    }
}
"#;
    let report = check_rust_mir_safety(src);
    assert!(
        report.compile_errors.is_empty(),
        "unexpected compile errors: {:?}",
        report.compile_errors
    );
    assert!(
        report.refusals.is_empty(),
        "unexpected refusals: {:?}",
        report.refusals
    );
    assert!(
        report.all_proven,
        "expected ptr_read_offset to be proven, got: {:?}",
        report.results
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::RawPtrOffsetInBounds
                && r.status == SiteStatus::Proven),
        "expected RawPtrOffsetInBounds site to be Proven"
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::RawPtrDerefInBounds
                && r.status == SiteStatus::Proven),
        "expected RawPtrDerefInBounds site to be Proven"
    );
}

#[test]
fn mir_ptr_read_offset_buggy_off_by_one_broken() {
    let src = r#"
pub fn ptr_read_offset_buggy(s: &[u32], i: usize) -> u32 {
    if i <= s.len() {
        unsafe { *s.as_ptr().add(i) }
    } else {
        0
    }
}
"#;
    let report = check_rust_mir_safety(src);
    assert!(report.compile_errors.is_empty());
    assert!(report.refusals.is_empty());
    assert!(!report.all_proven, "off-by-one deref must NOT be proven");
    // `ptr::add(i)` is allowed up to one-past-the-end (`i <= s.len()`), so offset is Proven,
    // while `*ptr` requires `i < s.len()`, so RawPtrDerefInBounds must be Broken!
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::RawPtrDerefInBounds
                && r.status == SiteStatus::Broken),
        "expected RawPtrDerefInBounds to be Broken, got: {:?}",
        report.results
    );
}

#[test]
fn mir_copy_prefix_distinct_slices_proven() {
    let src = r#"
pub fn copy_prefix(src: &[u8], dst: &mut [u8], n: usize) {
    if n <= src.len() && n <= dst.len() {
        unsafe {
            std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), n);
        }
    }
}
"#;
    let report = check_rust_mir_safety(src);
    assert!(report.compile_errors.is_empty());
    assert!(
        report.refusals.is_empty(),
        "unexpected refusals: {:?}",
        report.refusals
    );
    assert!(
        report.all_proven,
        "expected copy_prefix to be proven, got: {:?}",
        report.results
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::CopyNonOverlappingBounds
                && r.status == SiteStatus::Proven),
        "expected CopyNonOverlappingBounds to be Proven"
    );
    // Distinct slice params rely on rustc's borrow checker for disjointness (documented in assumptions).
    assert!(
        report
            .assumptions
            .iter()
            .any(|a| a.contains("copy_nonoverlapping") && a.contains("borrow checker")),
        "expected borrow-checker disjointness assumption"
    );
}

#[test]
fn mir_copy_within_nonoverlapping_same_slice_proven() {
    let src = r#"
pub fn copy_within_nonoverlapping(buf: &mut [u8], a: usize, b: usize, n: usize) {
    if a + n <= b && b + n <= buf.len() {
        unsafe {
            std::ptr::copy_nonoverlapping(buf.as_ptr().add(a), buf.as_mut_ptr().add(b), n);
        }
    }
}
"#;
    let report = check_rust_mir_safety(src);
    assert!(report.compile_errors.is_empty());
    assert!(
        report.refusals.is_empty(),
        "unexpected refusals: {:?}",
        report.refusals
    );
    assert!(
        report.all_proven,
        "expected copy_within_nonoverlapping to be proven, got: {:?}",
        report.results
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::CopyNonOverlappingBounds
                && r.status == SiteStatus::Proven),
        "expected CopyNonOverlappingBounds to be Proven"
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::CopyNonOverlappingDisjoint
                && r.status == SiteStatus::Proven),
        "expected CopyNonOverlappingDisjoint to be Proven"
    );
}

#[test]
fn mir_copy_within_overlapping_buggy_broken() {
    let src = r#"
pub fn copy_within_overlapping_buggy(buf: &mut [u8], a: usize, b: usize, n: usize) {
    if a + n <= buf.len() && b + n <= buf.len() {
        unsafe {
            std::ptr::copy_nonoverlapping(buf.as_ptr().add(a), buf.as_mut_ptr().add(b), n);
        }
    }
}
"#;
    let report = check_rust_mir_safety(src);
    assert!(report.compile_errors.is_empty());
    assert!(report.refusals.is_empty());
    assert!(
        !report.all_proven,
        "overlapping copy_nonoverlapping must NOT be proven"
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::CopyNonOverlappingBounds
                && r.status == SiteStatus::Proven),
        "bounds alone should be Proven"
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::CopyNonOverlappingDisjoint
                && r.status == SiteStatus::Broken),
        "missing disjointness guard must produce Broken CopyNonOverlappingDisjoint, got: {:?}",
        report.results
    );
}

#[test]
fn mir_subslice_from_raw_parts_proven_vs_broken() {
    let ok_src = r#"
pub fn subslice_raw(s: &[u8], start: usize, len: usize) -> &[u8] {
    if start <= s.len() && len <= s.len() - start {
        unsafe { std::slice::from_raw_parts(s.as_ptr().add(start), len) }
    } else {
        &[]
    }
}
"#;
    let ok_report = check_rust_mir_safety(ok_src);
    assert!(ok_report.compile_errors.is_empty());
    assert!(ok_report.refusals.is_empty());
    assert!(
        ok_report.all_proven,
        "expected guarded subslice_raw to be proven, got: {:?}",
        ok_report.results
    );
    assert!(
        ok_report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::SliceFromRawPartsBounds
                && r.status == SiteStatus::Proven)
    );

    let buggy_src = r#"
pub fn subslice_raw_buggy(s: &[u8], start: usize, len: usize) -> &[u8] {
    if start <= s.len() {
        unsafe { std::slice::from_raw_parts(s.as_ptr().add(start), len) }
    } else {
        &[]
    }
}
"#;
    let buggy_report = check_rust_mir_safety(buggy_src);
    assert!(buggy_report.compile_errors.is_empty());
    assert!(buggy_report.refusals.is_empty());
    assert!(!buggy_report.all_proven);
    assert!(
        buggy_report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::SliceFromRawPartsBounds
                && r.status == SiteStatus::Broken),
        "unguarded from_raw_parts length must be Broken, got: {:?}",
        buggy_report.results
    );
}

#[test]
fn mir_ptr_sub_read_and_slice_get_unchecked_and_array_proven() {
    let src = r#"
pub fn ptr_sub_read(s: &[u32], i: usize) -> u32 {
    if i > 0 && i <= s.len() {
        unsafe {
            let p = s.as_ptr().add(i);
            std::ptr::read(p.sub(1))
        }
    } else {
        0
    }
}

pub fn slice_get_unchecked_ok(s: &[u32], i: usize) -> u32 {
    if i < s.len() {
        unsafe { *s.get_unchecked(i) }
    } else {
        0
    }
}

pub fn arr_ptr_read(a: &[u8; 8], i: usize) -> u8 {
    if i < 8 {
        unsafe { *a.as_ptr().add(i) }
    } else {
        0
    }
}

pub fn ptr_write_ok(dst: &mut [u32], i: usize, v: u32) {
    if i < dst.len() {
        unsafe {
            std::ptr::write(dst.as_mut_ptr().add(i), v);
        }
    }
}
"#;
    let report = check_rust_mir_safety(src);
    assert!(
        report.compile_errors.is_empty(),
        "compile errors: {:?}",
        report.compile_errors
    );
    assert!(report.refusals.is_empty(), "refusals: {:?}", report.refusals);
    assert!(
        report.all_proven,
        "expected all 4 functions proven, got: {:?}",
        report.results
    );
    assert_eq!(report.functions_analyzed.len(), 4);
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == MirSiteKind::SliceGetUnchecked
                && r.status == SiteStatus::Proven)
    );
}

#[test]
fn mir_rejects_borrow_checker_invalid_rust() {
    let invalid_src = r#"
pub fn double_mut_borrow(buf: &mut [u8]) {
    let a = &mut buf[0];
    let b = &mut buf[1];
    *a = *b;
}
"#;
    let report = check_rust_mir_safety(invalid_src);
    assert!(!report.all_proven);
    assert!(
        !report.compile_errors.is_empty(),
        "borrow-checker-invalid code must be rejected via compile_errors"
    );
}

#[test]
fn mir_refuses_raw_pointer_param_transmute_and_unsafe_loop_fail_closed() {
    let raw_param_src = r#"
pub unsafe fn f(p: *const u32) -> u32 {
    unsafe { *p }
}
"#;
    let raw_report = check_rust_mir_safety(raw_param_src);
    assert!(raw_report.compile_errors.is_empty());
    assert!(!raw_report.all_proven);
    assert!(
        !raw_report.refusals.is_empty(),
        "raw pointer parameter must be refused fail-closed"
    );

    let transmute_src = r#"
pub fn bad_transmute(x: u32) -> f32 {
    unsafe { std::mem::transmute::<u32, f32>(x) }
}
"#;
    let transmute_report = check_rust_mir_safety(transmute_src);
    assert!(transmute_report.compile_errors.is_empty());
    assert!(!transmute_report.all_proven);
    assert!(
        transmute_report
            .refusals
            .iter()
            .any(|r| r.contains("transmute")),
        "user transmute must be refused fail-closed, got: {:?}",
        transmute_report.refusals
    );

    let loop_src = r#"
pub fn unsafe_loop(s: &[u32]) -> u32 {
    let mut sum = 0u32;
    let mut i = 0usize;
    while i < s.len() {
        unsafe {
            sum = sum.wrapping_add(*s.as_ptr().add(i));
        }
        i += 1;
    }
    sum
}
"#;
    let loop_report = check_rust_mir_safety(loop_src);
    assert!(loop_report.compile_errors.is_empty());
    assert!(!loop_report.all_proven);
    assert!(
        loop_report.refusals.iter().any(|r| r.contains("loop")),
        "loop with raw pointer ops must be refused fail-closed, got: {:?}",
        loop_report.refusals
    );

    // Pure in-memory `check_mir_text` sanity check + assumptions non-empty.
    assert!(!mir_safety_assumptions().is_empty());
    let synthetic_mir = r#"
fn asm_fn() -> () {
    let mut _0: ();
    bb0: {
        asm!("nop", options()) -> [return: bb1, unwind unreachable];
    }
    bb1: {
        return;
    }
}
"#;
    let asm_report = check_mir_text(synthetic_mir);
    assert!(!asm_report.all_proven);
    assert!(asm_report.refusals.iter().any(|r| r.contains("asm!")));
}

// =================================================================================================
// Concurrent `unsafe` Protocol + Owicki–Gries Verification Tests
// =================================================================================================

#[test]
fn concurrent_protocols_all_four_proven_and_owicki_gries_conflict_free() {
    assert!(!concurrent_protocol_assumptions().is_empty());

    let specs = [
        spsc_ring_protocol(),
        arc_refcount_protocol(),
        rwlock_protocol(),
        once_lock_protocol(),
    ];

    for spec in &specs {
        let report = verify_concurrent_protocol(spec);
        assert!(
            report.machine_proven && report.machine_checked,
            "protocol `{}` failed full-machine verification: {:?}",
            spec.name,
            report.verdict
        );
        assert!(
            report.owicki_gries_conflict_free && report.owicki_gries_checked,
            "protocol `{}` failed Owicki-Gries interference check: {:?}",
            spec.name,
            report.conflict_report
        );
        assert!(
            report.all_proven,
            "protocol `{}` expected all_proven == true",
            spec.name
        );
        assert!(!report.assumptions.is_empty());
    }
}

#[test]
fn concurrent_buggy_rwlock_missing_readers_zero_guard_refuted() {
    // Deliberately omit `readers == 0` from `writer_acquire`: writer can acquire while readers
    // still hold the lock, breaking `writers == 1 => readers == 0`!
    let mut r = RuleBuilder::new("buggy_rwlock_protocol");
    let op = r.input("op");
    let readers = r.state("readers", 0);
    let writers = r.state("writers", 0);

    let reader_acquire = r.flag("reader_acquire", all([op.eq_to(0), writers.eq_to(0)]));
    let reader_release = r.flag("reader_release", all([op.eq_to(1), readers.at_least(1)]));
    // BUG: missing `readers.eq_to(0)`!
    let writer_acquire = r.flag("writer_acquire", all([op.eq_to(2), writers.eq_to(0)]));
    let writer_release = r.flag("writer_release", all([op.eq_to(3), writers.eq_to(1)]));

    r.set_state(
        &readers,
        when(
            reader_acquire,
            readers.clone() + 1,
            when(reader_release, readers.clone() - 1, readers.clone()),
        ),
    );
    r.set_state(
        &writers,
        when(writer_acquire, 1, when(writer_release, 0, writers.clone())),
    );
    let laws = vec![
        r.law("single_writer", writers.at_most(1)),
        r.law(
            "writer_excludes_readers",
            writers.eq_to(1).implies(readers.eq_to(0)),
        ),
    ];
    let machine = r.build();

    // Role 1: Reader (valid)
    let mut rr = RuleBuilder::new("buggy_rwlock_reader");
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

    // Role 2: Buggy Writer (missing `readers == 0`)
    let mut rw = RuleBuilder::new("buggy_rwlock_writer");
    let w_op = rw.input("op");
    let w_readers = rw.state("readers", 0);
    let w_writers = rw.state("writers", 0);
    let w_acq = rw.flag("writer_acquire", all([w_op.eq_to(0), w_writers.eq_to(0)]));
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

    let buggy_spec = ConcurrentProtocolSpec {
        name: "buggy_rwlock_protocol".into(),
        roles: vec![
            "buggy_rwlock_reader".into(),
            "buggy_rwlock_writer".into(),
        ],
        machine,
        laws,
        step_laws: Vec::new(),
        role_machines: vec![
            (
                "buggy_rwlock_reader".into(),
                reader_machine,
                r_laws,
                Vec::new(),
            ),
            (
                "buggy_rwlock_writer".into(),
                writer_machine,
                w_laws,
                Vec::new(),
            ),
        ],
    };

    let report = verify_concurrent_protocol(&buggy_spec);
    assert!(
        !report.all_proven,
        "buggy rwlock missing `readers == 0` guard must be refuted"
    );
    assert!(!report.machine_proven);
    assert!(
        !report.owicki_gries_conflict_free,
        "Owicki-Gries must also detect writer interference on reader's mutual-exclusion law"
    );
    assert!(
        !report.conflict_report.interference_conflicts.is_empty(),
        "expected non-empty Owicki-Gries interference_conflicts"
    );
}
