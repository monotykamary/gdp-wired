//! Comprehensive unit, schema, tampering, CLI, and cross-language TS-parity tests for
//! `gdp-wired-interchange` (v1.0, v1.1 & v1.2).

use gdp_wired_interchange::{
    Certificate, Columns, DagGoalCert, FORMAT, FormatError, GoalCert, QGoalCert, Rank,
    check_certificate, check_document, dec_c, dec_dag_cert, dec_e, dec_lin, decided_by, enc_c,
    enc_dag_cert, enc_e, enc_law, enc_lin, enc_machine, from_interchange, goals_of, resolved,
    same_json, to_interchange, try_goals_of,
};
use gdp_wired_ir::{
    BigInt, BigRat, C, CInst, CNode, Cyclic, E, Fact, Fairness, FnDef, Fold, GhostDef, Goal,
    Helpful, History, HistoryPrune, HistoryRelation, KInduction, Law, LawsProof, Lin, Liveness,
    Loop, Machine, MachineLaws, MapUpdate, Measure, MeasureComp, MeasureFold, NamedC, Progress,
    QC, QE, QGoal, QLaw, QMachine, QTreePair, Recur, Recurrence, RecurrenceProofs, RecurrenceUse,
    SAFE_MAX, SomeProof, SomeProofMap, SomeWitness, Step, StepDef, StepLaw, StepProof, StepWhen,
    TermObligation, Tree, Use,
};
use gdp_wired_kernel::{DagCert, DagCertNode, DagLit, term_column};
use indexmap::IndexMap;
use serde_json::{Value, json};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn fixtures_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
}

fn load_fixture(name: &str) -> Value {
    let path = fixtures_dir().join(format!("{name}.json"));
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read fixture {}: {e}", path.display()));
    serde_json::from_str(&text)
        .unwrap_or_else(|e| panic!("failed to parse fixture {}: {e}", path.display()))
}

// --- 1. Cross-language parity with real TS-generated certificates (all 13 kinds + tampered) ------

#[test]
fn ts_parity_all_13_kinds_accepted_and_roundtrip() {
    let valid_fixtures = [
        ("goals_column", "goals", "1.0"),
        ("dag_goals_pebbling_18", "dagGoals", "1.2"),
        ("dag_goals_column", "dagGoals", "1.2"),
        ("qgoals", "qgoals", "1.0"),
        ("laws_cap", "laws", "1.0"),
        ("step_laws_budget", "stepLaws", "1.0"),
        ("k_induction", "kInduction", "1.0"),
        ("progress_cap", "progress", "1.0"),
        ("liveness_1_0", "liveness", "1.0"),
        ("liveness_1_1_strong", "liveness", "1.1"),
        ("loop_down", "loop", "1.0"),
        ("recur", "recur", "1.0"),
        ("fold_size", "fold", "1.0"),
        ("cyclic_cap", "cyclic", "1.0"),
        ("qmachine", "qmachine", "1.0"),
        ("termination_1_0", "termination", "1.0"),
        ("termination_1_1", "termination", "1.1"),
    ];

    for (name, expected_kind, expected_version) in valid_fixtures {
        let doc = load_fixture(name);

        // Decode & verify version/meta
        let (cert, version, meta) =
            from_interchange(&doc).unwrap_or_else(|e| panic!("{name}: from_interchange failed: {e}"));
        assert_eq!(cert.kind(), expected_kind, "{name}: kind mismatch");
        assert_eq!(version, expected_version, "{name}: version mismatch");

        // Re-encode & verify exact round-trip (resolved + same_json)
        let reencoded =
            to_interchange(&cert, meta.clone()).unwrap_or_else(|e| panic!("{name}: to_interchange failed: {e}"));
        assert_eq!(
            reencoded["version"].as_str(),
            Some(expected_version),
            "{name}: emitted version must be minimal"
        );
        assert!(
            same_json(&resolved(&reencoded), &resolved(&doc)),
            "{name}: resolved round-trip mismatch"
        );

        // Decode again and assert structural equality of Rust Certificate
        let (cert2, version2, meta2) = from_interchange(&reencoded).unwrap();
        assert_eq!(cert, cert2, "{name}: certificate round-trip equality failed");
        assert_eq!(version, version2);
        assert_eq!(meta, meta2);

        // Standalone check_document must accept with no malformation
        let report = check_document(&doc);
        assert!(
            report.malformed.is_none(),
            "{name}: unexpected malformed: {:?}",
            report.malformed
        );
        assert_eq!(report.kind.as_deref(), Some(expected_kind));
        assert!(
            report.accepted,
            "{name}: valid TS certificate was refused: {:?}",
            report.claims
        );
        assert!(!report.claims.is_empty(), "{name}: expected claims");
        assert!(report.claims.iter().all(|c| c.accepted && c.why.is_none()));

        // goals_of extraction must also produce an accepted goals/qgoals document
        let extracted = try_goals_of(&cert)
            .unwrap_or_else(|e| panic!("{name}: try_goals_of failed: {e}"));
        let extracted_again = goals_of(&cert);
        assert_eq!(extracted, extracted_again);
        let expected_goal_kind = if matches!(cert, Certificate::QGoals { .. } | Certificate::QMachine { .. }) {
            "qgoals"
        } else if matches!(cert, Certificate::DagGoals { .. }) {
            "dagGoals"
        } else {
            "goals"
        };
        assert_eq!(extracted.kind(), expected_goal_kind);
        let extracted_doc = to_interchange(&extracted, None).unwrap();
        let extracted_report = check_document(&extracted_doc);
        assert!(
            extracted_report.accepted && extracted_report.malformed.is_none(),
            "{name}: goals_of check failed: {extracted_report:?}"
        );
    }
}

#[test]
fn ts_parity_all_tampered_twins_refused() {
    let tampered_fixtures = [
        ("goals_column_tampered", "goals"),
        ("dag_goals_pebbling_18_tampered", "dagGoals"),
        ("dag_goals_column_tampered", "dagGoals"),
        ("qgoals_tampered", "qgoals"),
        ("laws_cap_tampered", "laws"),
        ("step_laws_budget_tampered", "stepLaws"),
        ("k_induction_tampered", "kInduction"),
        ("progress_cap_tampered", "progress"),
        ("liveness_1_0_tampered", "liveness"),
        ("liveness_1_1_strong_tampered", "liveness"),
        ("loop_down_tampered", "loop"),
        ("recur_tampered", "recur"),
        ("fold_size_tampered", "fold"),
        ("cyclic_cap_tampered", "cyclic"),
        ("qmachine_tampered", "qmachine"),
        ("termination_1_1_tampered", "termination"),
    ];

    for (name, expected_kind) in tampered_fixtures {
        let doc = load_fixture(name);
        let report = check_document(&doc);
        assert!(
            report.malformed.is_none(),
            "{name}: tampered twin should be well-formed but refused, got malformed: {:?}",
            report.malformed
        );
        assert_eq!(report.kind.as_deref(), Some(expected_kind));
        assert!(!report.accepted, "{name}: tampered twin was wrongly accepted!");
        assert!(
            report.claims.iter().any(|c| !c.accepted && c.why.is_some()),
            "{name}: expected refused claim with reason"
        );
    }
}

// --- 2. Version 1.0 vs 1.1 gating & decided_by table --------------------------------------------

#[test]
fn version_1_0_vs_1_1_gating_and_meta_preservation() {
    // 1.0 document stamped as 1.1 must STILL be accepted (1.1 reader reads 1.0 and 1.1; guard
    // compares at document's version).
    let mut laws_v11 = load_fixture("laws_cap");
    laws_v11["version"] = Value::String("1.1".into());
    let r = check_document(&laws_v11);
    assert!(r.malformed.is_none(), "1.1-stamped 1.0 doc malformed: {:?}", r.malformed);
    assert!(r.accepted);
    // Meta is preserved across from_interchange -> to_interchange
    let (cert, ver, meta) = from_interchange(&laws_v11).unwrap();
    assert_eq!(ver, "1.1");
    assert_eq!(meta, Some(json!({"producer": "ts-test"})));
    // Re-encoding emits lowest version ("1.0")
    let out = to_interchange(&cert, meta).unwrap();
    assert_eq!(out["version"], "1.0");
    assert_eq!(out["meta"], json!({"producer": "ts-test"}));

    // Meta explicitly set to null round-trips cleanly
    let mut laws_null_meta = load_fixture("laws_cap");
    laws_null_meta["meta"] = Value::Null;
    assert!(check_document(&laws_null_meta).accepted);

    // 1.1 liveness downgraded to version 1.0 MUST be refused as malformed mentioning 1.1
    let mut liv_bad = load_fixture("liveness_1_1_strong");
    liv_bad["version"] = Value::String("1.0".into());
    let r = check_document(&liv_bad);
    assert!(!r.accepted);
    assert!(
        r.malformed.as_deref().unwrap_or("").contains("1.1"),
        "expected 1.1 error, got {:?}",
        r.malformed
    );

    // 1.1 liveness with ONLY `fairness: "weak"` downgraded to 1.0 is also refused
    let mut liv_weak_v10 = load_fixture("liveness_1_0");
    liv_weak_v10["liveness"]["fairness"] = Value::String("weak".into());
    let r = check_document(&liv_weak_v10);
    assert!(!r.accepted);
    assert!(r.malformed.as_deref().unwrap_or("").contains("1.1"));

    // 1.1 termination with measure.comp.fold downgraded to 1.0 MUST be refused
    let mut term_bad = load_fixture("termination_1_1");
    term_bad["version"] = Value::String("1.0".into());
    let r = check_document(&term_bad);
    assert!(!r.accepted);
    assert!(
        r.malformed.as_deref().unwrap_or("").contains("1.1"),
        "expected 1.1 error, got {:?}",
        r.malformed
    );

    // 1.2-stamped 1.0 and 1.1 documents MUST be accepted (forward minor-version compat)
    let mut laws_v12 = load_fixture("laws_cap");
    laws_v12["version"] = Value::String("1.2".into());
    let r = check_document(&laws_v12);
    assert!(r.malformed.is_none(), "1.2-stamped 1.0 doc malformed: {:?}", r.malformed);
    assert!(r.accepted);
    let mut liv_v12 = load_fixture("liveness_1_1_strong");
    liv_v12["version"] = Value::String("1.2".into());
    let r = check_document(&liv_v12);
    assert!(r.malformed.is_none(), "1.2-stamped 1.1 doc malformed: {:?}", r.malformed);
    assert!(r.accepted);

    // 1.2 dagGoals downgraded to 1.0 or 1.1 MUST be refused as malformed mentioning 1.2
    for bad_ver in ["1.0", "1.1"] {
        let mut dag_bad = load_fixture("dag_goals_pebbling_18");
        dag_bad["version"] = Value::String(bad_ver.into());
        let r = check_document(&dag_bad);
        assert!(!r.accepted);
        assert!(
            r.malformed.as_deref().unwrap_or("").contains("1.2"),
            "expected 1.2 error for version {bad_ver}, got {:?}",
            r.malformed
        );
    }
}

#[test]
fn decided_by_covers_all_14_kinds() {
    assert_eq!(decided_by("goals"), "kernel.ts check");
    assert_eq!(decided_by("dagGoals"), "dag-cert.ts checkDagGoal");
    assert_eq!(decided_by("qgoals"), "kernel.ts checkQTree");
    assert_eq!(decided_by("laws"), "kernel.ts checkLaws");
    assert_eq!(decided_by("stepLaws"), "kernel.ts checkStepLaws");
    assert_eq!(decided_by("kInduction"), "kernel.ts checkKInduction");
    assert_eq!(decided_by("progress"), "kernel.ts checkLaws, progressObligations");
    assert_eq!(decided_by("liveness"), "kernel.ts livenessParts, checkStepLaws");
    assert_eq!(decided_by("loop"), "kernel.ts loopObligations");
    assert_eq!(decided_by("recur"), "kernel.ts checkRecur");
    assert_eq!(decided_by("fold"), "kernel.ts foldObligations");
    assert_eq!(decided_by("cyclic"), "cyclic.ts refuseCyclic");
    assert_eq!(decided_by("qmachine"), "kernel.ts checkQMachine");
    assert_eq!(decided_by("termination"), "cyclic.ts refuseCyclic");
    assert_eq!(decided_by("unknown"), "the kernel");
}

// --- 3. Schema refusals, name validation, safe ints, tuples, columns, and same_json guard --------

#[test]
fn schema_refusals_and_strict_validation() {
    let base = load_fixture("laws_cap");

    let assert_refused = |mutate: &dyn Fn(&mut Value), needle: &str| {
        let mut d = base.clone();
        mutate(&mut d);
        let err = from_interchange(&d).expect_err("expected FormatError");
        assert!(
            err.0.contains(needle),
            "expected error containing {needle:?}, got: {}",
            err.0
        );
    };

    // Wrong format / version / kind / unknown field
    assert_refused(&|d| d["format"] = json!("other"), FORMAT);
    assert_refused(&|d| d["version"] = json!("2.0"), "version");
    assert_refused(&|d| d["kind"] = json!("bogus"), "kind");
    assert_refused(&|d| d["extra"] = json!(1), "no field extra");
    assert_refused(&|d| d["machine"]["extra"] = json!(true), "no field extra");

    // Non-object root
    assert!(from_interchange(&json!(42)).is_err());

    // Strict name validation: empty, __proto__, canonical array indices "0", "7", "42"
    assert_refused(&|d| d["machine"]["params"] = json!([""]), "a name");
    assert_refused(&|d| d["machine"]["params"] = json!(["__proto__"]), "a name");
    assert_refused(&|d| d["machine"]["params"] = json!(["0"]), "a name");
    assert_refused(&|d| d["machine"]["params"] = json!(["7"]), "a name");
    assert_refused(&|d| d["machine"]["params"] = json!(["42"]), "a name");

    // Duplicate record key
    assert_refused(
        &|d| {
            d["machine"]["state"]
                .as_array_mut()
                .unwrap()
                .push(json!(["used", {"op": "const", "value": 0}]));
        },
        "twice",
    );

    // Duplicate tree goal key and __proto__ tree goal key
    assert_refused(
        &|d| {
            let first = d["proof"]["trees"][0].clone();
            d["proof"]["trees"].as_array_mut().unwrap().push(first);
        },
        "twice",
    );
    assert_refused(
        &|d| {
            d["proof"]["trees"][0][0] = json!("__proto__");
        },
        "twice",
    );

    // Safe integer bounds and non-natural values
    assert_refused(
        &|d| d["machine"]["state"][0][1] = json!({"op": "const", "value": 0.5}),
        "safe integer",
    );
    assert_refused(
        &|d| d["machine"]["state"][0][1] = json!({"op": "const", "value": -1}),
        "natural",
    );
    assert_refused(
        &|d| d["machine"]["state"][0][1] = json!({"op": "const", "value": SAFE_MAX + 1}),
        "safe integer",
    );

    // Missing columns table when tree references {"col": 0}
    let mut no_cols = load_fixture("goals_column");
    no_cols.as_object_mut().unwrap().remove("columns");
    let r = check_document(&no_cols);
    assert!(!r.accepted);
    assert!(
        r.malformed.as_deref().unwrap_or("").contains("column"),
        "expected column error, got {:?}",
        r.malformed
    );
}

#[test]
fn refuses_tuple_terms_tuple_cells_and_unsupported_machine_fields() {
    let tup = E::tup(E::konst(2), E::konst(3));
    let proj = E::proj(1, tup.clone());
    for e in [
        tup.clone(),
        proj.clone(),
        E::get("M", tup.clone()),
        E::get("M", proj.clone()),
    ] {
        let err = enc_e(&e, "term").unwrap_err();
        assert!(err.0.contains("tuple terms are not supported"), "{err}");
    }
    for raw in [
        json!({"op": "tup", "a": {"op": "const", "value": 1}, "b": {"op": "const", "value": 2}}),
        json!({"op": "proj", "k": 0, "a": {"op": "var", "name": "x"}}),
    ] {
        let err = dec_e(&raw, "term").unwrap_err();
        assert!(err.0.contains("tuple terms are not supported"), "{err}");
    }

    // Tuple-keyed cells on both encode and decode
    let mut bad_lin = Lin::zero();
    bad_lin.terms.insert("M[⟨a:1|b:1⟩]".to_string(), 1);
    let mut wcols = Columns::writer();
    let err = enc_lin(&bad_lin, &mut wcols, "row").unwrap_err();
    assert!(err.0.contains("tuple-keyed cells are not supported"), "{err}");

    let rcols = Columns::reader(vec![]);
    let err = dec_lin(
        &json!([null, [1, {"cell": "M", "key": [null, [1, "⟨a|b⟩"]]}]]),
        &rcols,
        "row",
    )
    .unwrap_err();
    assert!(err.0.contains("tuple-keyed cells are not supported"), "{err}");

    // Finite quantifier on C::All and Law
    let finite_c = C::All {
        key: "k".into(),
        keys: None,
        c: Box::new(C::le(E::var("k"), E::konst(1))),
        witness: None,
        finite: Some("N".into()),
    };
    assert!(enc_c(&finite_c, "c").unwrap_err().0.contains("finite"));
    assert!(
        dec_c(
            &json!({"op": "all", "key": "k", "c": {"op": "<=", "a": {"op": "var", "name": "k"}, "b": {"op": "const", "value": 1}}, "finite": "N"}),
            "c"
        )
        .is_err()
    );

    let mut law = Law::new("L", C::le(E::konst(0), E::konst(0)));
    law.finite = Some("N".into());
    assert!(enc_law(&law, "law").unwrap_err().0.contains("finite"));

    // Bigint & unsupported machine fields
    let mut m = Machine {
        name: "m".into(),
        bigint: Some(true),
        ..Machine::default()
    };
    assert!(enc_machine(&m, "m").unwrap_err().0.contains("bigint"));

    m.bigint = None;
    m.sums = Some(IndexMap::new());
    assert!(enc_machine(&m, "m").unwrap_err().0.contains("sums"));

    m.sums = None;
    m.counts = Some(IndexMap::new());
    assert!(enc_machine(&m, "m").unwrap_err().0.contains("counts"));
}

#[test]
fn lin_roundtrip_preserves_order_zero_const_null_const_cells_monomials_and_columns() {
    let col_term = E::min(E::var("a"), E::var("b"));
    let col_name = term_column(&col_term);

    // Distinguish null constant vs explicit 0 constant, preserve exact insertion order and 0 coefs
    let mut l_null = Lin::zero();
    l_null.terms.insert("z".into(), 0);
    l_null.terms.insert("a".into(), 3);
    l_null.terms.insert(col_name.clone(), -2);
    l_null.terms.insert("M[a:1,b:-1]".into(), 4);
    l_null.terms.insert("M[N[x:1]:1]".into(), 5);
    l_null.terms.insert("M[]".into(), 6);
    l_null.terms.insert("M[x:1]*a".into(), -7);

    let mut wcols = Columns::writer();
    let j_null = enc_lin(&l_null, &mut wcols, "row").unwrap();
    assert_eq!(j_null[0], Value::Null);
    assert_eq!(j_null[1], json!([0, "z"]));
    assert_eq!(j_null[2], json!([3, "a"]));
    assert_eq!(j_null[3], json!([-2, {"col": 0}]));
    assert_eq!(j_null[4], json!([4, {"cell": "M", "key": [null, [1, "a"], [-1, "b"]]}]));
    assert_eq!(
        j_null[5],
        json!([5, {"cell": "M", "key": [null, [1, {"cell": "N", "key": [null, [1, "x"]]}]]}])
    );
    assert_eq!(j_null[6], json!([6, {"cell": "M", "key": [null]}]));
    assert_eq!(
        j_null[7],
        json!([-7, {"mono": [{"cell": "M", "key": [null, [1, "x"]]}, "a"]}])
    );

    let rcols = Columns::reader(vec![col_term.clone()]);
    let decoded = dec_lin(&j_null, &rcols, "row").unwrap();
    assert_eq!(decoded, l_null);
    let keys_order: Vec<&String> = decoded.terms.keys().collect();
    assert_eq!(
        keys_order,
        vec![
            "z",
            "a",
            col_name.as_str(),
            "M[a:1,b:-1]",
            "M[N[x:1]:1]",
            "M[]",
            "M[x:1]*a"
        ]
    );

    // Explicit 0 constant vs null constant
    let mut l_zero = Lin::zero();
    l_zero.terms.insert("1".into(), 0);
    l_zero.terms.insert("x".into(), 1);
    let mut wcols2 = Columns::writer();
    let j_zero = enc_lin(&l_zero, &mut wcols2, "row").unwrap();
    assert_eq!(j_zero, json!([0, [1, "x"]]));
    let dec_zero = dec_lin(&j_zero, &rcols, "row").unwrap();
    assert!(dec_zero.has_constant_key());
    assert_eq!(dec_zero.constant(), 0);
    assert_ne!(dec_zero.canon(), Lin::v("x").canon());

    // Monomial refuses column factor and < 2 factors
    assert!(
        dec_lin(&json!([null, [1, {"mono": ["a", {"col": 0}]}]]), &rcols, "row").is_err()
    );
    assert!(dec_lin(&json!([null, [1, {"mono": ["a"]}]]), &rcols, "row").is_err());

    // Duplicate atom in Lin is refused
    assert!(dec_lin(&json!([null, [1, "x"], [2, "x"]]), &rcols, "row").is_err());

    // Plain variable name cannot be "1" or contain reserved chars
    for bad in ["1", "a*b", "a[b]", "a:1", "a,b", "⟦0⟧"] {
        assert!(dec_lin(&json!([null, [1, bad]]), &rcols, "row").is_err());
    }
}

#[test]
fn same_json_guard_catches_noncanonical_monomial_cell_key_and_neg_zero_rat() {
    // 1. Unsorted monomial factors ["b", "a"] -> read back as ["a", "b"] -> malformed
    let bad_mono = json!({
        "format": FORMAT,
        "version": "1.0",
        "kind": "goals",
        "goals": [{
            "name": "g",
            "hyps": [],
            "tree": {
                "split": [null, [1, {"mono": ["b", "a"]}]],
                "yes": {"leaf": []},
                "no": {"leaf": []}
            }
        }]
    });
    let r = check_document(&bad_mono);
    assert!(!r.accepted);
    assert!(
        r.malformed.as_deref().unwrap_or("").contains("not the same"),
        "expected read-back guard failure, got: {r:?}"
    );

    // 2. Unsorted cell key [null, [1, "b"], [1, "a"]] -> canonicalized to a then b -> malformed
    let bad_cell = json!({
        "format": FORMAT,
        "version": "1.0",
        "kind": "goals",
        "goals": [{
            "name": "g",
            "hyps": [],
            "tree": {
                "split": [null, [1, {"cell": "M", "key": [null, [1, "b"], [1, "a"]]}]],
                "yes": {"leaf": []},
                "no": {"leaf": []}
            }
        }]
    });
    let r = check_document(&bad_cell);
    assert!(!r.accepted);
    assert!(
        r.malformed.as_deref().unwrap_or("").contains("not the same"),
        "expected read-back guard failure, got: {r:?}"
    );

    // 3. Rational numerator "-0" -> written back as "0" -> malformed
    let bad_rat = json!({
        "format": FORMAT,
        "version": "1.0",
        "kind": "qgoals",
        "goals": [{
            "name": "q",
            "hyps": [{"op": "<", "a": {"op": "const", "q": {"num": "-0", "den": "1"}}, "b": {"op": "const", "q": {"num": "0", "den": "1"}}}],
            "tree": {"leaf": [["input", 0]]}
        }]
    });
    let r = check_document(&bad_rat);
    assert!(!r.accepted);
    assert!(
        r.malformed.as_deref().unwrap_or("").contains("not the same"),
        "expected read-back guard failure, got: {r:?}"
    );

    // 4. Column permutation in `columns` table IS accepted by `resolved` + `same_json`
    let mut perm_doc = load_fixture("goals_column");
    perm_doc["columns"]
        .as_array_mut()
        .unwrap()
        .insert(0, json!({"op": "var", "name": "unused"}));
    // Re-point {"col": 0} -> {"col": 1}
    perm_doc["goals"][0]["tree"]["split"][1][1]["col"] = json!(1);
    let r = check_document(&perm_doc);
    assert!(r.malformed.is_none(), "reordered columns failed guard: {r:?}");
    assert!(r.accepted);

    // 5. same_json handles -0.0 == 0 and object key order independence
    assert!(same_json(&json!({"a": 1, "b": 0}), &json!({"b": -0.0, "a": 1})));
    assert!(!same_json(&json!({"a": 1}), &json!({"a": 1, "b": 2})));
}

#[test]
fn prototype_property_names_false_claims_refused_true_claims_accepted() {
    // Mirrors interchange/interchange.test.ts lines 155-174
    let cell = json!({"op": "get", "map": "constructor", "key": {"op": "add", "a": {"op": "var", "name": "s"}, "b": {"op": "const", "value": 1}}});
    let counter = json!({
        "format": FORMAT, "version": "1.0", "kind": "laws",
        "machine": {
            "name": "counter", "params": [], "inputs": [],
            "state": [["s", {"op": "const", "value": 0}]],
            "maps": [["constructor", 0]],
            "step": {
                "state": [["s", {"op": "add", "a": {"op": "var", "name": "s"}, "b": {"op": "const", "value": 1}}]],
                "maps": [["constructor", {"key": {"op": "const", "value": 0}, "value": {"op": "const", "value": 0}}]]
            }
        },
        "laws": [{"name": "L", "holds": {"op": "<=", "a": {"op": "var", "name": "s"}, "b": cell}}],
        "proof": {
            "instances": [["L", []]],
            "trees": [
                ["L @start", {"leaf": [["input", 0]]}],
                ["L @step", {"split": [2, [1, "s"]], "yes": {"leaf": [["input", 0], ["input", 3], ["combine", 0, 1, 1, 1]]}, "no": {"leaf": [["input", 2]]}}]
            ]
        }
    });
    let still = json!({
        "format": FORMAT, "version": "1.0", "kind": "stepLaws",
        "machine": {
            "name": "still", "params": [], "inputs": [],
            "state": [["s", {"op": "const", "value": 0}]],
            "maps": [["constructor", 0]],
            "step": {"state": [["s", {"op": "var", "name": "s"}]]}
        },
        "laws": [],
        "stepLaws": [{"name": "frame", "then": {"op": "=", "a": {"op": "get", "map": "constructor'", "key": {"op": "var", "name": "k"}}, "b": {"op": "var", "name": "k"}}, "forall": "k"}],
        "proof": {
            "laws": {"instances": [], "trees": []},
            "instances": [],
            "perStep": [["frame", []]],
            "trees": [["frame @step law", {"leaf": [["input", 0]]}]]
        }
    });
    for doc in [counter, still] {
        let r = check_document(&doc);
        assert!(r.malformed.is_none(), "unexpected malformed: {:?}", r.malformed);
        assert!(!r.accepted, "false claim with prototype name was accepted");
    }

    // Rename cap fixture's identifiers to JS Object.prototype names and verify acceptance
    fn rename(v: &Value) -> Value {
        match v {
            Value::String(s) => Value::String(
                match s.as_str() {
                    "cap" => "constructor",
                    "amt" => "toString",
                    "k" => "valueOf",
                    "used" => "hasOwnProperty",
                    other => other,
                }
                .to_string(),
            ),
            Value::Array(xs) => Value::Array(xs.iter().map(rename).collect()),
            Value::Object(m) => Value::Object(
                m.iter()
                    .map(|(k, val)| {
                        let nv = if k == "kind" || k == "format" || k == "version" {
                            val.clone()
                        } else {
                            rename(val)
                        };
                        (k.clone(), nv)
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let renamed = rename(&load_fixture("laws_cap"));
    let r = check_document(&renamed);
    assert!(r.malformed.is_none(), "renamed cap malformed: {:?}", r.malformed);
    assert!(r.accepted, "renamed cap refused: {r:?}");
    let (cert, _, _) = from_interchange(&renamed).unwrap();
    let g_doc = to_interchange(&goals_of(&cert), None).unwrap();
    assert!(check_document(&g_doc).accepted);
}

// --- 4. Rich optional schema structures round-trip (History, Recurrence, Law extras, Cut/Sq/Prod) -

#[test]
fn rich_optional_schema_constructs_roundtrip() {
    // Machine with history, fns + recurrence + proofs, inputMaps, MapUpdate::Each, C::All, Law with witness/ex
    let mut state = IndexMap::new();
    state.insert("s".into(), E::konst(0));
    let mut maps = IndexMap::new();
    maps.insert("M".into(), 0);
    let mut flags = IndexMap::new();
    flags.insert(
        "ok".into(),
        C::All {
            key: "k".into(),
            keys: Some(vec!["k2".into()]),
            c: Box::new(C::le(E::get("M", E::var("k")), E::var("p"))),
            witness: Some(Box::new(E::konst(0))),
            finite: None,
        },
    );
    let mut step_maps = IndexMap::new();
    step_maps.insert(
        "M".into(),
        MapUpdate::Each {
            each: "j".into(),
            value: E::get("M", E::var("j")),
        },
    );
    let mut sums = IndexMap::new();
    sums.insert("tot".into(), E::var("r.a"));
    let mut queries = IndexMap::new();
    queries.insert("q".into(), E::var("r.a"));
    let history = History {
        keep: C::le(E::konst(0), E::var("a")),
        record: vec!["a".into()],
        sums,
        queries,
        relations: Some(vec![HistoryRelation {
            when: C::le(E::konst(0), E::konst(0)),
            holds: C::le(E::var("tot"), E::var("q")),
        }]),
        prune: Some(HistoryPrune {
            order: "a".into(),
            after: E::var("p"),
        }),
    };
    let mut sub_m = Machine {
        name: "sub".into(),
        ..Machine::default()
    };
    sub_m.state.insert("x".into(), E::konst(0));
    let mut rec_uses = IndexMap::new();
    rec_uses.insert(
        "g".into(),
        RecurrenceUse {
            arity: 1,
            lean: Some("g_lean".into()),
        },
    );
    let mut fns = IndexMap::new();
    fns.insert(
        "f".into(),
        FnDef {
            js: "(k) => k".into(),
            lean: Some("fun k => k".into()),
            arity: Some(1),
            call: Some("(k) => k".into()),
            recur: Some(Recurrence {
                args: vec!["n".into()],
                zero: E::konst(0),
                next: E::add(E::var("n"), E::konst(1)),
                lemmas: vec![NamedC {
                    name: "l1".into(),
                    holds: C::le(E::konst(0), E::var("n")),
                }],
                between: vec![NamedC {
                    name: "b1".into(),
                    holds: C::eq(E::var("n"), E::var("n")),
                }],
                uses: rec_uses,
                proofs: Some(RecurrenceProofs {
                    lemmas: Some(Box::new(MachineLaws {
                        machine: sub_m.clone(),
                        laws: vec![Law::new("trivial", C::le(E::konst(0), E::konst(0)))],
                    })),
                    between: None,
                }),
            }),
            direct: None,
        },
    );
    let machine = Machine {
        name: "rich".into(),
        params: vec!["p".into()],
        inputs: vec!["a".into()],
        state,
        maps: Some(maps),
        input_maps: Some(vec!["IM".into()]),
        step: StepDef {
            flags: Some(flags),
            state: None,
            maps: Some(step_maps),
        },
        pre: Some(C::le(E::konst(0), E::var("p"))),
        assume: Some(C::flag("ok")),
        history: Some(history),
        fns: Some(fns),
        facts: Some(vec![Law::new("f0", C::le(E::konst(0), E::var("p")))]),
        ..Machine::default()
    };

    let mut wit_terms = IndexMap::new();
    wit_terms.insert("w".into(), E::konst(0));
    let mut wit_ghost = IndexMap::new();
    wit_ghost.insert(
        "gw".into(),
        GhostDef {
            start: E::konst(0),
            step: E::var("s"),
        },
    );
    let mut ex_sub = IndexMap::new();
    ex_sub.insert("w".into(), E::konst(0));
    let law = Law {
        name: "ex_law".into(),
        holds: C::le(E::var("s"), E::var("p")),
        forall: Some("k".into()),
        keys: Some(vec!["k2".into()]),
        finite: None,
        stated: Some(C::le(E::var("s"), E::var("p"))),
        some: Some(vec!["w".into()]),
        witness: Some(SomeWitness {
            terms: Some(wit_terms),
            ghost: Some(wit_ghost),
        }),
        ex: Some(SomeProof {
            vars: vec!["w".into()],
            body: C::le(E::var("w"), E::var("p")),
            sub: Some(ex_sub),
            ghost: Some(true),
            map: None,
        }),
    };

    // Tree with Cut, squares, and products
    let leaf_with_extras = Tree::Leaf {
        leaf: vec![
            Step::Input { index: 0 },
            Step::Combine {
                a: 0,
                b: 0,
                ma: 2,
                mb: 2,
            },
            Step::Cut { of: 1, g: 2 },
        ],
        squares: Some(vec![Lin::v("s")]),
        products: Some(vec![(0, 1)]),
    };
    let mut trees = IndexMap::new();
    trees.insert("ex_law @start".into(), leaf_with_extras);
    let cert = Certificate::Laws {
        machine,
        laws: vec![law.clone()],
        proof: LawsProof {
            instances: IndexMap::new(),
            trees,
        },
    };
    let doc = to_interchange(&cert, Some(json!({"tag": "rich"}))).unwrap();
    let (decoded, version, meta) = from_interchange(&doc).unwrap();
    assert_eq!(version, "1.0");
    assert_eq!(meta, Some(json!({"tag": "rich"})));
    assert_eq!(decoded, cert);

    // SomeProof with ghost: false or map: Some(...) must be refused on encode
    let mut bad_law = law.clone();
    bad_law.ex.as_mut().unwrap().ghost = Some(false);
    assert!(enc_law(&bad_law, "law").is_err());

    let mut bad_law2 = law;
    bad_law2.ex.as_mut().unwrap().map = Some(SomeProofMap {
        name: "M".into(),
        at: E::konst(0),
    });
    assert!(enc_law(&bad_law2, "law").is_err());
}

#[test]
fn step_law_when_one_vs_many_and_liveness_and_loop_rank_shapes() {
    // StepWhen::One vs StepWhen::Many round-trip identically
    let mut m = Machine {
        name: "m".into(),
        ..Machine::default()
    };
    m.state.insert("s".into(), E::konst(0));
    let sl_one = StepLaw {
        name: "one".into(),
        when: Some(StepWhen::One(C::le(E::konst(0), E::var("s")))),
        then: C::le(E::konst(0), E::var("s'")),
        forall: Some("k".into()),
        keys: Some(vec!["k2".into()]),
        steps: Some(1),
    };
    let sl_many = StepLaw {
        name: "many".into(),
        when: Some(StepWhen::Many(vec![C::le(E::konst(0), E::var("s"))])),
        then: C::le(E::konst(0), E::var("s'")),
        forall: None,
        keys: None,
        steps: Some(1),
    };
    let cert = Certificate::StepLaws {
        machine: m.clone(),
        laws: vec![],
        step_laws: vec![sl_one, sl_many],
        proof: StepProof::default(),
    };
    let doc = to_interchange(&cert, None).unwrap();
    assert!(doc["stepLaws"][0]["when"].is_object());
    assert!(doc["stepLaws"][1]["when"].is_array());
    let (dec, _, _) = from_interchange(&doc).unwrap();
    assert_eq!(dec, cert);

    // Loop with tuple rank vs scalar rank
    let loop_def = Loop {
        name: "lp".into(),
        params: vec!["p".into()],
        inputs: vec![],
        state: IndexMap::from([("i".into(), E::var("p"))]),
        cond: C::lt(E::konst(0), E::var("i")),
        body: IndexMap::from([("i".into(), E::sub(E::var("i"), E::konst(1)))]),
        pre: Some(C::le(E::konst(0), E::var("p"))),
        assume: None,
    };
    let loop_lex = Certificate::Loop {
        loop_def: loop_def.clone(),
        laws: vec![],
        rank: Rank::Many(vec![E::var("i"), E::konst(0)]),
        trees: IndexMap::new(),
    };
    let doc_lex = to_interchange(&loop_lex, None).unwrap();
    assert!(doc_lex["rank"].is_array());
    assert_eq!(from_interchange(&doc_lex).unwrap().0, loop_lex);

    // Liveness with scalar rank vs list rank
    let liv_scalar = Certificate::Liveness {
        machine: m.clone(),
        laws: vec![],
        liveness: Liveness {
            name: "lv".into(),
            from: C::le(E::konst(0), E::konst(0)),
            to: C::le(E::konst(0), E::konst(0)),
            rank: vec![E::var("s")],
            request: None,
            helpful: Some(vec![Helpful {
                when: None,
                request: IndexMap::new(),
            }]),
            fairness: Some(Fairness::Weak),
            levels: Some(vec![0]),
        },
        proof: StepProof::default(),
        rank_scalar: true,
    };
    let doc_liv = to_interchange(&liv_scalar, None).unwrap();
    assert_eq!(doc_liv["version"], "1.1");
    assert!(doc_liv["liveness"]["rank"].is_object());
    assert_eq!(from_interchange(&doc_liv).unwrap().0, liv_scalar);

    // Empty laws / empty goals / empty termination behave cleanly
    let empty_laws = Certificate::Laws {
        machine: m,
        laws: vec![],
        proof: LawsProof::default(),
    };
    let claims = check_certificate(&empty_laws);
    assert_eq!(claims.len(), 1);
    assert_eq!(claims[0].name, "(no claims)");
    assert!(claims[0].accepted);

    let empty_term = Certificate::Termination {
        functions: vec!["f".into()],
        text: "f".into(),
        measures: vec![Measure {
            comps: vec![MeasureComp {
                coef: vec![1],
                c: 0,
                fold: Some(MeasureFold {
                    fn_name: "sz".into(),
                    of: 0,
                }),
            }],
        }],
        obligations: vec![],
    };
    let term_doc = to_interchange(&empty_term, None).unwrap();
    assert_eq!(term_doc["version"], "1.1");
    let term_rep = check_document(&term_doc);
    assert!(term_rep.accepted && term_rep.malformed.is_none());
}

#[test]
fn rational_unreduced_and_arbitrary_precision_roundtrip() {
    // Huge rational > u64::MAX and unreduced 2/4 round-trip verbatim without loss or premature reduction
    let big_num: BigInt = "1234567890123456789012345678901234567890".parse().unwrap();
    let big_den: BigInt = "987654321098765432109876543210987654321".parse().unwrap();
    let unreduced = BigRat {
        num: BigInt::from(2i64),
        den: BigInt::from(4i64),
    };
    let qg = QGoalCert {
        goal: QGoal {
            name: "big_q".into(),
            hyps: vec![
                QC::Le {
                    a: Box::new(QE::Var { name: "x".into() }),
                    b: Box::new(QE::Const { q: unreduced }),
                },
                QC::Lt {
                    a: Box::new(QE::Const {
                        q: BigRat {
                            num: big_num,
                            den: big_den,
                        },
                    }),
                    b: Box::new(QE::Var { name: "x".into() }),
                },
            ],
        },
        tree: Tree::Leaf {
            leaf: vec![Step::Input { index: 0 }],
            squares: None,
            products: None,
        },
    };
    let cert = Certificate::QGoals { goals: vec![qg] };
    let doc = to_interchange(&cert, None).unwrap();
    let (dec, _, _) = from_interchange(&doc).unwrap();
    assert_eq!(dec, cert);
    // Unreduced 2/4 passes the read-back same_json guard (not malformed; simply refused by leaf)
    let rep = check_document(&doc);
    assert!(rep.malformed.is_none(), "unexpected malformed: {:?}", rep.malformed);
    assert!(!rep.accepted);
}

#[test]
fn non_panicking_on_adversarial_certificates() {
    // Un-inlined flag in goals, recur, cyclic, etc. must never panic in check_document
    let flag_goal = json!({
        "format": FORMAT, "version": "1.0", "kind": "goals",
        "goals": [{"name": "bad_flag", "hyps": [{"op": "flag", "name": "f"}], "tree": {"leaf": [["input", 0]]}}]
    });
    let r = check_document(&flag_goal);
    assert!(r.malformed.is_none());
    assert!(!r.accepted);

    let flag_cyclic = json!({
        "format": FORMAT, "version": "1.0", "kind": "cyclic",
        "cyclic": {
            "facts": [],
            "nodes": [{
                "name": "n", "hyps": [{"op": "flag", "name": "f"}],
                "concl": {"op": "<=", "a": {"op": "const", "value": 0}, "b": {"op": "const", "value": 0}},
                "rank": [], "insts": [], "uses": [], "main": {"leaf": []}
            }]
        }
    });
    let r = check_document(&flag_cyclic);
    assert!(r.malformed.is_none());
    assert!(!r.accepted);

    // Negative step index in combine/cut refused cleanly without panic
    let neg_step = json!({
        "format": FORMAT, "version": "1.0", "kind": "goals",
        "goals": [{"name": "neg", "hyps": [], "tree": {"leaf": [["combine", -1, 0, 1, 1]]}}]
    });
    let r = check_document(&neg_step);
    assert!(!r.accepted && r.malformed.is_some());

    // Zero multiplier in combine parses cleanly and is refused by kernel (not malformed)
    let zero_mult = json!({
        "format": FORMAT, "version": "1.0", "kind": "goals",
        "goals": [{"name": "zm", "hyps": [], "tree": {"leaf": [["input", 0], ["combine", 0, 0, 0, 1]]}}]
    });
    let r = check_document(&zero_mult);
    assert!(r.malformed.is_none());
    assert!(!r.accepted);
}

// --- 5. Standalone CLI binary (`gdp-wired-check`) tests ------------------------------------------

#[test]
fn cli_binary_file_stdin_json_goals_and_exit_codes() {
    let bin = env!("CARGO_BIN_EXE_gdp-wired-check");
    let laws_path = fixtures_dir().join("laws_cap.json");
    let tampered_path = fixtures_dir().join("laws_cap_tampered.json");

    // 1. Single valid file -> exit 0, text output
    let out = Command::new(bin).arg(&laws_path).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("accepted (laws, by kernel.ts checkLaws)"));
    assert!(stdout.contains("  accepted  under"));
    assert!(stdout.contains("  accepted  cell"));

    // 2. Single tampered file with --json -> exit 1, Report object (not array)
    let out = Command::new(bin)
        .args(["--json"])
        .arg(&tampered_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["kind"], "laws");
    assert_eq!(parsed["accepted"], false);

    // 3. Multiple files with --json -> array of {file, report}, exit 1 because one is tampered
    let out = Command::new(bin)
        .args(["--json"])
        .arg(&laws_path)
        .arg(&tampered_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let arr: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(arr.as_array().unwrap().len(), 2);
    assert_eq!(arr[0]["report"]["accepted"], true);
    assert_eq!(arr[1]["report"]["accepted"], false);

    // 4. Stdin with no args AND with `-`
    let laws_bytes = fs::read(&laws_path).unwrap();
    for args in [vec!["--json"], vec!["--json", "-"]] {
        let mut child = Command::new(bin)
            .args(&args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(&laws_bytes).unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(0));
        let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["accepted"], true);
    }

    // 5. `--goals <out.json>` writes a valid goals certificate that gdp-wired-check accepts
    let goals_out = std::env::temp_dir().join(format!(
        "gdp_wired_check_goals_{}.json",
        std::process::id()
    ));
    let out = Command::new(bin)
        .arg("--goals")
        .arg(&goals_out)
        .arg(&laws_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let out2 = Command::new(bin)
        .args(["--json"])
        .arg(&goals_out)
        .output()
        .unwrap();
    let _ = fs::remove_file(&goals_out);
    assert_eq!(out2.status.code(), Some(0));
    let parsed: Value = serde_json::from_slice(&out2.stdout).unwrap();
    assert_eq!(parsed["kind"], "goals");
    assert_eq!(parsed["accepted"], true);

    // 6. Invalid JSON on stdin -> exit 1 with malformed "not JSON: ..."
    let mut child = Command::new(bin)
        .args(["--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.as_mut().unwrap().write_all(b"{broken").unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["accepted"], false);
    assert!(parsed["malformed"].as_str().unwrap().starts_with("not JSON:"));

    // 7. Bad CLI usage (`--goals` without value or unknown flag) -> exit 2
    let out = Command::new(bin).arg("--goals").output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    let out = Command::new(bin).arg("--unknown-flag").output().unwrap();
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn cyclic_and_termination_edge_cases_and_format_error_display() {
    // Explicitly check FormatError Display + PartialEq
    let err = FormatError::new("doc.field", "expected nat");
    assert_eq!(err.to_string(), "doc.field: expected nat");

    // Manual QMachine, Fold, Progress, Recur, Cyclic, KInduction construction check
    let mut cnode_uses_subst = IndexMap::new();
    cnode_uses_subst.insert("a".into(), E::var("a"));
    let cyc = Cyclic {
        facts: vec![Fact {
            name: "f".into(),
            keys: vec!["k".into()],
            holds: C::le(E::konst(0), E::var("k")),
        }],
        nodes: vec![CNode {
            name: "n0".into(),
            hyps: vec![C::lt(E::konst(0), E::konst(0))],
            concl: C::eq(E::konst(0), E::konst(1)),
            rank: vec![E::var("a")],
            insts: vec![CInst {
                fact: 0,
                at: vec![E::konst(0)],
            }],
            uses: vec![Use {
                node: 0,
                subst: cnode_uses_subst,
                guard: C::lt(E::konst(0), E::konst(0)),
                premises: vec![Tree::Leaf {
                    leaf: vec![Step::Input { index: 0 }],
                    squares: None,
                    products: None,
                }],
                descent: Tree::Leaf {
                    leaf: vec![Step::Input { index: 0 }],
                    squares: None,
                    products: None,
                },
            }],
            main: Tree::Leaf {
                leaf: vec![Step::Input { index: 0 }],
                squares: None,
                products: None,
            },
        }],
    };
    let cert = Certificate::Cyclic { cyclic: cyc.clone() };
    let doc = to_interchange(&cert, None).unwrap();
    let r = check_document(&doc);
    assert!(r.malformed.is_none());
    assert!(r.accepted);

    // Reuse in Termination 1.0
    let term = Certificate::Termination {
        functions: vec!["f".into()],
        text: "f(a) by a".into(),
        measures: vec![Measure {
            comps: vec![MeasureComp {
                coef: vec![1],
                c: 0,
                fold: None,
            }],
        }],
        obligations: vec![TermObligation {
            function: "f".into(),
            law: "rec".into(),
            cyclic: cyc,
        }],
    };
    let doc_t = to_interchange(&term, None).unwrap();
    assert_eq!(doc_t["version"], "1.0");
    assert!(check_document(&doc_t).accepted);

    // Check remaining imported IR types are used cleanly (Fold, Progress, Recur, QMachine, KInduction)
    let _: Option<(Fold, Progress, Recur, QMachine, QLaw, QTreePair, KInduction)> = None;

    // Hand-built GoalCert with Cut (`2x <= 1` and `-2x <= -1` -> cut by 2 -> `x <= 0` and `-x <= -1` -> combine -> `1 <= 0`)
    let cut_goal = GoalCert {
        goal: Goal::new(
            "cut_test",
            vec![
                C::le(E::mul(2, E::var("x")), E::konst(1)),
                C::le(E::konst(1), E::mul(2, E::var("x"))),
            ],
        ),
        tree: Tree::Leaf {
            leaf: vec![
                Step::Input { index: 0 }, // 2x - 1 <= 0
                Step::Cut { of: 0, g: 2 }, // x + ceil(-1/2) = x + 0 <= 0
                Step::Input { index: 1 }, // -2x + 1 <= 0
                Step::Cut { of: 2, g: 2 }, // -x + ceil(1/2) = -x + 1 <= 0
                Step::Combine {
                    a: 1,
                    b: 3,
                    ma: 1,
                    mb: 1,
                }, // 1 <= 0
            ],
            squares: None,
            products: None,
        },
    };
    let cut_cert = Certificate::Goals {
        goals: vec![cut_goal],
    };
    let cut_doc = to_interchange(&cut_cert, None).unwrap();
    let cut_rep = check_document(&cut_doc);
    assert!(cut_rep.malformed.is_none());
    assert!(cut_rep.accepted, "cut goal refused: {cut_rep:?}");
}

// --- 6. Interchange v1.2 `dagGoals` codec, CLI binary, and tamper coverage -----------------------

#[test]
fn v12_dag_goals_codec_cli_and_tamper_coverage() {
    // Direct enc_dag_cert / dec_dag_cert round-trip including empty/explicit products & squares
    let trivial_goal = Goal::new(
        "trivial_dag",
        vec![
            C::le(E::var("x"), E::konst(0)),
            C::le(E::konst(1), E::var("x")),
        ],
    );
    let dag = DagCert {
        nodes: vec![DagCertNode::Leaf {
            lits: vec![],
            leaf: vec![
                Step::Input { index: 0 },
                Step::Input { index: 1 },
                Step::Combine {
                    a: 0,
                    b: 1,
                    ma: 1,
                    mb: 1,
                },
            ],
            products: Some(vec![]),
            squares: Some(vec![]),
        }],
    };
    let mut wcols = Columns::writer();
    let jdag = enc_dag_cert(&dag, &mut wcols, "dag").unwrap();
    let rcols = Columns::reader(vec![]);
    assert_eq!(dec_dag_cert(&jdag, &rcols, "dag").unwrap(), dag);

    let cert = Certificate::DagGoals {
        goals: vec![DagGoalCert {
            goal: trivial_goal,
            dag: dag.clone(),
        }],
    };
    let doc = to_interchange(&cert, None).unwrap();
    assert_eq!(doc["version"], "1.2");
    assert_eq!(doc["kind"], "dagGoals");
    let r = check_document(&doc);
    assert!(r.malformed.is_none());
    assert!(r.accepted);

    // Malformed dag node rejections
    assert!(dec_dag_cert(&json!({"nodes": [{"kind": "bogus"}]}), &rcols, "dag").is_err());
    assert!(
        dec_dag_cert(
            &json!({"nodes": [{"kind": "res", "yes": -1, "no": 0, "pivot": [null, [1, "x"]]}]}),
            &rcols,
            "dag"
        )
        .is_err()
    );
    assert!(
        dec_dag_cert(
            &json!({"nodes": [{"kind": "res", "yes": 0, "no": 0, "pivot": [null, [1, "x"]], "extra": 1}]}),
            &rcols,
            "dag"
        )
        .is_err()
    );
    assert!(
        dec_dag_cert(
            &json!({"nodes": [{"kind": "leaf", "lits": [{"lin": [null, [1, "x"]], "holds": "yes"}], "leaf": []}]}),
            &rcols,
            "dag"
        )
        .is_err()
    );

    // Standalone `gdp-wired-check` binary accepts TS-emitted pebbling-18 and refuses tampered twin!
    let bin = env!("CARGO_BIN_EXE_gdp-wired-check");
    let peb_path = fixtures_dir().join("dag_goals_pebbling_18.json");
    let peb_tampered_path = fixtures_dir().join("dag_goals_pebbling_18_tampered.json");
    let col_path = fixtures_dir().join("dag_goals_column.json");

    let out = Command::new(bin).arg(&peb_path).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("accepted (dagGoals, by dag-cert.ts checkDagGoal)"),
        "unexpected stdout: {stdout}"
    );
    assert!(stdout.contains("  accepted  pebbling-18"));

    let out_bad = Command::new(bin)
        .args(["--json"])
        .arg(&peb_tampered_path)
        .output()
        .unwrap();
    assert_eq!(out_bad.status.code(), Some(1));
    let parsed_bad: Value = serde_json::from_slice(&out_bad.stdout).unwrap();
    assert_eq!(parsed_bad["kind"], "dagGoals");
    assert_eq!(parsed_bad["accepted"], false);
    assert!(parsed_bad["malformed"].is_null());

    // `--goals` on a dagGoals file writes a valid dagGoals v1.2 document accepted by gdp-wired-check
    let goals_out = std::env::temp_dir().join(format!(
        "gdp_wired_check_dag_goals_{}.json",
        std::process::id()
    ));
    let out_g = Command::new(bin)
        .arg("--goals")
        .arg(&goals_out)
        .arg(&col_path)
        .output()
        .unwrap();
    assert_eq!(out_g.status.code(), Some(0));
    let out_g2 = Command::new(bin)
        .args(["--json"])
        .arg(&goals_out)
        .output()
        .unwrap();
    let _ = fs::remove_file(&goals_out);
    assert_eq!(out_g2.status.code(), Some(0));
    let parsed_g2: Value = serde_json::from_slice(&out_g2.stdout).unwrap();
    assert_eq!(parsed_g2["kind"], "dagGoals");
    assert_eq!(parsed_g2["accepted"], true);

    // Ensure DagLit is exercised cleanly
    let _lit = DagLit {
        lin: Lin::v("x"),
        holds: true,
    };
}
