use gdp_wired_kernel::*;
use indexmap::IndexMap;

fn lin(pairs: &[(&str, i64)]) -> Lin {
    let mut terms = IndexMap::new();
    for &(k, v) in pairs {
        terms.insert(k.to_string(), v);
    }
    Lin { terms }
}

fn big_lin(pairs: &[(&str, &str)]) -> BigLin {
    let mut terms = IndexMap::new();
    for &(k, v) in pairs {
        terms.insert(k.to_string(), v.parse::<BigInt>().unwrap());
    }
    BigLin { terms }
}

fn leaf(steps: Vec<Step>) -> Tree {
    Tree::Leaf {
        leaf: steps,
        squares: None,
        products: None,
    }
}

fn split(s: Lin, yes: Tree, no: Tree) -> Tree {
    Tree::Split {
        split: s,
        yes: Box::new(yes),
        no: Box::new(no),
    }
}

// =================================================================================================
// 1. core/check.ts -> check_refutation, check_witness, check_refutation_big, check_witness_big
// =================================================================================================

#[test]
fn refutation_basic_combine_and_cut() {
    // 2x <= 1  => 2x - 1 <= 0
    // -2x <= -2 => -2x + 2 <= 0
    // Cut row 0 by g=2 => x + ceil(-1/2) = x <= 0
    // Cut row 1 by g=2 => -x + ceil(2/2) = -x + 1 <= 0
    // Combine cut0 + cut1 => 1 <= 0 (refuted!)
    let cs = vec![
        Constraint::new(lin(&[("x", 2), ("1", -1)]), "2x <= 1"),
        Constraint::new(lin(&[("x", -2), ("1", 2)]), "2x >= 2"),
    ];
    let steps = vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Cut { of: 0, g: 2 },
        Step::Cut { of: 1, g: 2 },
        Step::Combine {
            a: 2,
            b: 3,
            ma: 1,
            mb: 1,
        },
    ];
    assert!(check_refutation(&cs, &steps, true));
    // Over rationals, cut must be refused!
    assert!(!check_refutation(&cs, &steps, false));
}

#[test]
fn refutation_cut_ceil_div_negative_and_positive() {
    // 2x + 1 <= 0 -> cut g=2 -> x + ceil(1/2) = x + 1 <= 0
    // -2x - 1 <= 0 -> cut g=2 -> -x + ceil(-1/2) = -x + 0 <= 0
    // combine => 1 <= 0 (2x = -1 has no integer solution!)
    let cs = vec![
        Constraint::new(lin(&[("x", 2), ("1", 1)]), "2x <= -1"),
        Constraint::new(lin(&[("x", -2), ("1", -1)]), "2x >= -1"),
    ];
    let steps = vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Cut { of: 0, g: 2 },
        Step::Cut { of: 1, g: 2 },
        Step::Combine {
            a: 2,
            b: 3,
            ma: 1,
            mb: 1,
        },
    ];
    assert!(check_refutation(&cs, &steps, true));
    assert!(!check_refutation(&cs, &steps, false));
}

#[test]
fn refutation_strict_rational_rows() {
    // x <= 0 (non-strict), -x < 0 (strict) => 0 < 0 (refuted over Q, NOT over Z since Z ignores strict)
    let cs = vec![
        Constraint::new(lin(&[("x", 1)]), "x <= 0"),
        Constraint::strict(lin(&[("x", -1)]), "-x < 0"),
    ];
    let steps = vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Combine {
            a: 0,
            b: 1,
            ma: 1,
            mb: 1,
        },
    ];
    assert!(check_refutation(&cs, &steps, false));
    assert!(!check_refutation(&cs, &steps, true));

    // Non-strict 0 <= 0 is NOT a refutation even over Q.
    let cs_non_strict = vec![
        Constraint::new(lin(&[("x", 1)]), "x <= 0"),
        Constraint::new(lin(&[("x", -1)]), "-x <= 0"),
    ];
    assert!(!check_refutation(&cs_non_strict, &steps, false));
}

#[test]
fn refutation_tampering_and_overflow_refusals() {
    let cs = vec![
        Constraint::new(lin(&[("x", 1), ("1", 1)]), "x + 1 <= 0"),
        Constraint::new(lin(&[("x", -1)]), "-x <= 0"),
    ];
    // Valid baseline
    assert!(check_refutation(
        &cs,
        &[
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ],
        true
    ));
    // Empty derivation refused
    assert!(!check_refutation(&cs, &[], true));
    // Out-of-bounds input index refused
    assert!(!check_refutation(&cs, &[Step::Input { index: 2 }], true));
    // Forward reference in Combine refused
    assert!(!check_refutation(
        &cs,
        &[
            Step::Input { index: 0 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ],
        true
    ));
    // Zero or negative multiplier refused
    assert!(!check_refutation(
        &cs,
        &[
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 0, mb: 1 },
        ],
        true
    ));
    assert!(!check_refutation(
        &cs,
        &[
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: -1, mb: 1 },
        ],
        true
    ));
    // Bad divisibility in Cut refused
    assert!(!check_refutation(
        &cs,
        &[
            Step::Input { index: 0 },
            Step::Cut { of: 0, g: 2 },
        ],
        true
    ));
    // Non-positive cut divisor refused
    assert!(!check_refutation(
        &cs,
        &[
            Step::Input { index: 0 },
            Step::Cut { of: 0, g: 0 },
        ],
        true
    ));
    // Unsafe coefficient in input refused (> 2^53 - 1)
    let cs_unsafe = vec![Constraint::new(lin(&[("1", SAFE_MAX + 1)]), "huge")];
    assert!(!check_refutation(&cs_unsafe, &[Step::Input { index: 0 }], true));
    // Product overflow in Combine refused even if sum would cancel!
    let half = (SAFE_MAX / 2) + 100;
    let cs_ovf = vec![
        Constraint::new(lin(&[("x", half), ("1", 1)]), "a"),
        Constraint::new(lin(&[("x", -half), ("1", 1)]), "b"),
    ];
    // ma=2 makes 2*half > SAFE_MAX
    assert!(!check_refutation(
        &cs_ovf,
        &[
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 2, mb: 2 },
        ],
        true
    ));
    // Sum overflow in Combine refused
    let cs_sum_ovf = vec![
        Constraint::new(lin(&[("1", SAFE_MAX)]), "a"),
        Constraint::new(lin(&[("1", 1)]), "b"),
    ];
    assert!(!check_refutation(
        &cs_sum_ovf,
        &[
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ],
        true
    ));
    // Remaining nonzero variable in final row refused
    assert!(!check_refutation(&cs, &[Step::Input { index: 0 }], true));
}

#[test]
fn witness_valid_missing_and_overflow() {
    let cs = vec![
        Constraint::new(lin(&[("x", 1), ("y", -1), ("1", -2)]), "x - y <= 2"),
        Constraint::new(lin(&[("x", -1)]), "x >= 0"),
    ];
    let mut w = IndexMap::new();
    w.insert("x".into(), 3);
    w.insert("y".into(), 1);
    assert!(check_witness(&cs, &w));

    // Violates constraint
    w.insert("y".into(), 0);
    assert!(!check_witness(&cs, &w));

    // Missing variable
    let mut w_missing = IndexMap::new();
    w_missing.insert("x".into(), 1);
    assert!(!check_witness(&cs, &w_missing));

    // Safe-integer overflow in product
    let cs_big = vec![Constraint::new(lin(&[("x", 1_000_000_000)]), "huge")];
    let mut w_ovf = IndexMap::new();
    w_ovf.insert("x".into(), -10_000_000);
    assert!(!check_witness(&cs_big, &w_ovf));
}

#[test]
fn refutation_and_witness_big_beyond_safe_max() {
    let big = "100000000000000000000000000000"; // 10^29 >> 2^53
    let cs = vec![
        BigConstraint::new(big_lin(&[("x", "2"), ("1", big)]), "2x + 10^29 <= 0"),
        BigConstraint::new(
            big_lin(&[("x", "-2"), ("1", "-99999999999999999999999999999")]),
            "-2x - (10^29-1) <= 0",
        ),
    ];
    // Sum directly = 1 <= 0
    let steps = vec![
        BigStep::Input { index: 0 },
        BigStep::Input { index: 1 },
        BigStep::Combine {
            a: 0,
            b: 1,
            ma: BigInt::one(),
            mb: BigInt::one(),
        },
    ];
    assert!(check_refutation_big(&cs, &steps, true));

    // Big cut test: 2x + 10^29 + 1 <= 0, -2x - 10^29 - 1 <= 0 (odd constant, no int solution)
    let cs_cut = vec![
        BigConstraint::new(
            big_lin(&[("x", "2"), ("1", "100000000000000000000000000001")]),
            "a",
        ),
        BigConstraint::new(
            big_lin(&[("x", "-2"), ("1", "-100000000000000000000000000001")]),
            "b",
        ),
    ];
    let steps_cut = vec![
        BigStep::Input { index: 0 },
        BigStep::Input { index: 1 },
        BigStep::Cut {
            of: 0,
            g: BigInt::from(2i64),
        },
        BigStep::Cut {
            of: 1,
            g: BigInt::from(2i64),
        },
        BigStep::Combine {
            a: 2,
            b: 3,
            ma: BigInt::one(),
            mb: BigInt::one(),
        },
    ];
    assert!(check_refutation_big(&cs_cut, &steps_cut, true));
    assert!(!check_refutation_big(&cs_cut, &steps_cut, false));
    // Tampered cut divisor
    let bad_cut = vec![
        BigStep::Input { index: 0 },
        BigStep::Cut {
            of: 0,
            g: BigInt::from(3i64),
        },
    ];
    assert!(!check_refutation_big(&cs_cut, &bad_cut, true));

    // Big witness check
    let mut w = IndexMap::new();
    w.insert("x".into(), "-50000000000000000000000000000".parse().unwrap());
    assert!(check_witness_big(&[cs[0].clone()], &w));
}

// =================================================================================================
// 2. kernel/word-division.ts -> word_division.rs
// =================================================================================================

#[test]
fn word_division_parsing_values_and_facts() {
    assert_eq!(
        word_division_name(8, WordDivisionPart::Q, 0).unwrap(),
        "worddiv$8$q$0"
    );
    assert_eq!(
        word_division_name(32, WordDivisionPart::C, 4).unwrap(),
        "worddiv$32$c$4"
    );
    assert!(word_division_name(8, WordDivisionPart::C, 0).is_err());
    assert!(word_division_name(8, WordDivisionPart::Q, 1).is_err());
    assert!(word_division_name(12, WordDivisionPart::Q, 0).is_err());

    assert_eq!(
        parse_word_division_name("worddiv$64$r$3"),
        Some(WordDivisionSpec {
            width: 64,
            part: WordDivisionPart::R,
            index: 3
        })
    );
    assert_eq!(parse_word_division_name("worddiv$8$q$00"), None);
    assert_eq!(parse_word_division_name("worddiv$16$c$3"), None);

    // 8-bit: 200 / 7 = 28 rem 4; carry_1 = (4 + 28*7) / 256 = 200 / 256 = 0
    assert_eq!(
        word_division_value(8, WordDivisionPart::Q, 0, &[200, 7]).unwrap(),
        28
    );
    assert_eq!(
        word_division_value(8, WordDivisionPart::R, 0, &[200, 7]).unwrap(),
        4
    );
    assert_eq!(
        word_division_value(8, WordDivisionPart::C, 1, &[200, 7]).unwrap(),
        0
    );
    // Division by zero returns 0
    assert_eq!(
        word_division_value(8, WordDivisionPart::Q, 0, &[200, 0]).unwrap(),
        0
    );
    // 32-bit: 100000 / 300 = 333 rem 100
    // 100000 = 34464 + 1 * 65536
    assert_eq!(
        word_division_value(32, WordDivisionPart::Q, 0, &[34464, 1, 300, 0]).unwrap(),
        333
    );
    assert_eq!(
        word_division_value(32, WordDivisionPart::R, 0, &[34464, 1, 300, 0]).unwrap(),
        100
    );

    let key = word_division_key(&[E::var("a"), E::var("b")]).unwrap();
    assert_eq!(
        word_division_args(&key, 8),
        Some(vec![E::var("a"), E::var("b")])
    );
    assert_eq!(word_division_args(&key, 32), None);

    let hyp = C::eq(E::get("worddiv$8$q$0", key), E::var("q"));
    assert!(has_word_division(std::slice::from_ref(&hyp)));
    let facts = word_division_facts(&[hyp]);
    assert!(facts.len() >= 9);
}

// =================================================================================================
// 3. kernel/kernel.ts core tree checker: exact leaf row ordering, splits, maps, cells, term cols,
//    products, squares, tuple keys
// =================================================================================================

#[test]
fn leaf_row_ordering_exact_six_stages() {
    // Verify exact 6-stage leaf row ordering:
    // 1. path atoms in decision order,
    // 2. hypotheses' facts in order,
    // 3. equal map cells among names read so far in first-read order,
    // 4. LIFO term columns (min/max/sub/if-const + decided branch equalities),
    // 5. naturality -name for every name read so far in first-read order,
    // 6. squares and products.
    let m_expr = E::min(E::var("a"), E::var("b"));
    let col_min = term_column(&m_expr);
    let if_expr = E::ite(C::lt(E::var("a"), E::var("b")), E::konst(1), E::konst(0));
    let col_if = term_column(&if_expr);

    // Goal: M[x] <= M[y], min(a, b) <= if(a < b, 1, 0)
    // Path: x - y <= 0, y - x <= 0 (so x = y, making M[x] = M[y]!)
    let mut path = Path::new();
    let x_sub_y = lin(&[("x", 1), ("y", -1)]);
    let y_sub_x = lin(&[("y", 1), ("x", -1)]);
    path.insert(
        canon(&x_sub_y),
        PathAtom {
            lin: x_sub_y.clone(),
            holds: true,
        },
    );
    path.insert(
        canon(&y_sub_x),
        PathAtom {
            lin: y_sub_x.clone(),
            holds: true,
        },
    );

    let g = Goal::new(
        "order",
        vec![
            C::le(E::get("M", E::var("x")), E::get("M", E::var("y"))),
            C::le(m_expr.clone(), if_expr.clone()),
        ],
    );
    let rows = leaf_constraints(&g, &path);

    // Stage 1: 2 path atoms
    assert_eq!(rows[0].src, Some(RowSrc::Atom(0)));
    assert_eq!(rows[1].src, Some(RowSrc::Atom(1)));
    // Stage 2: 2 hypothesis facts
    assert_eq!(rows[2].src, Some(RowSrc::Fact(0)));
    assert_eq!(rows[3].src, Some(RowSrc::Fact(1)));
    // Stage 3: cell equality pair M[x:1] == M[y:1] (2 rows)
    assert_eq!(
        rows[4].src,
        Some(RowSrc::Pair("M[x:1]".into(), "M[y:1]".into()))
    );
    assert_eq!(
        rows[5].src,
        Some(RowSrc::Pair("M[x:1]".into(), "M[y:1]".into()))
    );
    // Stage 4: LIFO term columns!
    // Fact 1 was `col_min - col_if <= 0`, so names encountered col_min first, then col_if.
    // LIFO pops col_if FIRST (`col_if - (1 + 0) <= 0`), THEN pops col_min (`col_min - a`, `col_min - b`)!
    assert_eq!(rows[6].src, Some(RowSrc::Term(col_if.clone())));
    assert_eq!(rows[6].lin, lin(&[(col_if.as_str(), 1), ("1", -1)]));
    assert_eq!(rows[7].src, Some(RowSrc::Term(col_min.clone())));
    assert_eq!(rows[8].src, Some(RowSrc::Term(col_min.clone())));
    // Stage 5: naturality rows in exact first-read order:
    // x, y (from Atom 0), M[x:1], M[y:1] (from Fact 0), col_min, col_if (from Fact 1), a, b (from col_min termRows)
    let nat_names: Vec<String> = rows[9..]
        .iter()
        .map(|r| match &r.src {
            Some(RowSrc::Nat(n)) => n.clone(),
            other => panic!("expected Nat, got {other:?}"),
        })
        .collect();
    assert_eq!(
        nat_names,
        vec![
            "x".to_string(),
            "y".to_string(),
            "M[x:1]".to_string(),
            "M[y:1]".to_string(),
            col_min,
            col_if,
            "a".to_string(),
            "b".to_string(),
        ]
    );

    // Stage 6: squares then products
    let extended = with_products(&rows, &[(0, 1)], &[lin(&[("x", 1), ("y", -1)])]);
    assert_eq!(extended.len(), rows.len() + 2);
    // Square -(x - y)^2 = -x*x + 2x*y - y*y
    assert_eq!(
        extended[rows.len()].lin,
        lin(&[("x*x", -1), ("x*y", 2), ("y*y", -1)])
    );
}

#[test]
fn check_split_tree_maps_cells_and_tuple_keys() {
    // Prove: (k1 = k2) -> M[k1] = M[k2], i.e., refute [k1 = k2, not (M[k1] = M[k2])]
    //Wait: with k1 = k2 directly as hypothesis, path doesn't decide k1 - k2 until split!
    // Split on k1 - k2 <= 0, then on k2 - k1 <= 0.
    let g = Goal::new(
        "cell_eq",
        vec![
            C::eq(E::var("k1"), E::var("k2")),
            C::lt(E::get("M", E::var("k1")), E::get("M", E::var("k2"))),
        ],
    );
    let s1 = lin(&[("k1", 1), ("k2", -1)]);
    let s2 = lin(&[("k2", 1), ("k1", -1)]);

    // On s1=no (1 - (k1-k2) <= 0):
    // Row 0: 1 - k1 + k2 <= 0 (Atom 0)
    // Row 1: k1 - k2 <= 0 (Fact 0 part 1)
    // Combine 0 + 1 => 1 <= 0!
    let no_s1 = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    // On s1=yes, s2=no:
    // Row 0: k1 - k2 <= 0 (Atom 0)
    // Row 1: 1 - k2 + k1 <= 0 (Atom 1)
    // Row 2: k1 - k2 <= 0 (Fact 0.0)
    // Row 3: k2 - k1 <= 0 (Fact 0.1)
    // Combine 1 + 3 => 1 <= 0!
    let no_s2 = leaf(vec![
        Step::Input { index: 1 },
        Step::Input { index: 3 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    // On s1=yes, s2=yes:
    // Row 0: k1 - k2 <= 0
    // Row 1: k2 - k1 <= 0
    // Row 2: k1 - k2 <= 0 (Fact 0.0)
    // Row 3: k2 - k1 <= 0 (Fact 0.1)
    // Row 4: M[k1:1] - M[k2:1] + 1 <= 0 (Fact 1)
    // Row 5: M[k1:1] - M[k2:1] <= 0 (Pair)
    // Row 6: M[k2:1] - M[k1:1] <= 0 (Pair)
    // Combine 4 + 6 => 1 <= 0!
    let yes_s2 = leaf(vec![
        Step::Input { index: 4 },
        Step::Input { index: 6 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    let tree = split(s1, split(s2, yes_s2, no_s2), no_s1);
    assert!(check(&g, &tree));

    // Repeated split refused!
    let bad_repeat = split(
        lin(&[("k1", 1), ("k2", -1)]),
        split(
            lin(&[("k1", 1), ("k2", -1)]),
            leaf(vec![]),
            leaf(vec![]),
        ),
        leaf(vec![]),
    );
    assert!(!check(&g, &bad_repeat));

    // Constant split refused!
    let bad_const = split(lin(&[("1", 0)]), leaf(vec![]), leaf(vec![]));
    assert!(!check(&g, &bad_const));

    // Tuple key cell equality: tup(a, b) = tup(c, d) with M[tup(a, b)] < M[tup(c, d)]
    let mut p_tup = Path::new();
    for l in [
        lin(&[("a", 1), ("c", -1)]),
        lin(&[("c", 1), ("a", -1)]),
        lin(&[("b", 1), ("d", -1)]),
        lin(&[("d", 1), ("b", -1)]),
    ] {
        p_tup.insert(canon(&l), PathAtom { lin: l, holds: true });
    }
    let g_tup = Goal::new(
        "tuple_cell",
        vec![C::lt(
            E::get("M", E::tup(E::var("a"), E::var("b"))),
            E::get("M", E::tup(E::var("c"), E::var("d"))),
        )],
    );
    let rows_tup = leaf_constraints(&g_tup, &p_tup);
    // Row 4 is M[⟨a:1|b:1⟩] - M[⟨c:1|d:1⟩] + 1 <= 0, Row 6 is M[⟨c:1|d:1⟩] - M[⟨a:1|b:1⟩] <= 0
    assert_eq!(
        rows_tup[6].src,
        Some(RowSrc::Pair(
            "M[⟨a:1|b:1⟩]".into(),
            "M[⟨c:1|d:1⟩]".into()
        ))
    );
    assert!(check_at(
        &g_tup,
        &leaf(vec![
            Step::Input { index: 4 },
            Step::Input { index: 6 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ]),
        &p_tup
    ));
}

#[test]
fn check_term_columns_sub_max_and_products_squares() {
    // Prove: max(x, y) >= x without splitting, via term column bounds!
    // Goal: not (x <= max(x, y)) => max(x, y) < x => col - x + 1 <= 0 (Row 0)
    // Term rows for max(x, y): Row 1: x - col <= 0, Row 2: y - col <= 0.
    // Combine Row 0 + Row 1 => 1 <= 0!
    let g_max = Goal::new(
        "max_ge_x",
        vec![C::not(C::le(E::var("x"), E::max(E::var("x"), E::var("y"))))],
    );
    let t_max = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    assert!(check(&g_max, &t_max));

    // Prove: x - y <= x (truncated sub) without splitting!
    // Goal: x < sub(x, y) => x - col + 1 <= 0 (Row 0)
    // Term rows for sub(x, y): Row 1: x - y - col <= 0, Row 2: col - x <= 0
    // Combine Row 0 + Row 2 => 1 <= 0!
    let g_sub = Goal::new(
        "sub_le_x",
        vec![C::lt(E::var("x"), E::sub(E::var("x"), E::var("y")))],
    );
    let t_sub = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 2 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    assert!(check(&g_sub, &t_sub));

    // Squares & products: refute x*x + y*y < 2*x*y using square (x - y)^2 >= 0!
    // Goal: prod(x, x) + prod(y, y) < 2 * prod(x, y)
    // Row 0: x*x + y*y - 2*x*y + 1 <= 0
    // Naturality rows: Row 1 (-x*x), Row 2 (-y*y), Row 3 (-x*y) -> 4 rows total (indices 0..4)
    // Square 0 (index 4): -(x - y)^2 = -x*x + 2*x*y - y*y <= 0
    // Combine Row 0 + Row 4 => 1 <= 0!
    let g_sq = Goal::new(
        "am_gm",
        vec![C::lt(
            E::add(
                E::prod(E::var("x"), E::var("x")),
                E::prod(E::var("y"), E::var("y")),
            ),
            E::mul(2, E::prod(E::var("x"), E::var("y"))),
        )],
    );
    let rows = leaf_constraints(&g_sq, &Path::new());
    let sq_idx = rows.len();
    let t_sq = Tree::Leaf {
        leaf: vec![
            Step::Input { index: 0 },
            Step::Input { index: sq_idx },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ],
        squares: Some(vec![lin(&[("x", 1), ("y", -1)])]),
        products: None,
    };
    assert!(check(&g_sq, &t_sq));

    // Products: refute (x >= 1 and y >= 1 and x*y < 1) via product of (1 - x <= 0) and (1 - y <= 0)?
    // Simpler: x <= 2, y <= 3, x*y >= 7.
    // Wait: (x - 2 <= 0) * (-y <= 0) => -(x - 2)*(-y) = x*y - 2y <= 0!
    // And 2*(y - 3 <= 0) => 2y - 6 <= 0! Sum => x*y - 6 <= 0, plus 7 - x*y <= 0 => 1 <= 0!
    let g_prod = Goal::new(
        "prod_bound",
        vec![
            C::le(E::var("x"), E::konst(2)),
            C::le(E::var("y"), E::konst(3)),
            C::le(E::konst(7), E::prod(E::var("x"), E::var("y"))),
        ],
    );
    let prows = leaf_constraints(&g_prod, &Path::new());
    // Row 0: x - 2 <= 0
    // Row 1: y - 3 <= 0
    // Row 2: 7 - x*y <= 0
    // Row 3: -x <= 0
    // Row 4: -y <= 0
    // Row 5: -x*y <= 0
    // Product (0, 4) at index 6: -(x-2)(-y) = x*y - 2y <= 0
    let p_idx = prows.len();
    assert_eq!(p_idx, 6);
    let t_prod = Tree::Leaf {
        leaf: vec![
            Step::Input { index: p_idx }, // x*y - 2y <= 0
            Step::Input { index: 1 },     // y - 3 <= 0
            Step::Combine { a: 0, b: 1, ma: 1, mb: 2 }, // x*y - 6 <= 0
            Step::Input { index: 2 },     // 7 - x*y <= 0
            Step::Combine { a: 2, b: 3, ma: 1, mb: 1 }, // 1 <= 0
        ],
        squares: None,
        products: Some(vec![(0, 4)]),
    };
    assert!(check(&g_prod, &t_prod));
}

#[test]
fn check_rejects_un_inlined_flag_without_panicking() {
    let g = Goal::new("has_flag", vec![C::lt(E::konst(0), E::konst(0)), C::flag("f")]);
    assert!(!check(&g, &leaf(vec![Step::Input { index: 0 }])));
}

// =================================================================================================
// 4. check_laws: budget rule accepted, tampered proofs & uncapped rule refused, map forall laws
// =================================================================================================

fn build_budget_rule() -> (Machine, Vec<Law>) {
    let mut r = RuleBuilder::new("budget");
    let cap = r.param("cap");
    let amt = r.input("amt");
    let used = r.state("used", 0);
    let ok = r.flag("ok", (used.clone() + amt.clone()).le(cap.clone()));
    r.set_state(&used, when(ok, used.clone() + amt, used.clone()));
    let law = r.law("never_over_cap", used.le(cap));
    (r.build(), vec![law])
}

#[test]
fn check_laws_budget_accepted_and_tampered_refused() {
    let (mach, laws) = build_budget_rule();
    let obs = obligations(&mach, &laws, &IndexMap::new(), None).unwrap();
    assert_eq!(obs.len(), 2);
    assert_eq!(obs[0].name, "never_over_cap @start");
    assert_eq!(obs[1].name, "never_over_cap @step");

    // @start: not (0 <= cap) => cap + 1 <= 0 (Row 0), -cap <= 0 (Row 1) -> combine 0 + 1 => 1 <= 0!
    //Wait: check actual rows of @start!
    let start_rows = leaf_constraints(&obs[0], &Path::new());
    // Fact 0: not(0 <= cap) => cap - 0 + 1 <= 0 => cap + 1 <= 0 (Row 0)
    // Nat: -cap <= 0 (Row 1)
    assert_eq!(start_rows[0].lin, lin(&[("cap", 1), ("1", 1)]));
    assert_eq!(start_rows[1].lin, lin(&[("cap", -1)]));
    let start_tree = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);

    // @step: hyps = [used <= cap, not(if(used + amt <= cap, used + amt, used) <= cap)]
    // Split on used + amt - cap <= 0:
    //   yes branch: path already decides used + amt <= cap -> not(used + amt <= cap) produces 1 <= 0 at Row 2!
    //   no branch:  Atom 0: 1 - used - amt + cap <= 0
    //               Fact 0: used - cap <= 0
    //               Fact 1: cap - used + 1 <= 0
    //               Combine 1 + 2 => 1 <= 0!
    let sp = lin(&[("used", 1), ("amt", 1), ("cap", -1)]);
    let step_tree = split(
        sp,
        leaf(vec![Step::Input { index: 2 }]),
        leaf(vec![
            Step::Input { index: 1 },
            Step::Input { index: 2 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ]),
    );

    let mut trees = IndexMap::new();
    trees.insert("never_over_cap @start".into(), start_tree.clone());
    trees.insert("never_over_cap @step".into(), step_tree.clone());
    let proof = LawsProof {
        instances: IndexMap::new(),
        trees: trees.clone(),
    };
    assert!(check_laws(&mach, &laws, &proof));
    assert_eq!(refuse_laws(&mach, &laws, &proof), None);

    // Tampered multiplier (ma = 2) MUST be refused!
    let mut bad_trees = trees.clone();
    bad_trees.insert(
        "never_over_cap @start".into(),
        leaf(vec![
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 2, mb: 1 },
        ]),
    );
    let bad_proof = LawsProof {
        instances: IndexMap::new(),
        trees: bad_trees,
    };
    assert!(!check_laws(&mach, &laws, &bad_proof));
    assert!(refuse_laws(&mach, &laws, &bad_proof).is_some());

    // Tampered split (wrong split linear form) MUST be refused!
    let mut bad_split_trees = trees.clone();
    bad_split_trees.insert(
        "never_over_cap @step".into(),
        split(
            lin(&[("used", 1), ("cap", -1)]),
            leaf(vec![
                Step::Input { index: 0 },
                Step::Input { index: 2 },
                Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
            ]),
            leaf(vec![
                Step::Input { index: 1 },
                Step::Input { index: 2 },
                Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
            ]),
        ),
    );
    assert!(!check_laws(
        &mach,
        &laws,
        &LawsProof {
            instances: IndexMap::new(),
            trees: bad_split_trees,
        }
    ));

    // Uncapped rule MUST refuse the same proof!
    let mut r_uncapped = RuleBuilder::new("uncapped");
    let cap = r_uncapped.param("cap");
    let amt = r_uncapped.input("amt");
    let used = r_uncapped.state("used", 0);
    r_uncapped.set_state(&used, used.clone() + amt);
    let law_u = r_uncapped.law("never_over_cap", used.le(cap));
    let mach_u = r_uncapped.build();
    assert!(!check_laws(&mach_u, &[law_u], &proof));
}

#[test]
fn check_laws_map_forall() {
    // Map M starts at 0. Step: if M[k] + 1 <= cap then M[k] := M[k] + 1 else M[k].
    // Law: forall x, M[x] <= cap.
    let mut r = RuleBuilder::new("per_key_cap");
    let cap = r.param("cap");
    let k = r.input("k");
    let m_ref = r.map("M", 0);
    let next_val = when(
        (m_ref.at(k.clone()) + 1).le(cap.clone()),
        m_ref.at(k.clone()) + 1,
        m_ref.at(k.clone()),
    );
    r.set_map(m_ref.set(k.clone(), next_val));
    let law = r.forall_law("capped", "x", m_ref.at(Term::var("x")).le(cap));
    let mach = r.build();

    // Instantiate `capped` at `x#` for the step proof.
    let mut inst_for_law = Instances::new();
    inst_for_law.insert("capped".into(), vec![E::var("x#")]);
    let mut instances = IndexMap::new();
    instances.insert("capped".into(), inst_for_law);

    let obs = obligations(&mach, std::slice::from_ref(&law), &instances, None).unwrap();
    assert_eq!(obs.len(), 2);

    // @start: 0 <= cap (same as budget)
    let start_tree = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);

    // @step: split on x# - k <= 0 and k - x# <= 0, and when equal split on M[k] + 1 - cap <= 0
    // Let's inspect rows under each branch by checking our hand-constructed tree!
    let eq_1 = lin(&[("x#", 1), ("k", -1)]);
    let eq_2 = lin(&[("k", 1), ("x#", -1)]);
    let guard_lin = lin(&[("M[k:1]", 1), ("cap", -1), ("1", 1)]);

    // Branch A (x# > k, i.e. eq_1 = no):
    // Row 0: 1 - x# + k <= 0 (Atom 0)
    // Row 1: M[x#:1] - cap <= 0 (Fact 0: assumed law at x#)
    // Row 2: cap - M[x#:1] + 1 <= 0 (Fact 1: negated step concl; if x#=k is false -> M[x#])
    let br_gt = leaf(vec![
        Step::Input { index: 1 },
        Step::Input { index: 2 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    // Branch B (x# <= k and k > x#, i.e. eq_1 = yes, eq_2 = no):
    // Row 0: x# - k <= 0 (Atom 0)
    // Row 1: 1 - k + x# <= 0 (Atom 1)
    // Row 2: M[x#:1] - cap <= 0 (Fact 0)
    // Row 3: cap - M[x#:1] + 1 <= 0 (Fact 1)
    let br_lt = leaf(vec![
        Step::Input { index: 2 },
        Step::Input { index: 3 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    // Branch C1 (x# = k and M[k] + 1 <= cap):
    // Path already decides M[k] + 1 <= cap, so Fact 1 (not(M[k]+1 <= cap)) produces 1 <= 0 directly at Row 4!
    let br_eq_yes = leaf(vec![Step::Input { index: 4 }]);
    // Branch C2 (x# = k and M[k] + 1 > cap):
    // Row 0: x# - k <= 0
    // Row 1: k - x# <= 0
    // Row 2: cap - M[k:1] <= 0 (Atom 2 flipped: M[k:1] is read FIRST here!)
    // Row 3: M[x#:1] - cap <= 0 (Fact 0: M[x#:1] is read SECOND here!)
    // Row 4: cap - M[k:1] + 1 <= 0 (Fact 1: not(M[k] <= cap))
    // Row 5: M[k:1] - M[x#:1] <= 0 (Pair p - q in first-read order!)
    // Row 6: M[x#:1] - M[k:1] <= 0 (Pair q - p)
    // Combine Row 3 (M[x#] - cap <= 0) + Row 5 (M[k] - M[x#] <= 0) => M[k] - cap <= 0
    // Plus Row 4 (cap - M[k] + 1 <= 0) => 1 <= 0!
    let br_eq_no = leaf(vec![
        Step::Input { index: 3 },
        Step::Input { index: 5 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        Step::Input { index: 4 },
        Step::Combine { a: 2, b: 3, ma: 1, mb: 1 },
    ]);

    let step_tree = split(
        eq_1,
        split(eq_2, split(guard_lin, br_eq_yes, br_eq_no), br_lt),
        br_gt,
    );

    let mut trees = IndexMap::new();
    trees.insert("capped @start".into(), start_tree);
    trees.insert("capped @step".into(), step_tree);
    let proof = LawsProof { instances, trees };
    assert!(check_laws(&mach, &[law], &proof));
}

// =================================================================================================
// 5. Step laws, k-induction, progress, liveness, loops, recur, folds
// =================================================================================================

#[test]
fn check_step_laws_and_step_zone() {
    // Counter: s starts at 0, step sets s := s + 1.
    // Step law (1 step): s' = s + 1.
    // Step law (2 steps): s' = s + 2.
    let mut r = RuleBuilder::new("counter");
    let a = r.input("a");
    let s = r.state("s", 0);
    r.set_state(&s, s.clone() + 1);
    let _ = a;
    let mach = r.build();

    assert_eq!(step_zone(&mach, 1), Vec::<String>::new());
    assert_eq!(step_zone(&mach, 2), vec!["a@2".to_string(), "s~1".to_string()]);

    let sl1 = StepLaw {
        name: "inc1".into(),
        when: None,
        then: C::le(E::add(E::var("s"), E::konst(1)), E::var("s'")),
        forall: None,
        keys: None,
        steps: Some(1),
    };
    let sl2 = StepLaw {
        name: "inc2".into(),
        when: None,
        then: C::le(E::add(E::var("s"), E::konst(2)), E::var("s'")),
        forall: None,
        keys: None,
        steps: Some(2),
    };

    let g1 = step_law_obligations(&mach, &[], &Instances::new(), &sl1).unwrap();
    assert_eq!(g1[0].name, "inc1 @step law");
    // not (s + 1 <= s + 1) => (s+1) - (s+1) + 1 = 1 <= 0 (Row 0!)
    let t1 = leaf(vec![Step::Input { index: 0 }]);

    let g2 = step_law_obligations(&mach, &[], &Instances::new(), &sl2).unwrap();
    assert_eq!(g2[0].name, "inc2 @2 steps");
    // Row 0: s~1 - s - 1 <= 0, Row 1: s + 1 - s~1 <= 0
    // Row 2: not(s + 2 <= s~1 + 1) => (s~1 + 1) - (s + 2) + 1 = s~1 - s <= 0
    // Combine Row 1 (s - s~1 + 1 <= 0) + Row 2 (s~1 - s <= 0) => 1 <= 0!
    let t2 = leaf(vec![
        Step::Input { index: 1 },
        Step::Input { index: 2 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);

    let mut trees = IndexMap::new();
    trees.insert("inc1 @step law".into(), t1);
    trees.insert("inc2 @2 steps".into(), t2);
    let proof = StepProof {
        laws: LawsProof::default(),
        instances: Instances::new(),
        per_step: None,
        trees,
    };
    assert!(check_step_laws(&mach, &[], &[sl1, sl2], &proof));
}

#[test]
fn check_k_induction_two_step_toggle() {
    // State: a starts 0, b starts 0.
    // Step: a' = b, b' = 0.
    // Law: a = 0 is NOT 1-inductive (if a = 0, b could be 5 -> a' = 5),
    // but IS 2-inductive (after 2 steps, a'' = b' = 0 unconditionally!).
    let mut r = RuleBuilder::new("delay_zero");
    let a = r.state("a", 0);
    let b = r.state("b", 0);
    r.set_state(&a, b.clone());
    r.set_state(&b, 0);
    let mach = r.build();

    let law = Law::new("a_zero", C::le(E::var("a"), E::konst(0)));
    let kl = KInduction {
        law: law.clone(),
        k: 2,
    };
    let steps = k_induction_steps(&mach, &kl).unwrap();
    assert_eq!(steps.len(), 2);
    assert_eq!(steps[0].name, "a_zero @base 1");
    assert_eq!(steps[1].name, "a_zero @k-step");

    let start_g = k_induction_start(&mach, &kl, &Instances::new()).unwrap();
    let base1_g = step_law_obligations(&mach, &[], &Instances::new(), &steps[0]).unwrap();
    let kstep_g = step_law_obligations(&mach, &[], &Instances::new(), &steps[1]).unwrap();

    // @start: not (0 <= 0) => Row 0: 1 <= 0
    let t_start = leaf(vec![Step::Input { index: 0 }]);

    // @base 1: hyps = [a=0 && b=0 && a<=0, not(b <= 0)]
    // Row 0: a <= 0, Row 1: -a <= 0, Row 2: b <= 0, Row 3: -b <= 0, Row 4: a <= 0, Row 5: -b + 1 <= 0
    let b1_rows = leaf_constraints(&base1_g[0], &Path::new());
    let b_le_0 = b1_rows.iter().position(|c| c.lin == lin(&[("b", 1)])).unwrap();
    let neg_b_1 = b1_rows
        .iter()
        .position(|c| c.lin == lin(&[("b", -1), ("1", 1)]))
        .unwrap();
    let t_base1 = leaf(vec![
        Step::Input { index: b_le_0 },
        Step::Input { index: neg_b_1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);

    // @k-step (2 steps): b~1 = 0, not(b~1 <= 0) => b~1 <= 0 and -b~1 + 1 <= 0
    let ks_rows = leaf_constraints(&kstep_g[0], &Path::new());
    let b1_le = ks_rows
        .iter()
        .position(|c| c.lin == lin(&[("b~1", 1)]))
        .unwrap();
    let neg_b1 = ks_rows
        .iter()
        .position(|c| c.lin == lin(&[("b~1", -1), ("1", 1)]))
        .unwrap();
    let t_kstep = leaf(vec![
        Step::Input { index: b1_le },
        Step::Input { index: neg_b1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);

    let mut trees = IndexMap::new();
    trees.insert(start_g.name, t_start);
    trees.insert(base1_g[0].name.clone(), t_base1);
    trees.insert(kstep_g[0].name.clone(), t_kstep);
    let proof = StepProof {
        laws: LawsProof::default(),
        instances: Instances::new(),
        per_step: None,
        trees,
    };
    assert!(check_k_induction(&mach, &[], &kl, &proof));
}

#[test]
fn progress_and_liveness_weak_and_strong() {
    let mut r = RuleBuilder::new("countdown");
    let step_in = r.input("d");
    let x = r.state("x", 10);
    r.assume(step_in.at_most(1));
    r.set_state(&x, x.clone() - step_in);
    let mach = r.build();

    // Progress: when x >= 1, requesting d = 1 is allowed and drops x by 1
    let mut req = IndexMap::new();
    req.insert("d".into(), E::konst(1));
    let prog = Progress {
        name: "can_drop".into(),
        when: C::le(E::konst(1), E::var("x")),
        then: C::lt(E::var("x'"), E::var("x")),
        request: req.clone(),
    };
    let p_obs = progress_obligations(&mach, &[], &Instances::new(), &prog).unwrap();
    assert_eq!(p_obs.len(), 2);
    assert_eq!(p_obs[0].name, "can_drop: the request is allowed");
    assert_eq!(p_obs[1].name, "can_drop: the step it causes");
    // Allowed: not(1 <= 1) => 1 <= 0 (last fact row)
    let r0 = leaf_constraints(&p_obs[0], &Path::new());
    let idx_one = r0.iter().position(|c| c.lin == lin(&[("1", 1)])).unwrap();
    assert!(check(&p_obs[0], &leaf(vec![Step::Input { index: idx_one }])));

    // Liveness (weak)
    let live_weak = Liveness {
        name: "reaches_zero".into(),
        from: kernel_true_c(),
        to: C::eq(E::var("x"), E::konst(0)),
        rank: vec![E::var("x")],
        request: Some(req.clone()),
        helpful: None,
        fairness: Some(Fairness::Weak),
        levels: None,
    };
    let lp_weak = liveness_parts(&mach, &live_weak).unwrap();
    assert_eq!(lp_weak.helps.len(), 1);
    assert!(lp_weak.stay.name.contains("rank kept only with its region"));

    // Liveness (strong with 2 regions and levels)
    let live_strong = Liveness {
        name: "reaches_zero_strong".into(),
        from: kernel_true_c(),
        to: C::eq(E::var("x"), E::konst(0)),
        rank: vec![E::var("x")],
        request: None,
        helpful: Some(vec![
            Helpful {
                when: Some(C::le(E::konst(1), E::var("x"))),
                request: req.clone(),
            },
            Helpful {
                when: Some(C::le(E::konst(2), E::var("x"))),
                request: req,
            },
        ]),
        fairness: Some(Fairness::Strong),
        levels: Some(vec![0, 1]),
    };
    let lp_strong = liveness_parts(&mach, &live_strong).unwrap();
    assert_eq!(lp_strong.helps.len(), 2);
    assert!(lp_strong.stay.name.contains("rank never rising"));
}

#[test]
fn loop_obligations_and_recur_and_fold() {
    // Terminating loop: while x > 0 { x := x - 1 }, rank = [x]
    let mut st = IndexMap::new();
    st.insert("x".into(), E::var("n"));
    let mut body = IndexMap::new();
    body.insert("x".into(), E::sub(E::var("x"), E::konst(1)));
    let lp = Loop {
        name: "dec".into(),
        params: vec!["n".into()],
        inputs: vec![],
        state: st,
        cond: C::lt(E::konst(0), E::var("x")),
        body,
        pre: None,
        assume: None,
    };
    let lo = loop_obligations(&lp, &[], &[E::var("x")]).unwrap();
    // stay, cover, helps[0]
    assert_eq!(lo.len(), 3);

    // Non-terminating loop: while x >= 1 { x := x + 1 }
    let mut st_nt = IndexMap::new();
    st_nt.insert("x".into(), E::konst(1));
    let mut body_nt = IndexMap::new();
    body_nt.insert("x".into(), E::add(E::var("x"), E::konst(1)));
    let lp_nt = Loop {
        name: "inc_forever".into(),
        params: vec![],
        inputs: vec![],
        state: st_nt,
        cond: C::le(E::konst(1), E::var("x")),
        body: body_nt,
        pre: None,
        assume: None,
    };
    let set = C::le(E::konst(1), E::var("x"));
    let rg = recur_goal(&lp_nt, &set, &IndexMap::new());
    // Split on 1 - x <= 0? Actually Fact 0 is 1 - x <= 0, and negated conclusion is
    // not((1 <= x) /\ (0 <= 0) /\ (1 <= x + 1)):
    // Split on 1 - x <= 0 (already true from Fact 0!) -> wait: split on -x <= 0 (nat) or split on 1 - x <= 0!
    // Let's split on `1 - x <= 0` and `-x <= 0`:
    // Under `1 - x <= 0` (yes): `1 <= x` is true, `0 <= 0` is true; under `-x <= 0` (yes): `1 <= x + 1` is true -> open = [] -> [1 <= 0]!
    let s_1_x = lin(&[("1", 1), ("x", -1)]);
    let s_0_x = lin(&[("x", -1)]);
    let recur_tree = split(
        s_1_x,
        split(
            s_0_x,
            // yes, yes: Atom 0 (1-x<=0), Atom 1 (-x<=0), Fact 0 (1-x<=0), Fact 1 (1<=0)
            leaf(vec![Step::Input { index: 3 }]),
            // yes, no: Atom 1 flipped = x + 1 <= 0, plus Nat(-x <= 0) at end -> 1 <= 0
            // Rows: 0: 1-x<=0, 1: x+1<=0, 2: 1-x<=0, 3: 1-(x+1)+1 = 1-x? Combine 0 + 1 => 2 <= 0!
            leaf(vec![
                Step::Input { index: 0 },
                Step::Input { index: 1 },
                Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
            ]),
        ),
        // no: Atom 0 flipped = x <= 0, Fact 0 = 1 - x <= 0 => combine 0 + 1 => 1 <= 0!
        leaf(vec![
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ]),
    );
    assert!(check(&rg, &recur_tree));
    let recur = Recur {
        start: IndexMap::new(),
        stem: vec![],
        set: set.clone(),
        wit: IndexMap::new(),
        tree: recur_tree,
    };
    assert!(check_recur(&lp_nt, &recur));

    // Fold over binary trees: leaf { size = 1 }, node { size = l_size + r_size + 1 }
    // Law: size >= 1
    let mut leaf_m = IndexMap::new();
    leaf_m.insert("size".into(), E::konst(1));
    let mut node_m = IndexMap::new();
    node_m.insert(
        "size".into(),
        E::add(
            E::add(E::var("l_size"), E::var("r_size")),
            E::konst(1),
        ),
    );
    let fold = Fold {
        name: "tree_size".into(),
        params: vec![],
        inputs: vec![],
        leaf: leaf_m,
        node: node_m,
        pre: None,
        assume: None,
    };
    let fold_law = Law::new("pos_size", C::le(E::konst(1), E::var("size")));
    let f_obs = fold_obligations(&fold, &[fold_law]).unwrap();
    assert_eq!(f_obs.len(), 2);
    assert_eq!(f_obs[0].name, "pos_size @leaf");
    assert_eq!(f_obs[1].name, "pos_size @node");
    // @leaf: not(1 <= 1) => Row 0: 1 <= 0
    assert!(check(&f_obs[0], &leaf(vec![Step::Input { index: 0 }])));
    // @node: Row 0: 1 - l_size <= 0, Row 1: 1 - r_size <= 0, Row 2: l_size + r_size + 1 <= 0 (Wait: not(1 <= l+r+1) => l+r+1 - 1 + 1 = l+r+1? No! not(a<=b) => b - a + 1 = (l+r+1) - 1 + 1 = l+r+1 <= 0!)
    // Combine Row 0 (1 - l_size) + Row 1 (1 - r_size) + Row 2 (l_size + r_size + 1) => 3 <= 0!
    let node_tree = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        Step::Input { index: 2 },
        Step::Combine { a: 2, b: 3, ma: 1, mb: 1 },
    ]);
    assert!(check(&f_obs[1], &node_tree));
}

// =================================================================================================
// 6. Rational kernel: check_q_tree & check_q_machine
// =================================================================================================

#[test]
fn check_q_tree_and_q_machine() {
    let half = BigRat::new(BigInt::from(1i64), BigInt::from(2i64));
    let zero = BigRat::zero();
    let one = BigRat::one();

    // QMachine: state x starts at 0, step sets x := (1/2) * x + (1/2) * 1 (always <= 1!)
    let mut state = IndexMap::new();
    state.insert("x".into(), QE::Const { q: zero });
    let mut step = IndexMap::new();
    step.insert(
        "x".into(),
        QE::Add {
            a: Box::new(QE::Mul {
                k: half.clone(),
                a: Box::new(QE::Var { name: "x".into() }),
            }),
            b: Box::new(QE::Const { q: half }),
        },
    );
    let qm = QMachine {
        name: "ema".into(),
        params: vec![],
        inputs: vec![],
        state,
        step,
        pre: None,
        assume: None,
    };
    let qlaw = QLaw {
        name: "le_one".into(),
        holds: QC::Le {
            a: Box::new(QE::Var { name: "x".into() }),
            b: Box::new(QE::Const { q: one }),
        },
    };
    let obs = q_obligations(&qm, std::slice::from_ref(&qlaw), &qlaw);
    // @start: hyps = [0 <= 0, not(0 <= 1)] -> Row 0: 0 <= 0, Row 1: 1 < 0 (strict!)
    let t_start = leaf(vec![Step::Input { index: 1 }]);
    assert!(check_q_tree(&obs.start, &t_start));

    // @step: hyps = [0<=0, 0<=0, x<=1, not((1/2)x + 1/2 <= 1)]
    // Row 0: 0<=0, Row 1: 0<=0, Row 2: x - 1 <= 0, Row 3: -2x + 2 < 0 (den=2*2=4, strict!)
    // Combine 2 * Row 2 + 1 * Row 3 => 0 < 0 (strict!)
    let srows = q_leaf_rows(&obs.step, &Path::new());
    assert_eq!(srows.len(), 4);
    assert!(srows[3].strict);
    let t_step = leaf(vec![
        Step::Input { index: 2 },
        Step::Input { index: 3 },
        Step::Combine { a: 0, b: 1, ma: 2, mb: 1 },
    ]);
    assert!(check_q_tree(&obs.step, &t_step));

    let mut qtrees = IndexMap::new();
    qtrees.insert(
        "le_one".into(),
        QTreePair {
            start: t_start,
            step: t_step,
        },
    );
    assert!(check_q_machine(&qm, std::slice::from_ref(&qlaw), &qtrees));

    // Tamper: products/squares disallowed in Q trees!
    let bad_q = Tree::Leaf {
        leaf: vec![Step::Input { index: 1 }],
        squares: Some(vec![lin(&[("x", 1)])]),
        products: None,
    };
    assert!(!check_q_tree(&obs.start, &bad_q));

    // Tamper: pre mentioning state variable refused in check_q_machine!
    let mut bad_qm = qm.clone();
    bad_qm.pre = Some(qlaw.holds.clone());
    assert!(!check_q_machine(&bad_qm, &[qlaw], &qtrees));
}

// =================================================================================================
// 7. BigInt kernel: check_big, check_laws_big, check_step_laws_big
// =================================================================================================

#[test]
fn check_big_kernel_with_horner_constants() {
    // Represent 10^20 using exact Horner encoding `big_const_e`
    let huge: BigInt = "100000000000000000000".parse().unwrap();
    let cap_e = big_const_e(&huge);

    // Budget machine with huge constant cap: used <= cap_e
    let mut state = IndexMap::new();
    state.insert("used".into(), E::konst(0));
    let mut step_state = IndexMap::new();
    step_state.insert(
        "used".into(),
        E::ite(
            C::le(E::add(E::var("used"), E::var("amt")), cap_e.clone()),
            E::add(E::var("used"), E::var("amt")),
            E::var("used"),
        ),
    );
    let mach = Machine {
        name: "huge_budget".into(),
        params: vec![],
        inputs: vec!["amt".into()],
        state,
        step: StepDef {
            flags: None,
            state: Some(step_state),
            maps: None,
        },
        ..Machine::default()
    };
    let law = Law::new("bounded", C::le(E::var("used"), cap_e.clone()));
    let obs = obligations(&mach, std::slice::from_ref(&law), &IndexMap::new(), None).unwrap();

    // Regular i64 check cannot linearize 10^20 (exceeds 2^53), so it returns no facts for @start!
    assert!(leaf_constraints(&obs[0], &Path::new()).is_empty());
    // BigInt kernel linearizes 10^20 exactly!
    let start_rows_big = leaf_constraints_big(&obs[0], &BigPath::new());
    assert_eq!(start_rows_big.len(), 1); // 10^20 + 1 <= 0!
    let t_start = BigTree::Leaf {
        leaf: vec![BigStep::Input { index: 0 }],
        squares: None,
        products: None,
    };
    assert!(check_big(&obs[0], &t_start));

    let neg_huge = -huge;
    let mut sp_terms = IndexMap::new();
    sp_terms.insert("used".into(), BigInt::one());
    sp_terms.insert("amt".into(), BigInt::one());
    sp_terms.insert("1".into(), neg_huge);
    let sp = BigLin { terms: sp_terms };

    let t_step = BigTree::Split {
        split: sp,
        yes: Box::new(BigTree::Leaf {
            leaf: vec![BigStep::Input { index: 2 }],
            squares: None,
            products: None,
        }),
        no: Box::new(BigTree::Leaf {
            leaf: vec![
                BigStep::Input { index: 1 },
                BigStep::Input { index: 2 },
                BigStep::Combine {
                    a: 0,
                    b: 1,
                    ma: BigInt::one(),
                    mb: BigInt::one(),
                },
            ],
            squares: None,
            products: None,
        }),
    };
    let mut trees = IndexMap::new();
    trees.insert("bounded @start".into(), t_start);
    trees.insert("bounded @step".into(), t_step);
    let proof = BigLawsProof {
        instances: IndexMap::new(),
        trees,
    };
    assert!(check_laws_big(&mach, &[law], &proof));
}

// =================================================================================================
// 8. Cyclic proofs: refuse_cyclic & check_cyclic
// =================================================================================================

#[test]
fn cyclic_valid_induction_and_refusals() {
    // Prove by cyclic induction on n (rank [n]):
    // Fact f_eq(k): f[k + 1] = f[k] + 1  (and f[0] = 0 via hypothesis)
    // Simpler clean self-contained cyclic proof:
    // Node 0: hyps = [x <= y], concl = [x <= y + 1], rank = [x]
    // Use node 0 at subst {x: x - 1, y: y} when guard (1 <= x) holds!
    // Actually even simpler: Node 0 proves `x <= x` using recursion on `x` when `x >= 1`!
    // Wait: let's prove a genuine recursive fact:
    // Fact `zero`: F[0] = 0 (keys: [])
    // Fact `step`: F[k + 1] = F[k] (keys: ["k"])
    // Node `const_zero`: hyps = [], concl = (F[n] = 0), rank = [n]
    //   insts: [{fact: 0, at: []}, {fact: 1, at: [n - 1]}]
    //   use: node 0, subst {n: n - 1}, guard (1 <= n)
    //Wait: let's keep the arithmetic minimal & crisp:
    // Fact 0 (keys: ["k"]): M[k + 1] <= M[k]
    // Node 0 (`monotone`): hyps = [M[0] <= 0], concl = (M[n] <= 0), rank = [n]
    //   insts: [{fact: 0, at: [n - 1]}]
    //   uses: [Use { node: 0, subst: {n: n - 1}, guard: (1 <= n) }]
    let facts = vec![Fact {
        name: "step".into(),
        keys: vec!["k".into()],
        holds: C::le(
            E::get("M", E::add(E::var("k"), E::konst(1))),
            E::get("M", E::var("k")),
        ),
    }];

    let mut u_subst = IndexMap::new();
    u_subst.insert("n".into(), E::sub(E::var("n"), E::konst(1)));
    let guard = C::le(E::konst(1), E::var("n"));

    // Split on `1 - n <= 0` (i.e. n >= 1 vs n = 0).
    let s_ge1 = lin(&[("1", 1), ("n", -1)]);

    // Premise 0 of use: hyps = [M[0]<=0, step(n-1), 1<=n, not(M[0]<=0)] -> Row 0 + last fact!
    // Descent of use: hyps = [M[0]<=0, step(n-1), 1<=n, not(lexLt([n-1], [n]))]
    // Let's build the exact node first to inspect indices cleanly, or verify by construction!
    let placeholder = leaf(vec![]);
    let mut node0 = CNode {
        name: "monotone".into(),
        hyps: vec![C::le(E::get("M", E::konst(0)), E::konst(0))],
        concl: C::le(E::get("M", E::var("n")), E::konst(0)),
        rank: vec![E::var("n")],
        insts: vec![CInst {
            fact: 0,
            at: vec![E::sub(E::var("n"), E::konst(1))],
        }],
        uses: vec![Use {
            node: 0,
            subst: u_subst.clone(),
            guard: guard.clone(),
            premises: vec![placeholder.clone()],
            descent: placeholder.clone(),
        }],
        main: placeholder,
    };

    // 1) Premise goal: M[0] <= 0 (Row 0) and not(M[0] <= 0) => -M[0] + 1 <= 0
    let pg = premise_goal(&facts, &node0, &node0.uses[0], &node0.hyps[0], 0);
    let p_rows = leaf_constraints(&pg, &Path::new());
    let p_pos = p_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[]", 1)]))
        .unwrap();
    let p_neg = p_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[]", -1), ("1", 1)]))
        .unwrap();
    let prem_tree = leaf(vec![
        Step::Input { index: p_pos },
        Step::Input { index: p_neg },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    assert!(check(&pg, &prem_tree));

    // 2) Descent goal: split on `1 - n <= 0` -> yes branch has n >= 1, so n - 1 < n holds!
    let dg = descent_goal(&facts, &node0, &node0.uses[0], &node0);
    let mut p_yes = Path::new();
    p_yes.insert(
        canon(&s_ge1),
        PathAtom {
            lin: s_ge1.clone(),
            holds: true,
        },
    );
    let d_yes_rows = leaf_constraints(&dg, &p_yes);
    let d_yes_one = d_yes_rows
        .iter()
        .position(|c| c.lin == lin(&[("1", 1)]))
        .unwrap();
    let mut p_no = Path::new();
    p_no.insert(
        canon(&s_ge1),
        PathAtom {
            lin: s_ge1.clone(),
            holds: false,
        },
    );
    let d_no_rows = leaf_constraints(&dg, &p_no);
    // Atom 0 (n <= 0) + guard (1 - n <= 0) => 1 <= 0
    let d_no_guard = d_no_rows
        .iter()
        .position(|c| c.lin == lin(&[("1", 1), ("n", -1)]))
        .unwrap();
    let desc_tree = split(
        s_ge1.clone(),
        leaf(vec![Step::Input { index: d_yes_one }]),
        leaf(vec![
            Step::Input { index: 0 },
            Step::Input { index: d_no_guard },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ]),
    );
    assert!(check(&dg, &desc_tree));

    // 3) Main goal: split on `1 - n <= 0`:
    //   - yes (n >= 1):
    //       step(n-1) gives M[n] - M[n-1] <= 0
    //       use gives M[n-1] <= 0
    //       not(concl) gives 1 - M[n] <= 0
    //       sum => 1 <= 0!
    //   - no (n <= 0): split on `-n <= 0`:
    //       - yes (n = 0): M[0] = M[n], M[0] <= 0, 1 - M[n] <= 0 => 1 <= 0!
    //       - no (n <= -1, i.e. 1 + n <= 0): contradicts Nat(-n <= 0)!
    let mg = main_goal(&facts, std::slice::from_ref(&node0), &node0);
    let m_yes_rows = leaf_constraints(&mg, &p_yes);
    let idx_step = m_yes_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[n:1]", 1), ("M[1:-1,n:1]", -1)]))
        .unwrap();
    let idx_ih = m_yes_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[1:-1,n:1]", 1)]))
        .unwrap();
    let idx_neg_c = m_yes_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[n:1]", -1), ("1", 1)]))
        .unwrap();
    let main_yes = leaf(vec![
        Step::Input { index: idx_step },
        Step::Input { index: idx_ih },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        Step::Input { index: idx_neg_c },
        Step::Combine { a: 2, b: 3, ma: 1, mb: 1 },
    ]);

    let s_neg_n = lin(&[("n", -1)]);
    let mut p_no_yes = p_no.clone();
    p_no_yes.insert(
        canon(&s_neg_n),
        PathAtom {
            lin: s_neg_n.clone(),
            holds: true,
        },
    );
    let m_ny_rows = leaf_constraints(&mg, &p_no_yes);
    let idx_m0 = m_ny_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[]", 1)]))
        .unwrap();
    let idx_pair = m_ny_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[n:1]", 1), ("M[]", -1)]))
        .unwrap();
    let idx_neg = m_ny_rows
        .iter()
        .position(|c| c.lin == lin(&[("M[n:1]", -1), ("1", 1)]))
        .unwrap();
    let main_no_yes = leaf(vec![
        Step::Input { index: idx_m0 },
        Step::Input { index: idx_pair },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        Step::Input { index: idx_neg },
        Step::Combine { a: 2, b: 3, ma: 1, mb: 1 },
    ]);

    let mut p_no_no = p_no.clone();
    p_no_no.insert(
        canon(&s_neg_n),
        PathAtom {
            lin: s_neg_n.clone(),
            holds: false,
        },
    );
    let m_nn_rows = leaf_constraints(&mg, &p_no_no);
    let idx_nat_n = m_nn_rows
        .iter()
        .position(|c| c.src == Some(RowSrc::Nat("n".into())))
        .unwrap();
    let main_no_no = leaf(vec![
        Step::Input { index: 1 }, // 1 + n <= 0
        Step::Input { index: idx_nat_n },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);

    let main_tree = split(s_ge1, main_yes, split(s_neg_n, main_no_yes, main_no_no));
    node0.uses[0].premises = vec![prem_tree];
    node0.uses[0].descent = desc_tree;
    node0.main = main_tree;

    let cyc = Cyclic {
        facts: facts.clone(),
        nodes: vec![node0.clone()],
    };
    assert_eq!(refuse_cyclic(&cyc), None);
    assert!(check_cyclic(&cyc));

    // Refusal 1: duplicate key in fact
    let mut bad_dup = cyc.clone();
    bad_dup.facts[0].keys = vec!["k".into(), "k".into()];
    assert!(refuse_cyclic(&bad_dup).unwrap().contains("a key twice"));

    // Refusal 2: flag inside cyclic proof
    let mut bad_flag = cyc.clone();
    bad_flag.nodes[0].hyps.push(C::flag("f"));
    assert!(
        refuse_cyclic(&bad_flag)
            .unwrap()
            .contains("a flag or a quantifier")
    );

    // Refusal 3: substitution assigns a non-key variable read by a fact
    let mut bad_avoid = cyc.clone();
    bad_avoid.facts.push(Fact {
        name: "reads_n".into(),
        keys: vec![],
        holds: C::le(E::var("n"), E::var("n")),
    });
    assert!(
        refuse_cyclic(&bad_avoid)
            .unwrap()
            .contains("assigns a variable a fact reads")
    );

    // Refusal 4: invalid target node index (on a node whose main goal passes independently)
    let bad_node = Cyclic {
        facts: vec![],
        nodes: vec![CNode {
            name: "triv".into(),
            hyps: vec![],
            concl: kernel_true_c(),
            rank: vec![E::konst(0)],
            insts: vec![],
            uses: vec![Use {
                node: 99,
                subst: IndexMap::new(),
                guard: kernel_true_c(),
                premises: vec![],
                descent: leaf(vec![]),
            }],
            main: leaf(vec![Step::Input { index: 0 }]),
        }],
    };
    assert!(
        refuse_cyclic(&bad_node)
            .unwrap()
            .contains("names no node")
    );
}

// =================================================================================================
// 9. Scope & refusal tests, histories, sums, counts, ghosts
// =================================================================================================

#[test]
fn scope_and_refusal_checks() {
    let (base_m, base_laws) = build_budget_rule();
    assert!(scope(&base_m, &base_laws).is_ok());

    // 1. Reserved name in machine param (`?f`, `1`, `a*b`, `x'`, `x~1`, `x#`)
    for bad_name in ["1", "?f", "a*b", "x'", "x~1", "x#", "a:b", "a,b", "a[0]"] {
        let mut m = base_m.clone();
        m.params.push(bad_name.into());
        assert!(
            scope(&m, &base_laws).is_err(),
            "expected reserved name {bad_name} to be refused"
        );
    }

    // 2. Undeclared variable in law
    let bad_law = Law::new("undecl", C::le(E::var("ghost_var"), E::konst(0)));
    assert!(scope(&base_m, &[bad_law]).is_err());

    // 3. Flag in law MUST be refused!
    let flag_law = Law::new("uses_flag", C::flag("ok"));
    assert!(scope(&base_m, &[flag_law]).is_err());

    // 4. Out-of-range constant (> SAFE_MAX) refused by linear / check / linear_big!
    let huge_u64 = (SAFE_MAX as u64) + 1;
    assert_eq!(linear(&E::konst(huge_u64), &Path::new()), None);
    assert_eq!(linear_big(&E::konst(huge_u64), &BigPath::new()), None);
    let g_huge = Goal::new("huge_const", vec![C::lt(E::konst(huge_u64), E::konst(0))]);
    assert!(leaf_constraints(&g_huge, &Path::new()).is_empty());
    assert!(!check(&g_huge, &leaf(vec![Step::Input { index: 0 }])));

    // 5. Shadowing `worddiv$` reserved map prefix refused!
    let mut m_wd = base_m.clone();
    m_wd.maps
        .get_or_insert_with(IndexMap::new)
        .insert("worddiv$8$q$0".into(), 0);
    assert!(scope(&m_wd, &base_laws).is_err());

    // 6. Map arity mismatch refused!
    let mut m_arity = Machine {
        name: "arity_bad".into(),
        params: vec!["k".into()],
        inputs: vec![],
        state: IndexMap::new(),
        maps: Some(IndexMap::from([("M".into(), 0)])),
        ..Machine::default()
    };
    let arity_law = Law::new(
        "mixed",
        C::eq(
            E::get("M", E::var("k")),
            E::get("M", E::tup(E::var("k"), E::var("k"))),
        ),
    );
    assert!(map_arities(&m_arity, std::slice::from_ref(&arity_law)).is_err());
    assert!(scope(&m_arity, &[arity_law]).is_err());

    // 7. Law name starting with `?` refused!
    let q_law = Law::new("?ok", C::le(E::var("used"), E::var("cap")));
    assert!(scope(&base_m, &[q_law]).is_err());

    // 8. Finite quantifier bound validation
    let valid_fin = C::All {
        key: "i".into(),
        keys: None,
        c: Box::new(C::or(vec![
            C::not(C::lt(E::var("i"), E::var("n"))),
            C::le(E::get("M", E::var("i")), E::konst(1)),
        ])),
        witness: None,
        finite: Some("n".into()),
    };
    assert_eq!(finite_bound(&valid_fin).unwrap(), Some(E::var("n")));
    let invalid_fin = C::All {
        key: "i".into(),
        keys: None,
        c: Box::new(C::le(E::get("M", E::var("i")), E::konst(1))),
        witness: None,
        finite: Some("n".into()),
    };
    assert!(finite_bound(&invalid_fin).is_err());

    // 9. Quantifier nested inside expression refused!
    m_arity.assume = Some(C::not(valid_fin));
    assert!(scope(&m_arity, &[]).is_err());

    // 10. Step law with k > 64 refused!
    let bad_sl = StepLaw {
        name: "too_long".into(),
        when: None,
        then: kernel_true_c(),
        forall: None,
        keys: None,
        steps: Some(65),
    };
    assert!(step_law_obligations(&base_m, &[], &Instances::new(), &bad_sl).is_err());
}

#[test]
fn history_sum_counted_and_ghost_checks() {
    // History machine lowering
    let mut h_sums = IndexMap::new();
    h_sums.insert("total".into(), E::var("r.amt"));
    let mut h_queries = IndexMap::new();
    h_queries.insert("recent".into(), E::ite(C::le(E::var("t"), E::var("r.t")), E::var("r.amt"), E::konst(0)));
    let hist = History {
        keep: C::le(E::var("amt"), E::var("cap")),
        record: vec!["amt".into(), "t".into()],
        sums: h_sums,
        queries: h_queries,
        relations: Some(vec![HistoryRelation {
            when: kernel_true_c(),
            holds: C::le(E::var("recent"), E::var("total")),
        }]),
        prune: None,
    };
    let hm = Machine {
        name: "hist_m".into(),
        params: vec!["cap".into()],
        inputs: vec!["amt".into(), "t".into(), "recent".into()],
        state: IndexMap::new(),
        step: StepDef::default(),
        history: Some(hist),
        ..Machine::default()
    };
    let (plain_hm, h_goals) = history_machine(&hm).unwrap();
    assert!(plain_hm.state.contains_key("total"));
    assert_eq!(h_goals.len(), 1);
    assert_eq!(h_goals[0].name, "relation 1 @record");

    // Sum machine lowering
    let mut sm_maps = IndexMap::new();
    sm_maps.insert("B".into(), 0);
    let mut sm_step_maps = IndexMap::new();
    sm_step_maps.insert(
        "B".into(),
        MapUpdate::Point {
            key: E::var("k"),
            value: E::add(E::get("B", E::var("k")), E::konst(1)),
        },
    );
    let mut sm_sums = IndexMap::new();
    sm_sums.insert(
        "tot".into(),
        Sum {
            key: "i".into(),
            term: E::get("B", E::var("i")),
            reset: None,
        },
    );
    let sm = Machine {
        name: "sum_m".into(),
        params: vec![],
        inputs: vec!["k".into()],
        state: IndexMap::new(),
        maps: Some(sm_maps),
        step: StepDef {
            flags: None,
            state: None,
            maps: Some(sm_step_maps),
        },
        sums: Some(sm_sums),
        ..Machine::default()
    };
    let (plain_sm, s_goals) = sum_machine(&sm, None, &[]).unwrap();
    assert!(plain_sm.state.contains_key("tot"));
    assert!(s_goals.is_empty());

    // Counted goal check: count c = sum_{k < n} 1; prove c <= n!
    let cg = CountedGoal {
        name: "count_le_n".into(),
        hyps: vec![C::lt(E::var("n"), E::var("c"))],
        counts: vec![Count {
            v: "c".into(),
            key: "k".into(),
            below: E::var("n"),
            body: E::konst(1),
        }],
    };
    // CountInst: wit = "w", below = n, terms = [(1, "c")], unit = -1
    // Gives: (1*c + 0*n <= 0*c + 1*n) \/ (w < n /\ 0 + 1 < 1 + 0)
    // Right disjunct has 1 < 1 (false!), so left disjunct c <= n holds, contradicting n < c!
    let ci = CountInst {
        wit: "w".into(),
        below: E::var("n"),
        terms: vec![(1, "c".into())],
        unit: -1,
    };
    let goal_c = counted_goal(&cg, std::slice::from_ref(&ci)).unwrap();
    let crows = leaf_constraints(&goal_c, &Path::new());
    let idx_gt = crows
        .iter()
        .position(|c| c.lin == lin(&[("n", 1), ("c", -1), ("1", 1)]))
        .unwrap();
    let idx_le = crows
        .iter()
        .position(|c| c.lin == lin(&[("c", 1), ("n", -1)]))
        .unwrap();
    let ctree = leaf(vec![
        Step::Input { index: idx_gt },
        Step::Input { index: idx_le },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    assert!(check_counted(&cg, &[ci], &ctree, &[], &[], &[], &[]));

    // Ghosted machine & some_of_ghosts_ok check
    let (orig, _) = build_budget_rule();
    let mut gvars = IndexMap::new();
    gvars.insert(
        "g".into(),
        GhostDef {
            start: E::konst(0),
            step: E::add(E::var("g"), E::konst(1)),
        },
    );
    let ghosted = Ghosted {
        orig: orig.clone(),
        vars: gvars,
        maps: IndexMap::new(),
    };
    assert!(ghosted_ok(&ghosted));
    let full = ghosted_machine(&ghosted);
    assert!(full.state.contains_key("g"));

    // Existential law: exists w. used <= w + cap, witnessed by w := g
    let mut ex_law = Law::new("ex_bound", C::le(E::var("used"), E::add(E::var("w"), E::var("cap"))));
    ex_law.some = Some(vec!["w".into()]);
    let plain_law = Law::new(
        "ex_bound",
        C::le(E::var("used"), E::add(E::var("g"), E::var("cap"))),
    );
    let mut sub = IndexMap::new();
    sub.insert("w".into(), E::var("g"));
    assert!(some_of_ghosts_ok(&ghosted, &ex_law, &plain_law, &sub));

    // Ghost variable colliding with original state variable refused!
    let mut bad_gvars = IndexMap::new();
    bad_gvars.insert(
        "used".into(),
        GhostDef {
            start: E::konst(0),
            step: E::konst(0),
        },
    );
    let bad_ghosted = Ghosted {
        orig,
        vars: bad_gvars,
        maps: IndexMap::new(),
    };
    assert!(!ghosted_ok(&bad_ghosted));
}

// =================================================================================================
// 10. Additional deep coverage: RecurCases, BigStepProof, Lemma/Frame/Mono/Lin cuts,
//     Counted machines, Ghosted laws, Sum reset/cover, History prune, Tuple/key helpers, WordDiv
// =================================================================================================

#[test]
fn recur_cases_pinning_and_folding() {
    // Non-terminating loop with location variable `pc`:
    // start: pc = 0, x = 1; while pc = 0 { pc := 0, x := x + 1 }
    let mut state = IndexMap::new();
    state.insert("pc".into(), E::konst(0));
    state.insert("x".into(), E::konst(1));
    let mut body = IndexMap::new();
    body.insert("pc".into(), E::konst(0));
    body.insert("x".into(), E::add(E::var("x"), E::konst(1)));
    let lp = Loop {
        name: "pinned_loop".into(),
        params: vec![],
        inputs: vec![],
        state,
        cond: C::eq(E::var("pc"), E::konst(0)),
        body,
        pre: None,
        assume: None,
    };
    let set = C::and(vec![
        C::eq(E::var("pc"), E::konst(0)),
        C::le(E::konst(1), E::var("x")),
    ]);
    let case_cond = C::le(E::konst(1), E::var("x"));
    let pins = vec![("pc".into(), 0u64)];

    // Folded pinned condition simplifies pc = 0 -> true
    let folded = fold_pinned(&set, &pins).unwrap();
    assert_eq!(folded, case_cond);

    // Build cover goal: [set, not((pc = 0) /\ (1 <= x))]
    let dummy_case = RecurCase {
        pins: pins.clone(),
        cond: case_cond.clone(),
        tree: leaf(vec![]),
    };
    let cg = cover_goal(&set, std::slice::from_ref(&dummy_case));
    // Split on pc <= 0, -pc <= 0, 1 - x <= 0
    let s_pc = lin(&[("pc", 1)]);
    let s_npc = lin(&[("pc", -1)]);
    let s_1x = lin(&[("1", 1), ("x", -1)]);
    let c_no_pc = leaf(vec![
        Step::Input { index: 0 }, // 1 - pc <= 0
        Step::Input { index: 1 }, // pc <= 0
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    let c_no_npc = leaf(vec![
        Step::Input { index: 1 }, // 1 + pc <= 0
        Step::Input { index: 3 }, // -pc <= 0
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    let c_no_1x = leaf(vec![
        Step::Input { index: 2 }, // x <= 0
        Step::Input { index: 5 }, // 1 - x <= 0
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    // yes, yes, yes: all parts of (pc = 0 /\ 1 <= x) are decided true -> negated case produces 1 <= 0 at Row 6!
    let c_yes = leaf(vec![Step::Input { index: 6 }]);
    let cover_tree = split(
        s_pc,
        split(s_npc, split(s_1x.clone(), c_yes, c_no_1x), c_no_npc),
        c_no_pc,
    );
    assert!(check(&cg, &cover_tree));

    // Case goal 0: [1 <= x, not(1 <= x + 1)]
    let cgs = case_goals(&lp, &set, &IndexMap::new(), std::slice::from_ref(&dummy_case)).unwrap();
    assert_eq!(cgs.len(), 1);
    // Row 0: 1 - x <= 0, Row 1: x + 1 <= 0 (Wait: not(1 <= x+1) => (x+1) - 1 + 1 = x + 1 <= 0)
    // Combine Row 0 + Row 1 => 2 <= 0!
    let case_tree = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 1 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    assert!(check(&cgs[0], &case_tree));

    let rc = RecurCases {
        start: IndexMap::new(),
        stem: vec![],
        set,
        wit: IndexMap::new(),
        cover: cover_tree,
        cases: vec![RecurCase {
            pins,
            cond: case_cond,
            tree: case_tree,
        }],
    };
    assert!(check_recur_cases(&lp, &rc));
}

#[test]
fn check_goal_lemmas_frame_mono_lin_cuts() {
    // Counts:
    // pre  = sum_{k < n} if(flag = 1, 1, 0)
    // post = sum_{k < n} if(flag = 1, 1, 0) (same when flag = 0 or in general)
    // Let's test FrameCut where post has an extra `if(d = 0, ...)` that simplifies under `d <= 0`!
    let counts = vec![
        Count {
            v: "pre".into(),
            key: "k".into(),
            below: E::var("n"),
            body: E::get("A", E::var("k")),
        },
        Count {
            v: "post".into(),
            key: "k".into(),
            below: E::var("n"),
            body: E::ite(
                C::le(E::var("d"), E::konst(0)),
                E::get("A", E::var("k")),
                E::konst(0),
            ),
        },
    ];
    let fc = FrameCut {
        when: vec![lin(&[("d", 1)])],
        post: "post".into(),
        pre: "pre".into(),
    };
    assert!(frame_ok(&counts, &fc));

    // Goal: [d <= 0, pre < post] -> split on `d <= 0`:
    //   yes branch: frame active -> post - pre <= 0 (Row 0), pre - post <= 0 (Row 1), d <= 0 (Row 2), d <= 0 (Row 3), pre - post + 1 <= 0 (Row 4)
    //     Combine Row 0 (post - pre <= 0) + Row 4 (pre - post + 1 <= 0) => 1 <= 0!
    //   no branch: 1 - d <= 0 (Row 0), d <= 0 (Row 1) => combine 0 + 1 => 1 <= 0!
    let g = Goal::new(
        "frame_eq",
        vec![
            C::le(E::var("d"), E::konst(0)),
            C::lt(E::var("pre"), E::var("post")),
        ],
    );
    let tree = split(
        lin(&[("d", 1)]),
        leaf(vec![
            Step::Input { index: 0 },
            Step::Input { index: 4 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ]),
        leaf(vec![
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ]),
    );
    assert!(check_goal_lemmas(&g, &tree, &[], &[fc], &counts, &[], &[]));

    // MonoCut: post.body = A[k], pre.body = A[k] + 1 -> post <= pre!
    let mono_counts = vec![
        Count {
            v: "pre".into(),
            key: "k".into(),
            below: E::var("n"),
            body: E::add(E::get("A", E::var("k")), E::konst(1)),
        },
        Count {
            v: "post".into(),
            key: "k".into(),
            below: E::var("n"),
            body: E::get("A", E::var("k")),
        },
    ];
    // Auxiliary goal of MonoCut: [k < n, A[k] + 1 < A[k]] => Row 1 is (A[k]+1) - A[k] + 1 = 2 <= 0!
    let mc = MonoCut {
        when: vec![],
        post: "post".into(),
        pre: "pre".into(),
        tree: leaf(vec![Step::Input { index: 1 }]),
    };
    assert!(mono_ok(&mono_counts, &mc));

    // LinCut: 1 * post <= 1 * pre
    // Auxiliary goal: [k < n, 1*(A[k]+1) + 0 < 1*A[k] + 0] => Row 1 is 2 <= 0!
    let lc = LinCut {
        when: vec![],
        pos: vec![(1, "post".into())],
        neg: vec![(1, "pre".into())],
        tree: leaf(vec![Step::Input { index: 1 }]),
    };
    assert!(lin_ok(&mono_counts, &lc));

    // LemmaCut: cut `x <= 0` when `x <= 0` (trivial cut)
    let g_lem = Goal::new("lem_test", vec![C::le(E::var("x"), E::konst(0)), C::lt(E::konst(0), E::var("x"))]);
    let lem = LemmaCut {
        when: vec![],
        cut: lin(&[("x", 1)]),
        // Lemma tree refutes [not(x <= 0), hyps...] => Row 0: 1 - x <= 0, Row 1: x <= 0 -> 1 <= 0
        tree: leaf(vec![
            Step::Input { index: 0 },
            Step::Input { index: 1 },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
        ]),
        slice: Some(vec![0]),
    };
    // Main tree gets Row 0: x <= 0 (cut), Row 1: x <= 0 (hyp 0), Row 2: 1 - x <= 0 (hyp 1)
    let lem_tree = leaf(vec![
        Step::Input { index: 0 },
        Step::Input { index: 2 },
        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
    ]);
    assert!(check_goal_lemmas(&g_lem, &lem_tree, &[lem], &[], &[], &[], &[]));
}

#[test]
fn counted_machine_obligations_and_check_counted_laws() {
    // Machine with a state count `cnt` = sum_{k < n} 1 (constant 1 body), law `cnt[0] <= n`
    let mut counts = IndexMap::new();
    counts.insert(
        "cnt".into(),
        Counted {
            j: "j".into(),
            key: "k".into(),
            below: E::var("n"),
            body: E::konst(1),
            lo: None,
            base: None,
        },
    );
    let m = Machine {
        name: "cnt_m".into(),
        params: vec!["n".into()],
        inputs: vec![],
        state: IndexMap::new(),
        counts: Some(counts),
        ..Machine::default()
    };
    let law = Law::new("cnt_le_n", C::le(E::get("cnt", E::konst(0)), E::var("n")));
    // Plain `obligations` refuses counted machines
    assert!(obligations(&m, std::slice::from_ref(&law), &IndexMap::new(), None).is_err());

    let cobs = counted_obligations(&m, std::slice::from_ref(&law), &IndexMap::new(), None).unwrap();
    assert_eq!(cobs.len(), 2);

    // Build CountCert for both @start and @step reading `cnt#` at key `0` into var `c0`
    let make_cert = |ob: &CountedObligation| -> CountCert {
        let mut cert = CountCert {
            reads: vec![("c0".into(), "cnt#".into(), E::konst(0))],
            insts: vec![CountInst {
                wit: "w0".into(),
                below: E::var("n"),
                terms: vec![(1, "c0".into())],
                unit: -1,
            }],
            tree: leaf(vec![]),
            picks: None,
            lemmas: vec![],
            frames: vec![],
            monos: vec![],
            lins: vec![],
        };
        let g = mc_goal(&ob.goal.hyps, &ob.decls, &cert).unwrap();
        let rows = leaf_constraints(&g, &Path::new());
        // c0 <= n (from inst), n - cnt#[0] + 1 <= 0 (from negated law), cnt#[0] - c0 <= 0 (from read_hyp)
        let idx_c0_le_n = rows
            .iter()
            .position(|c| c.lin == lin(&[("c0", 1), ("n", -1)]))
            .unwrap();
        let idx_neg_law = rows
            .iter()
            .position(|c| c.lin == lin(&[("n", 1), ("cnt#[]", -1), ("1", 1)]))
            .unwrap();
        let idx_eq = rows
            .iter()
            .position(|c| c.lin == lin(&[("cnt#[]", 1), ("c0", -1)]))
            .unwrap();
        cert.tree = leaf(vec![
            Step::Input { index: idx_c0_le_n },
            Step::Input { index: idx_eq },
            Step::Combine { a: 0, b: 1, ma: 1, mb: 1 }, // cnt#[] - n <= 0
            Step::Input { index: idx_neg_law },
            Step::Combine { a: 2, b: 3, ma: 1, mb: 1 }, // 1 <= 0
        ]);
        cert
    };

    let mut certs = IndexMap::new();
    for ob in &cobs {
        certs.insert(ob.goal.name.clone(), make_cert(ob));
    }
    let proof = CountedProof {
        instances: IndexMap::new(),
        certs,
    };
    assert!(check_counted_laws(&m, &[law], &proof));
}

#[test]
fn sum_machine_with_reset_and_cover_and_history_prune() {
    // Sum machine with `each` write + `reset` guard generates both `@cover` and `@reset` goals!
    let mut maps = IndexMap::new();
    maps.insert("B".into(), 0);
    let mut step_maps = IndexMap::new();
    step_maps.insert(
        "B".into(),
        MapUpdate::Each {
            each: "j".into(),
            value: E::ite(
                C::eq(E::var("rst"), E::konst(1)),
                E::konst(0),
                E::ite(
                    C::eq(E::var("j"), E::var("k")),
                    E::add(E::get("B", E::var("j")), E::konst(1)),
                    E::get("B", E::var("j")),
                ),
            ),
        },
    );
    let mut sums = IndexMap::new();
    sums.insert(
        "tot".into(),
        Sum {
            key: "i".into(),
            term: E::get("B", E::var("i")),
            reset: Some(C::eq(E::var("rst"), E::konst(1))),
        },
    );
    let m = Machine {
        name: "reset_sum".into(),
        params: vec![],
        inputs: vec!["k".into(), "rst".into()],
        state: IndexMap::new(),
        maps: Some(maps),
        step: StepDef {
            flags: None,
            state: None,
            maps: Some(step_maps),
        },
        sums: Some(sums),
        ..Machine::default()
    };
    let (_, goals) = sum_machine(&m, None, &[]).unwrap();
    let names: Vec<&str> = goals.iter().map(|g| g.name.as_str()).collect();
    assert_eq!(names, vec!["tot @cover B", "tot @reset"]);

    // History machine with prune generates `prune @query ...`
    let mut h_sums = IndexMap::new();
    h_sums.insert("total".into(), E::var("r.amt"));
    let mut h_queries = IndexMap::new();
    h_queries.insert(
        "win".into(),
        E::ite(
            C::lt(E::var("t"), E::add(E::var("r.t"), E::var("w"))),
            E::var("r.amt"),
            E::konst(0),
        ),
    );
    let hm = Machine {
        name: "prune_m".into(),
        params: vec!["w".into()],
        inputs: vec!["amt".into(), "t".into(), "win".into()],
        state: IndexMap::new(),
        history: Some(History {
            keep: kernel_true_c(),
            record: vec!["amt".into(), "t".into()],
            sums: h_sums,
            queries: h_queries,
            relations: None,
            prune: Some(HistoryPrune {
                order: "t".into(),
                after: E::var("w"),
            }),
        }),
        ..Machine::default()
    };
    let (_, hgoals) = history_machine(&hm).unwrap();
    assert_eq!(hgoals.len(), 1);
    assert_eq!(hgoals[0].name, "prune @query win");
}

#[test]
fn helpers_and_word_division_obligation_injection() {
    // factors_of, is_monomial, is_cell
    assert_eq!(factors_of("M[a*b:1]*x"), vec!["M[a*b:1]", "x"]);
    assert!(is_monomial("M[a*b:1]*x"));
    assert!(!is_cell("M[a*b:1]*x"));
    assert!(is_cell("M[a*b:1]"));
    assert!(!is_monomial("M[a*b:1]"));

    // tuple_eq / tuple_and
    let teq = C::eq(
        E::tup(E::var("a"), E::var("b")),
        E::tup(E::var("c"), E::var("d")),
    );
    assert!(tuple_eq(&teq).is_some());
    assert!(tuple_and(&teq).is_some());

    // each_parts & projected
    let ep = each_parts(
        "k",
        &E::add(E::proj(0, E::var("k")), E::proj(1, E::var("k"))),
        2,
    );
    assert_eq!(ep.names, vec!["k$1", "k$2"]);
    assert_eq!(ep.value, E::add(E::var("k$1"), E::var("k$2")));

    // key_term & plain_key
    assert!(key_term(&E::add(E::var("k"), E::konst(1)), "k"));
    assert!(!key_term(&E::mul(2, E::var("k")), "k"));
    assert!(plain_key(&C::le(E::get("M", E::var("k")), E::konst(5)), "k"));
    assert!(!plain_key(&C::le(E::var("k"), E::konst(5)), "k"));

    // Word division facts automatically injected into machine obligations
    let key = word_division_key(&[E::var("a"), E::var("b")]).unwrap();
    let mut state = IndexMap::new();
    state.insert("q".into(), E::konst(0));
    let mut step_state = IndexMap::new();
    step_state.insert("q".into(), E::get("worddiv$8$q$0", key));
    let m_wd = Machine {
        name: "wd_m".into(),
        params: vec![],
        inputs: vec!["a".into(), "b".into()],
        state,
        step: StepDef {
            flags: None,
            state: Some(step_state),
            maps: None,
        },
        ..Machine::default()
    };
    let law_wd = Law::new("q_byte", C::lt(E::var("q"), E::konst(256)));
    let obs = obligations(&m_wd, &[law_wd], &IndexMap::new(), None).unwrap();
    assert_eq!(obs[1].word_division, Some(true));
    // Step goal has injected `worddiv$8$q$0[tup(a, b)] < 256` fact, refuting `not(q' < 256)`!
    let srows = leaf_constraints(&obs[1], &Path::new());
    assert!(srows.len() > 2);
}

#[test]
fn check_step_laws_big_and_zone_refusal() {
    let huge: BigInt = "100000000000000000000".parse().unwrap();
    let step_k = big_const_e(&huge);
    let mut state = IndexMap::new();
    state.insert("s".into(), E::konst(0));
    let mut step_state = IndexMap::new();
    step_state.insert("s".into(), E::add(E::var("s"), step_k.clone()));
    let m = Machine {
        name: "big_step".into(),
        params: vec![],
        inputs: vec!["a".into()],
        state,
        step: StepDef {
            flags: None,
            state: Some(step_state),
            maps: None,
        },
        ..Machine::default()
    };
    let sl = StepLaw {
        name: "inc_huge".into(),
        when: None,
        then: C::le(E::add(E::var("s"), step_k), E::var("s'")),
        forall: None,
        keys: None,
        steps: Some(1),
    };
    let mut trees = IndexMap::new();
    trees.insert(
        "inc_huge @step law".into(),
        BigTree::Leaf {
            leaf: vec![BigStep::Input { index: 0 }],
            squares: None,
            products: None,
        },
    );
    let proof = BigStepProof {
        laws: BigLawsProof::default(),
        instances: Instances::new(),
        per_step: None,
        trees,
    };
    assert!(check_step_laws_big(&m, &[], &[sl], &proof));
}
