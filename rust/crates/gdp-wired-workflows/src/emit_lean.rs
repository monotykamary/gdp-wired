//! Standalone Lean 4.37.1 proof-replay emitter (`emit_lean_goals`, `emit_lean_certificate`,
//! `emit_lean_machine`) and statement-pinned handoff spec emitter (`emit_lean_handoff`).
//!
//! 1:1 Rust twin of `lean-kernel/emit.ts` (`goalToLean`) and `lean-kernel/handoff-spec.ts`
//! (`emitFactObligation`), symmetric with [`crate::emit_rs`] and [`crate::emit_c`].
//!
//! Nothing here is trusted: every goal/tree is re-checked by `gdp_wired_kernel::check` before
//! emission, and the emitted Lean 4 file is independently verified by Lean's own `decide +kernel`
//! against `Kernel.lean` / `Cert.lean`.

use crate::emit_rs::{GDP_WIRED_VERSION, sha256_hex};
use gdp_wired_interchange::{Certificate, try_goals_of};
use gdp_wired_ir::{C, Constraint, E, Goal, Law, LawsProof, Lin, Machine, RowSrc, Step, Tree};
use gdp_wired_kernel::{
    Path, PathAtom, canon, cell_parts, check, column_term, factors_of, is_cell, is_monomial,
    leaf_constraints, linear, term_column, with_products,
};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

pub const LEAN_HANDOFF_SCHEMA: &str = "gdp-wired/lean-handoff/v1";
pub const LEAN_VERSION: &str = "4.37.1";
pub const STANDARD_PERMITTED_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];

/// Options for standalone Lean 4 proof-replay emission.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct EmitLeanOptions {
    /// Optional Lean namespace / module name (sanitized to a safe Lean identifier).
    #[serde(default)]
    pub module_name: Option<String>,
    /// Lean tactic proving `checkGoal = true` (default: `"decide +kernel"`).
    #[serde(default)]
    pub check_by: Option<String>,
}

/// Result of standalone Lean 4 proof-replay emission (symmetric with `EmitRsResult` / `EmitCResult`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct EmitLeanResult {
    pub source: String,
    pub digest: String,
    pub module_name: String,
    pub theorem_names: Vec<String>,
    pub goal_count: usize,
    pub all_proven: bool,
}

/// Options for statement-pinned Lean 4 handoff emission (1:1 with `FactHandoffOptions`).
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct EmitLeanHandoffOptions {
    pub id: String,
    #[serde(default)]
    pub defs: Option<String>,
    #[serde(default)]
    pub permitted_axioms: Option<Vec<String>>,
    #[serde(default)]
    pub enable_nanoda: bool,
    #[serde(default)]
    pub include_built_ins: bool,
}

/// Statement-pinned Lean 4 handoff bundle (`Spec.lean`, `Proof.lean`, `Verifier.lean`,
/// `Challenge.lean`, `comparator.json`) matching `lean-kernel/handoff-spec.ts` 1:1.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LeanHandoffBundle {
    pub schema: String,
    pub id: String,
    pub lean_version: String,
    pub import_module: String,
    pub fns: Vec<String>,
    pub spec_lean: String,
    pub proof_stub_lean: String,
    pub verifier_lean: String,
    pub challenge_lean: String,
    pub comparator_json: String,
    pub spec_sha256: String,
    pub challenge_sha256: String,
    pub comparator_sha256: String,
    pub required_theorems: Vec<String>,
    pub digest: String,
}

fn lean_int(v: i64) -> String {
    if v < 0 {
        format!("({v})")
    } else {
        v.to_string()
    }
}

fn lean_list(xs: &[String]) -> String {
    format!("[{}]", xs.join(", "))
}

fn sanitize_lean_ident(raw: &str, fallback: &str) -> String {
    let mut out = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else if !out.is_empty() && !out.ends_with('_') {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_');
    if trimmed.is_empty() {
        return fallback.to_string();
    }
    let mut s = trimmed.to_string();
    if s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        s.insert_str(0, "Gdp_");
    }
    s
}

fn clean_doc(text: &str) -> String {
    text.replace("-/", "- /").replace("/-", "/ -")
}

fn lean_connective(op: &str, xs: &[String]) -> String {
    let neutral = if op == "and" {
        ".le (.const 0) (.const 0)"
    } else {
        ".lt (.const 0) (.const 0)"
    };
    if xs.is_empty() {
        return neutral.to_string();
    }
    if xs.len() == 1 {
        return format!(".{op} ({}) ({neutral})", xs[0]);
    }
    let mut iter = xs.iter().rev();
    let mut acc = iter.next().unwrap().clone();
    for y in iter {
        acc = format!(".{op} ({y}) ({acc})");
    }
    acc
}

fn enc_lean_e(e: &E, vars: &[String], maps: &[String], where_ctx: &str) -> Result<String, String> {
    let ix = |name: &str| {
        vars.iter()
            .position(|v| v == name)
            .ok_or_else(|| format!("{where_ctx}: no variable index for `{name}`"))
    };
    let mx = |name: &str| {
        maps.iter()
            .position(|m| m == name)
            .ok_or_else(|| format!("{where_ctx}: no map index for `{name}`"))
    };
    match e {
        E::Var { name } => Ok(format!(".var {}", ix(name)?)),
        E::Const { value } => Ok(format!(".const {value}")),
        E::Mul { k, a } => Ok(format!(".mul {k} ({})", enc_lean_e(a, vars, maps, where_ctx)?)),
        E::Add { a, b } => Ok(format!(
            ".add ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        E::Sub { a, b } => Ok(format!(
            ".sub ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        E::Min { a, b } => Ok(format!(
            ".min ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        E::Max { a, b } => Ok(format!(
            ".max ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        E::Prod { a, b } => Ok(format!(
            ".prod ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        E::If { c, then, els } => Ok(format!(
            ".ite ({}) ({}) ({})",
            enc_lean_c(c, vars, maps, where_ctx)?,
            enc_lean_e(then, vars, maps, where_ctx)?,
            enc_lean_e(els, vars, maps, where_ctx)?
        )),
        E::Get { map, key } => Ok(format!(
            ".get {} ({})",
            mx(map)?,
            enc_lean_e(key, vars, maps, where_ctx)?
        )),
        E::Tup { a, b } => Ok(format!(
            ".tup ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        E::Proj { k, a } => Ok(format!(".proj {k} ({})", enc_lean_e(a, vars, maps, where_ctx)?)),
    }
}

fn enc_lean_c(c: &C, vars: &[String], maps: &[String], where_ctx: &str) -> Result<String, String> {
    let ix = |name: &str| {
        vars.iter()
            .position(|v| v == name)
            .ok_or_else(|| format!("{where_ctx}: no variable index for `{name}`"))
    };
    match c {
        C::Le { a, b } => Ok(format!(
            ".le ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        C::Lt { a, b } => Ok(format!(
            ".lt ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        C::Eq { a, b } => Ok(format!(
            ".eq ({}) ({})",
            enc_lean_e(a, vars, maps, where_ctx)?,
            enc_lean_e(b, vars, maps, where_ctx)?
        )),
        C::Not { x } => Ok(format!(".not ({})", enc_lean_c(x, vars, maps, where_ctx)?)),
        C::And { xs } => {
            let parts: Result<Vec<_>, _> = xs
                .iter()
                .map(|y| enc_lean_c(y, vars, maps, where_ctx))
                .collect();
            Ok(lean_connective("and", &parts?))
        }
        C::Or { xs } => {
            let parts: Result<Vec<_>, _> = xs
                .iter()
                .map(|y| enc_lean_c(y, vars, maps, where_ctx))
                .collect();
            Ok(lean_connective("or", &parts?))
        }
        C::Flag { name } => Ok(format!(".eq (.var {}) (.const 1)", ix(&format!("?{name}"))?)),
        C::All { .. } => Err(format!(
            "{where_ctx}: quantified `all` must be lowered before Lean Kern encoding"
        )),
    }
}

fn collect_vars_e(e: &E, out: &mut IndexSet<String>) {
    match e {
        E::Var { name } => {
            out.insert(name.clone());
        }
        E::Const { .. } => {}
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => collect_vars_e(a, out),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_vars_e(a, out);
            collect_vars_e(b, out);
        }
        E::If { c, then, els } => {
            collect_vars_c(c, out);
            collect_vars_e(then, out);
            collect_vars_e(els, out);
        }
    }
}

fn collect_vars_c(c: &C, out: &mut IndexSet<String>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_vars_e(a, out);
            collect_vars_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_vars_c(x, out);
            }
        }
        C::Not { x } => collect_vars_c(x, out),
        C::Flag { name } => {
            out.insert(format!("?{name}"));
        }
        C::All { c: body, .. } => collect_vars_c(body, out),
    }
}

fn collect_maps_e(e: &E, out: &mut IndexSet<String>) {
    match e {
        E::Get { map, key } => {
            out.insert(map.clone());
            collect_maps_e(key, out);
        }
        E::Var { .. } | E::Const { .. } => {}
        E::Mul { a, .. } | E::Proj { a, .. } => collect_maps_e(a, out),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_maps_e(a, out);
            collect_maps_e(b, out);
        }
        E::If { c, then, els } => {
            collect_maps_c(c, out);
            collect_maps_e(then, out);
            collect_maps_e(els, out);
        }
    }
}

fn collect_maps_c(c: &C, out: &mut IndexSet<String>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_maps_e(a, out);
            collect_maps_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_maps_c(x, out);
            }
        }
        C::Not { x } => collect_maps_c(x, out),
        C::Flag { .. } => {}
        C::All { c: body, .. } => collect_maps_c(body, out),
    }
}

fn collect_choices_e(e: &E, terms: &mut IndexSet<String>, subterms: &mut Vec<E>) {
    subterms.push(e.clone());
    match e {
        E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
            terms.insert(term_column(e));
            collect_choices_e(a, terms, subterms);
            collect_choices_e(b, terms, subterms);
        }
        E::If { c, then, els } => {
            terms.insert(term_column(e));
            collect_choices_c(c, terms, subterms);
            collect_choices_e(then, terms, subterms);
            collect_choices_e(els, terms, subterms);
        }
        E::Add { a, b } | E::Prod { a, b } | E::Tup { a, b } => {
            collect_choices_e(a, terms, subterms);
            collect_choices_e(b, terms, subterms);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => {
            collect_choices_e(a, terms, subterms);
        }
        E::Var { .. } | E::Const { .. } => {}
    }
}

fn collect_choices_c(c: &C, terms: &mut IndexSet<String>, subterms: &mut Vec<E>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_choices_e(a, terms, subterms);
            collect_choices_e(b, terms, subterms);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_choices_c(x, terms, subterms);
            }
        }
        C::Not { x } => collect_choices_c(x, terms, subterms),
        C::Flag { .. } => {}
        C::All { c: body, .. } => collect_choices_c(body, terms, subterms),
    }
}

fn cell_key_lins(cell: &str) -> Vec<Lin> {
    let p = cell_parts(cell);
    if let Some(ks) = p.keys {
        ks
    } else if let Some(k) = p.key {
        vec![k]
    } else {
        Vec::new()
    }
}

fn decide_lin(lin: &Lin, path: &Path) -> Option<bool> {
    if lin.terms.iter().all(|(k, _)| k == "1") {
        return Some(lin.constant() <= 0);
    }
    if let Some(atom) = path.get(&canon(lin)) {
        return Some(atom.holds);
    }
    let flipped = Lin::k(1).add(&lin.scale(-1));
    path.get(&canon(&flipped)).map(|atom| !atom.holds)
}

fn collect_leaves<'a>(
    t: &'a Tree,
    path: Path,
    goal: &Goal,
    out: &mut Vec<(&'a Tree, Path, Vec<Constraint>)>,
) {
    match t {
        Tree::Leaf { .. } => {
            let base = leaf_constraints(goal, &path);
            out.push((t, path, base));
        }
        Tree::Split { split, yes, no } => {
            let id = canon(split);
            let mut p_yes = path.clone();
            p_yes.insert(
                id.clone(),
                PathAtom {
                    lin: split.clone(),
                    holds: true,
                },
            );
            collect_leaves(yes, p_yes, goal, out);
            let mut p_no = path;
            p_no.insert(
                id,
                PathAtom {
                    lin: split.clone(),
                    holds: false,
                },
            );
            collect_leaves(no, p_no, goal, out);
        }
    }
}

fn encode_goal_to_lean(
    goal: &Goal,
    tree: &Tree,
    idx: usize,
    check_by: &str,
) -> Result<(String, String), String> {
    let mut leaf_list = Vec::new();
    collect_leaves(tree, Path::new(), goal, &mut leaf_list);

    let mut var_set = IndexSet::new();
    let mut map_set = IndexSet::new();
    let mut terms = IndexSet::new();
    let mut subterms = Vec::new();
    for h in &goal.hyps {
        collect_vars_c(h, &mut var_set);
        collect_maps_c(h, &mut map_set);
        collect_choices_c(h, &mut terms, &mut subterms);
    }
    let vars: Vec<String> = var_set.into_iter().collect();

    let mut cells = IndexSet::new();
    let mut monos = IndexSet::new();

    fn add_cell(
        name: &str,
        cells: &mut IndexSet<String>,
        monos: &mut IndexSet<String>,
        terms: &mut IndexSet<String>,
    ) {
        if !cells.insert(name.to_string()) {
            return;
        }
        for lin in cell_key_lins(name) {
            for (k, _) in lin.terms.iter() {
                if k == "1" {
                    continue;
                }
                if is_monomial(k) {
                    add_mono(k, cells, monos, terms);
                } else if k.contains('[') {
                    add_cell(k, cells, monos, terms);
                } else if k.starts_with('⟦') {
                    terms.insert(k.to_string());
                }
            }
        }
    }

    fn add_mono(
        name: &str,
        cells: &mut IndexSet<String>,
        monos: &mut IndexSet<String>,
        terms: &mut IndexSet<String>,
    ) {
        if !monos.insert(name.to_string()) {
            return;
        }
        for f in factors_of(name) {
            if is_cell(&f) {
                add_cell(&f, cells, monos, terms);
            }
        }
    }

    let prod_or_get: Vec<E> = subterms
        .into_iter()
        .filter(|e| matches!(e, E::Prod { .. } | E::Get { .. }))
        .collect();

    for (leaf_node, path, base) in &leaf_list {
        let Tree::Leaf {
            products, squares, ..
        } = leaf_node
        else {
            unreachable!();
        };
        let prods = products.as_deref().unwrap_or(&[]);
        let sqs = squares.as_deref().unwrap_or(&[]);
        let rows_here = with_products(base, prods, sqs);
        for r in &rows_here {
            for (k, _) in r.lin.terms.iter() {
                if k == "1" {
                    continue;
                }
                if is_monomial(k) {
                    add_mono(k, &mut cells, &mut monos, &mut terms);
                } else if k.contains('[') {
                    add_cell(k, &mut cells, &mut monos, &mut terms);
                } else if k.starts_with('⟦') {
                    terms.insert(k.to_string());
                }
            }
        }
        for atom in path.values() {
            for (k, _) in atom.lin.terms.iter() {
                if k == "1" {
                    continue;
                }
                if is_monomial(k) {
                    add_mono(k, &mut cells, &mut monos, &mut terms);
                } else if k.contains('[') {
                    add_cell(k, &mut cells, &mut monos, &mut terms);
                } else if k.starts_with('⟦') {
                    terms.insert(k.to_string());
                }
            }
        }
        for e in &prod_or_get {
            if let Some(lin) = linear(e, path) {
                for (k, _) in lin.terms.iter() {
                    if matches!(e, E::Prod { .. }) && is_monomial(k) {
                        add_mono(k, &mut cells, &mut monos, &mut terms);
                    }
                    if matches!(e, E::Get { .. }) && is_cell(k) {
                        add_cell(k, &mut cells, &mut monos, &mut terms);
                    }
                }
            }
        }
    }

    for c in &cells {
        map_set.insert(cell_parts(c).map);
    }
    let maps: Vec<String> = map_set.into_iter().collect();

    let mut plain_monos: Vec<String> = monos
        .iter()
        .filter(|m| factors_of(m).iter().all(|f| !is_cell(f)))
        .cloned()
        .collect();
    plain_monos.sort_by_key(|m| factors_of(m).len());

    let mut cell_monos: Vec<String> = monos
        .iter()
        .filter(|m| factors_of(m).iter().any(|f| is_cell(f)))
        .cloned()
        .collect();
    cell_monos.sort_by_key(|m| factors_of(m).len());

    let mut sorted_cells: Vec<String> = cells.iter().cloned().collect();
    sorted_cells.sort_by_key(|c| c.matches('[').count());

    let mut late = Vec::new();
    let mut placed = IndexSet::new();
    fn place_col(
        name: &str,
        cells: &IndexSet<String>,
        cell_monos: &[String],
        placed: &mut IndexSet<String>,
        late: &mut Vec<String>,
    ) {
        if !placed.insert(name.to_string()) {
            return;
        }
        let deps: Vec<String> = if is_monomial(name) {
            factors_of(name)
        } else {
            cell_key_lins(name)
                .into_iter()
                .flat_map(|l| l.terms.iter().map(|(k, _)| k.to_string()).collect::<Vec<_>>())
                .collect()
        };
        for d in deps {
            if cells.contains(&d) || cell_monos.contains(&d) {
                place_col(&d, cells, cell_monos, placed, late);
            }
        }
        late.push(name.to_string());
    }
    for c in &sorted_cells {
        place_col(c, &cells, &cell_monos, &mut placed, &mut late);
    }
    for cm in &cell_monos {
        place_col(cm, &cells, &cell_monos, &mut placed, &mut late);
    }

    let mut sorted_terms: Vec<String> = terms.into_iter().collect();
    sorted_terms.sort_by_key(|t| {
        t.trim_start_matches('⟦')
            .trim_end_matches('⟧')
            .parse::<u64>()
            .unwrap_or(0)
    });

    let mut cols: Vec<String> = Vec::new();
    cols.extend(vars.iter().cloned());
    cols.extend(plain_monos);
    cols.extend(sorted_terms);
    cols.extend(late);

    let col_idx: IndexMap<String, usize> = cols
        .iter()
        .enumerate()
        .map(|(j, n)| (n.clone(), j))
        .collect();

    let dense = |lin: &Lin| -> Result<Vec<i64>, String> {
        let mut coefs = vec![0i64; cols.len()];
        for (k, &v) in lin.terms.iter() {
            if k == "1" {
                continue;
            }
            let &j = col_idx
                .get(k)
                .ok_or_else(|| format!("{}: no column for `{k}`", goal.name))?;
            coefs[j] = v;
        }
        while coefs.last() == Some(&0) {
            coefs.pop();
        }
        Ok(coefs)
    };

    let sparse_str = |coefs: &[i64]| -> String {
        let items: Vec<String> = coefs
            .iter()
            .enumerate()
            .filter(|(_, c)| **c != 0)
            .map(|(j, c)| format!("({j}, {})", lean_int(*c)))
            .collect();
        lean_list(&items)
    };

    let row_str = |lin: &Lin| -> Result<String, String> {
        let d = dense(lin)?;
        Ok(format!("(sp {} {})", sparse_str(&d), lean_int(lin.constant())))
    };

    let mut tab_entries = Vec::with_capacity(cols.len());
    for name in &cols {
        if is_monomial(name) {
            let mut fidxs: Vec<usize> = factors_of(name)
                .into_iter()
                .map(|f| {
                    col_idx
                        .get(&f)
                        .copied()
                        .ok_or_else(|| format!("{}: missing factor `{f}`", goal.name))
                })
                .collect::<Result<_, _>>()?;
            fidxs.sort_unstable();
            let s: Vec<String> = fidxs.into_iter().map(|j| j.to_string()).collect();
            tab_entries.push(format!(".mono {}", lean_list(&s)));
        } else if name.contains('[') {
            let cp = cell_parts(name);
            let mi = maps
                .iter()
                .position(|m| m == &cp.map)
                .ok_or_else(|| format!("{}: missing map `{}`", goal.name, cp.map))?;
            if let Some(ks) = cp.keys {
                let rks: Result<Vec<String>, _> = ks.iter().map(&row_str).collect();
                tab_entries.push(format!(".cellT {mi} {}", lean_list(&rks?)));
            } else if let Some(k) = cp.key {
                tab_entries.push(format!(".cell {mi} {}", row_str(&k)?));
            }
        } else if name.starts_with('⟦') {
            let term = column_term(name)
                .ok_or_else(|| format!("{}: missing term column `{name}`", goal.name))?;
            tab_entries.push(format!(
                ".term ({})",
                enc_lean_e(&term, &vars, &maps, &goal.name)?
            ));
        } else {
            let vi = vars
                .iter()
                .position(|v| v == name)
                .ok_or_else(|| format!("{}: missing var `{name}`", goal.name))?;
            tab_entries.push(format!(".var {vi}"));
        }
    }

    let mut leaf_at = 0usize;
    fn emit_tree<'a>(
        t: &Tree,
        leaf_list: &[(&'a Tree, Path, Vec<Constraint>)],
        leaf_at: &mut usize,
        cols: &[String],
        col_idx: &IndexMap<String, usize>,
        goal_name: &str,
        dense: &dyn Fn(&Lin) -> Result<Vec<i64>, String>,
        sparse_str: &dyn Fn(&[i64]) -> String,
        row_str: &dyn Fn(&Lin) -> Result<String, String>,
    ) -> Result<String, String> {
        match t {
            Tree::Split { split, yes, no } => {
                let sr = row_str(split)?;
                let ys = emit_tree(
                    yes, leaf_list, leaf_at, cols, col_idx, goal_name, dense, sparse_str, row_str,
                )?;
                let ns = emit_tree(
                    no, leaf_list, leaf_at, cols, col_idx, goal_name, dense, sparse_str, row_str,
                )?;
                Ok(format!(".split {sr}\n  ({ys})\n  ({ns})"))
            }
            Tree::Leaf {
                leaf,
                products,
                squares,
            } => {
                let (_, path, base) = &leaf_list[*leaf_at];
                *leaf_at += 1;
                let prods = products.as_deref().unwrap_or(&[]);
                let sqs = squares.as_deref().unwrap_or(&[]);
                let rows_all = with_products(base, prods, sqs);
                let n0 = base.len();

                let mut used_set = BTreeSet::new();
                for st in leaf {
                    if let Step::Input { index } = st {
                        if *index < n0 {
                            used_set.insert(*index);
                        }
                    }
                }
                for &(a, b) in prods {
                    if a < n0 {
                        used_set.insert(a);
                    }
                    if b < n0 {
                        used_set.insert(b);
                    }
                }
                let used: Vec<usize> = used_set.into_iter().collect();
                let at_map: BTreeMap<usize, usize> = used
                    .iter()
                    .enumerate()
                    .map(|(j, &old)| (old, j))
                    .collect();
                let remap = |i: usize| -> usize {
                    if i < n0 {
                        at_map[&i]
                    } else {
                        used.len() + i - n0
                    }
                };

                let mut replay: Vec<Lin> = Vec::with_capacity(leaf.len());
                let mut steps_lean = Vec::with_capacity(leaf.len());
                for st in leaf {
                    match st {
                        Step::Input { index } => {
                            replay.push(rows_all[*index].lin.clone());
                            steps_lean.push(format!(".input {}", remap(*index)));
                        }
                        Step::Combine { a, b, ma, mb } => {
                            let combined = replay[*a].scale(*ma).add(&replay[*b].scale(*mb));
                            replay.push(combined);
                            steps_lean.push(format!(
                                ".combine {a} {b} {} {}",
                                lean_int(*ma),
                                lean_int(*mb)
                            ));
                        }
                        Step::Cut { of, g } => {
                            let from = &replay[*of];
                            let mut q = Lin::zero();
                            for (k, &v) in from.terms.iter() {
                                if k == "1" {
                                    continue;
                                }
                                if v % *g != 0 {
                                    return Err(format!(
                                        "{goal_name}: cut by {g} does not divide `{k}` ({v})"
                                    ));
                                }
                                let qv = v / *g;
                                if qv != 0 {
                                    q.terms.insert(k.clone(), qv);
                                }
                            }
                            let c0 = from.constant();
                            let cc = if c0 >= 0 {
                                (c0 + *g - 1) / *g
                            } else {
                                c0 / *g
                            };
                            if cc != 0 {
                                q.terms.insert("1".to_string(), cc);
                            }
                            let qd = dense(&q)?;
                            replay.push(q);
                            steps_lean.push(format!(
                                ".cut {of} {} {} {}",
                                lean_int(*g),
                                sparse_str(&qd),
                                lean_int(cc)
                            ));
                        }
                    }
                }

                // Cell equalities decided by the path
                let cell_cols: Vec<(usize, &String, gdp_wired_kernel::CellParts)> = cols
                    .iter()
                    .enumerate()
                    .filter(|(_, n)| is_cell(n))
                    .map(|(j, n)| (j, n, cell_parts(n)))
                    .collect();
                let zero = |a: &Lin, b: &Lin| -> bool {
                    let d = a.sub(b);
                    decide_lin(&d, path) == Some(true)
                        && decide_lin(&d.scale(-1), path) == Some(true)
                };
                let mut eqs = Vec::new();
                let mut pairs = Vec::new();
                for (a_idx, (ja, na, pa)) in cell_cols.iter().enumerate() {
                    for (jb, nb, pb) in cell_cols.iter().skip(a_idx + 1) {
                        if pa.map != pb.map {
                            continue;
                        }
                        let same = match (&pa.key, &pb.key, &pa.keys, &pb.keys) {
                            (Some(ka), Some(kb), _, _) => zero(ka, kb),
                            (_, _, Some(ksa), Some(ksb)) if ksa.len() == ksb.len() => {
                                ksa.iter().zip(ksb.iter()).all(|(x, y)| zero(x, y))
                            }
                            _ => false,
                        };
                        if same {
                            eqs.push(format!("({ja}, {jb})"));
                            let mut pair_key = [(*na).as_str(), (*nb).as_str()];
                            pair_key.sort_unstable();
                            pairs.push(format!("{}\n{}", pair_key[0], pair_key[1]));
                        }
                    }
                }

                let hint_of = |src: Option<&RowSrc>| -> String {
                    let Some(s) = src else {
                        return ".any".to_string();
                    };
                    match s {
                        RowSrc::Atom(i) => format!(".atom {}", path.len() - 1 - *i),
                        RowSrc::Fact(i) => format!(".fact {i}"),
                        RowSrc::Nat(name) => col_idx
                            .get(name)
                            .map(|j| format!(".nat {j}"))
                            .unwrap_or_else(|| ".any".to_string()),
                        RowSrc::Term(name) => col_idx
                            .get(name)
                            .map(|j| format!(".term {j}"))
                            .unwrap_or_else(|| ".any".to_string()),
                        RowSrc::Pair(a, b) => {
                            let mut pk = [a.as_str(), b.as_str()];
                            pk.sort_unstable();
                            let key = format!("{}\n{}", pk[0], pk[1]);
                            pairs
                                .iter()
                                .position(|p| p == &key)
                                .map(|j| format!(".eq {j}"))
                                .unwrap_or_else(|| ".any".to_string())
                        }
                    }
                };

                let mut at_entries = Vec::with_capacity(used.len());
                for &u in &used {
                    at_entries.push(format!(
                        "({}, {})",
                        row_str(&rows_all[u].lin)?,
                        hint_of(base[u].src.as_ref())
                    ));
                }
                let prod_entries: Vec<String> = prods
                    .iter()
                    .map(|&(a, b)| format!("({}, {})", remap(a), remap(b)))
                    .collect();
                let rest = format!(
                    "{} {} {}",
                    lean_list(&steps_lean),
                    lean_list(&eqs),
                    lean_list(&prod_entries)
                );
                if !sqs.is_empty() {
                    let sq_rows: Result<Vec<String>, _> = sqs.iter().map(row_str).collect();
                    Ok(format!(
                        ".leafSq {} {} {rest}",
                        lean_list(&at_entries),
                        lean_list(&sq_rows?)
                    ))
                } else {
                    Ok(format!(".leafAt {} {rest}", lean_list(&at_entries)))
                }
            }
        }
    }

    let hyps_lean: Result<Vec<String>, _> = goal
        .hyps
        .iter()
        .map(|h| enc_lean_c(h, &vars, &maps, &goal.name))
        .collect();
    let tree_lean = emit_tree(
        tree,
        &leaf_list,
        &mut leaf_at,
        &cols,
        &col_idx,
        &goal.name,
        &dense,
        &sparse_str,
        &row_str,
    )?;

    let thm_name = format!("t{idx}");
    let block = format!(
        "-- {}  ({} columns)\ndef {thm_name}_goal : Goal := ⟨{},\n  {}⟩\ndef {thm_name}_tree : Tree :=\n  {tree_lean}\ntheorem {thm_name} : ∀ env maps, ¬ ∀ c ∈ {thm_name}_goal.hyps, evalC env maps c = true :=\n  sound {thm_name}_goal {thm_name}_tree (by {check_by})",
        clean_doc(&goal.name),
        cols.len(),
        lean_list(&tab_entries),
        lean_list(&hyps_lean?),
    );
    Ok((thm_name, block))
}

/// Emit standalone Lean 4.37.1 replay source from kernel-verified `(Goal, Tree)` pairs.
///
/// Refuses any goal whose proof tree fails `gdp_wired_kernel::check` (zero solver trust).
pub fn emit_lean_goals(
    goals: &[(&Goal, &Tree)],
    opts: &EmitLeanOptions,
) -> Result<EmitLeanResult, String> {
    if goals.is_empty() {
        return Err("emit_lean_goals: requires at least one verified goal".to_string());
    }
    for (g, t) in goals {
        if !check(g, t) {
            return Err(format!(
                "emit_lean_goals: refusing to emit unverified goal `{}` (failed gdp_wired_kernel::check)",
                g.name
            ));
        }
    }
    let module_name = sanitize_lean_ident(
        opts.module_name.as_deref().unwrap_or("GdpWiredProof"),
        "GdpWiredProof",
    );
    let check_by = opts.check_by.as_deref().unwrap_or("decide +kernel");

    let mut theorem_names = Vec::with_capacity(goals.len());
    let mut blocks = Vec::with_capacity(goals.len());
    for (i, (g, t)) in goals.iter().enumerate() {
        let (tname, blk) = encode_goal_to_lean(g, t, i, check_by)?;
        theorem_names.push(tname);
        blocks.push(blk);
    }

    let axiom_lines: Vec<String> = theorem_names
        .iter()
        .map(|t| format!("#print axioms {module_name}.{t}"))
        .collect();

    let source = format!(
        "import Kernel\nopen Kern Cert\nset_option maxRecDepth 100000\n\n/-! Generated by gdp-wired {GDP_WIRED_VERSION} (emit_lean.rs). Independently checked by Lean's kernel via `{check_by}`. -/\n\nnamespace {module_name}\n\n{}\n\nend {module_name}\n\n{}\n",
        blocks.join("\n\n"),
        axiom_lines.join("\n"),
    );
    let digest = sha256_hex(source.as_bytes());
    Ok(EmitLeanResult {
        source,
        digest,
        module_name,
        theorem_names,
        goal_count: goals.len(),
        all_proven: true,
    })
}

/// Lower any verified Interchange [`Certificate`] to goals, re-verify every goal in
/// `gdp_wired_kernel::check`, and emit standalone Lean 4.37.1 proof-replay source.
pub fn emit_lean_certificate(
    cert: &Certificate,
    opts: &EmitLeanOptions,
) -> Result<EmitLeanResult, String> {
    let lowered = try_goals_of(cert)?;
    let Certificate::Goals { goals } = lowered else {
        return Err(
            "emit_lean_certificate: only natural-arithmetic goal certificates are supported"
                .to_string(),
        );
    };
    let pairs: Vec<(&Goal, &Tree)> = goals.iter().map(|gc| (&gc.goal, &gc.tree)).collect();
    emit_lean_goals(&pairs, opts)
}

/// Emit standalone Lean 4.37.1 proof-replay source for a proven `(Machine, Laws, LawsProof)`.
pub fn emit_lean_machine(
    machine: &Machine,
    laws: &[Law],
    proof: &LawsProof,
    opts: &EmitLeanOptions,
) -> Result<EmitLeanResult, String> {
    let mut eff_opts = opts.clone();
    if eff_opts.module_name.is_none() {
        eff_opts.module_name = Some(machine.name.clone());
    }
    let cert = Certificate::Laws {
        machine: machine.clone(),
        laws: laws.to_vec(),
        proof: proof.clone(),
    };
    emit_lean_certificate(&cert, &eff_opts)
}

fn enc_surface_e(
    e: &E,
    names: &BTreeMap<String, String>,
    fns: &IndexMap<String, gdp_wired_ir::FnDef>,
    where_ctx: &str,
) -> Result<String, String> {
    match e {
        E::Var { name } => names
            .get(name)
            .cloned()
            .ok_or_else(|| format!("{where_ctx}: unbound variable `{name}`")),
        E::Const { value } => Ok(value.to_string()),
        E::Mul { k, a } => Ok(format!("({k} * {})", enc_surface_e(a, names, fns, where_ctx)?)),
        E::Add { a, b } => Ok(format!(
            "({} + {})",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        E::Sub { a, b } => Ok(format!(
            "({} - {})",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        E::Prod { a, b } => Ok(format!(
            "({} * {})",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        E::Min { a, b } => Ok(format!(
            "(min {} {})",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        E::Max { a, b } => Ok(format!(
            "(max {} {})",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        E::If { c, then, els } => Ok(format!(
            "(if {} then {} else {})",
            enc_surface_c(c, names, fns, where_ctx)?,
            enc_surface_e(then, names, fns, where_ctx)?,
            enc_surface_e(els, names, fns, where_ctx)?
        )),
        E::Get { map, key } => {
            let lean_term = fns
                .get(map)
                .and_then(|f| f.lean.as_deref())
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| format!("{where_ctx}: missing `.lean` term for function `{map}`"))?;
            Ok(format!(
                "(({lean_term}) {})",
                enc_surface_e(key, names, fns, where_ctx)?
            ))
        }
        E::Tup { a, b } => Ok(format!(
            "(Kern.cpair {} {})",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        E::Proj { k, a } => Ok(format!(
            "(Kern.pickP {k} {})",
            enc_surface_e(a, names, fns, where_ctx)?
        )),
    }
}

fn enc_surface_c(
    c: &C,
    names: &BTreeMap<String, String>,
    fns: &IndexMap<String, gdp_wired_ir::FnDef>,
    where_ctx: &str,
) -> Result<String, String> {
    match c {
        C::Le { a, b } => Ok(format!(
            "{} ≤ {}",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        C::Lt { a, b } => Ok(format!(
            "{} < {}",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        C::Eq { a, b } => Ok(format!(
            "{} = {}",
            enc_surface_e(a, names, fns, where_ctx)?,
            enc_surface_e(b, names, fns, where_ctx)?
        )),
        C::Not { x } => Ok(format!("¬({})", enc_surface_c(x, names, fns, where_ctx)?)),
        C::And { xs } => {
            if xs.is_empty() {
                Ok("True".to_string())
            } else {
                let ps: Result<Vec<_>, _> = xs
                    .iter()
                    .map(|x| enc_surface_c(x, names, fns, where_ctx))
                    .collect();
                Ok(format!("({})", ps?.join(" ∧ ")))
            }
        }
        C::Or { xs } => {
            if xs.is_empty() {
                Ok("False".to_string())
            } else {
                let ps: Result<Vec<_>, _> = xs
                    .iter()
                    .map(|x| enc_surface_c(x, names, fns, where_ctx))
                    .collect();
                Ok(format!("({})", ps?.join(" ∨ ")))
            }
        }
        C::Flag { .. } | C::All { .. } => {
            Err(format!("{where_ctx}: handoff facts cannot contain flags or quantifiers"))
        }
    }
}

/// Emit a statement-pinned Lean 4.37.1 handoff bundle (`Spec.lean`, `Proof.lean` stub,
/// `Verifier.lean`, `Challenge.lean`, `comparator.json`) for custom function facts on `machine`
/// (1:1 Rust port of `lean-kernel/handoff-spec.ts`'s `emitFactObligation`).
pub fn emit_lean_handoff(
    machine: &Machine,
    opts: &EmitLeanHandoffOptions,
) -> Result<LeanHandoffBundle, String> {
    let id = sanitize_lean_ident(&opts.id, "");
    if id.is_empty() || id != opts.id {
        return Err(format!(
            "emit_lean_handoff: invalid Lean identifier `{}` (use ASCII letters, digits, underscores)",
            opts.id
        ));
    }

    let empty_fns = IndexMap::new();
    let fns = machine.fns.as_ref().unwrap_or(&empty_fns);
    let all_facts = machine.facts.as_deref().unwrap_or(&[]);

    let is_built_in = |fd: &gdp_wired_ir::FnDef| fd.recur.is_some() || fd.direct.is_some();

    let mut selected: Vec<&Law> = Vec::new();
    for fact in all_facts {
        let mut refs = IndexSet::new();
        collect_maps_c(&fact.holds, &mut refs);
        let built_in = !opts.include_built_ins
            && !refs.is_empty()
            && refs.iter().all(|r| fns.get(r).is_some_and(is_built_in));
        if !built_in {
            selected.push(fact);
        }
    }
    if selected.is_empty() {
        return Err(format!(
            "emit_lean_handoff({id}): no unproved function facts to discharge"
        ));
    }

    let mut used_fns = BTreeSet::new();
    for fact in &selected {
        let mut refs = IndexSet::new();
        collect_maps_c(&fact.holds, &mut refs);
        for mp in refs {
            if !fns.contains_key(&mp) {
                return Err(format!(
                    "emit_lean_handoff({id}): fact `{}` references non-function map `{mp}`",
                    fact.name
                ));
            }
            used_fns.insert(mp);
        }
    }
    let fn_list: Vec<String> = used_fns.into_iter().collect();
    for fname in &fn_list {
        let has_lean = fns
            .get(fname)
            .and_then(|f| f.lean.as_deref())
            .is_some_and(|s| !s.trim().is_empty());
        if !has_lean {
            return Err(format!(
                "emit_lean_handoff({id}): function `{fname}` has no `.lean` definition"
            ));
        }
    }

    let mut var_set = IndexSet::new();
    for p in &machine.params {
        var_set.insert(p.clone());
    }
    for fact in &selected {
        if let Some(fk) = &fact.forall {
            var_set.insert(fk.clone());
        }
        if let Some(ks) = &fact.keys {
            for k in ks {
                var_set.insert(k.clone());
            }
        }
        collect_vars_c(&fact.holds, &mut var_set);
    }
    let vars: Vec<String> = var_set.into_iter().collect();
    let maps: Vec<String> = fn_list.clone();

    let ix = |name: &str| -> usize { vars.iter().position(|v| v == name).unwrap() };
    let mx = |name: &str| -> usize { maps.iter().position(|m| m == name).unwrap() };

    let mut prop_defs = Vec::new();
    let mut stub_theorems = Vec::new();
    let mut verified_theorems = Vec::new();
    let mut challenge_theorems = Vec::new();
    let mut required_theorems = Vec::new();

    struct FactItem<'a> {
        index: usize,
        fact: &'a Law,
        prop_name: String,
        verified_name: String,
        used_params: Vec<String>,
        bound_keys: Vec<String>,
    }

    let mut single_facts: Vec<FactItem<'_>> = Vec::new();
    let mut multi_facts: Vec<FactItem<'_>> = Vec::new();

    for (index, &fact) in selected.iter().enumerate() {
        let mut bound_keys = Vec::new();
        if let Some(fk) = &fact.forall {
            bound_keys.push(fk.clone());
            if let Some(ks) = &fact.keys {
                bound_keys.extend(ks.iter().cloned());
            }
        }
        let bound_set: BTreeSet<&str> = bound_keys.iter().map(String::as_str).collect();
        let mut used_vars = IndexSet::new();
        collect_vars_c(&fact.holds, &mut used_vars);
        for v in &used_vars {
            if !bound_set.contains(v.as_str()) && !machine.params.contains(v) {
                return Err(format!(
                    "emit_lean_handoff({id}): fact `{}` reads non-parameter variable `{v}`",
                    fact.name
                ));
            }
        }
        let used_params: Vec<String> = machine
            .params
            .iter()
            .filter(|p| used_vars.contains(*p) && !bound_set.contains(p.as_str()))
            .cloned()
            .collect();

        let mut taken: BTreeSet<String> = used_params.iter().cloned().collect();
        let mut key_binders = Vec::with_capacity(bound_keys.len());
        for k_idx in 0..bound_keys.len() {
            let mut base = if k_idx == 0 {
                "k".to_string()
            } else {
                format!("k{}", k_idx + 1)
            };
            while taken.contains(&base) {
                base.push('_');
            }
            taken.insert(base.clone());
            key_binders.push(base);
        }

        let mut surface_names = BTreeMap::new();
        for p in &used_params {
            surface_names.insert(p.clone(), format!("«{p}»"));
        }
        for (orig, kb) in bound_keys.iter().zip(key_binders.iter()) {
            surface_names.insert(orig.clone(), kb.clone());
        }

        let mut all_binders: Vec<String> = used_params.iter().map(|p| format!("«{p}»")).collect();
        all_binders.extend(key_binders);

        let body = enc_surface_c(
            &fact.holds,
            &surface_names,
            fns,
            &format!("emit_lean_handoff({id}): {}", fact.name),
        )?;
        let prop = if all_binders.is_empty() {
            body
        } else {
            format!("∀ ({} : Nat), {body}", all_binders.join(" "))
        };

        let prop_name = format!("{id}_fact_{index}_prop");
        let qualified_prop = format!("GdpHandoffSpec.{prop_name}");
        let thm_name = format!("{id}_fact_{index}");
        let verified_name = format!("verified_{thm_name}");

        prop_defs.push(format!(
            "/-- {} -/\ndef {prop_name} : Prop := {prop}",
            clean_doc(&fact.name)
        ));
        stub_theorems.push(format!(
            "/-- {} -/\ntheorem {thm_name} : {qualified_prop} := by\n  sorry",
            clean_doc(&fact.name)
        ));
        verified_theorems.push(format!("theorem {verified_name} : {qualified_prop} := {thm_name}"));
        challenge_theorems.push(format!("theorem {verified_name} : {qualified_prop} := sorry"));
        required_theorems.push(verified_name.clone());

        let item = FactItem {
            index,
            fact,
            prop_name,
            verified_name,
            used_params,
            bound_keys,
        };
        if fact.keys.as_ref().is_some_and(|ks| !ks.is_empty()) {
            multi_facts.push(item);
        } else {
            single_facts.push(item);
        }
    }

    let import_module = if multi_facts.is_empty() {
        "Kernel"
    } else {
        "Sets"
    };
    let fn_hyp_binders = maps
        .iter()
        .enumerate()
        .map(|(j, n)| format!("(hm{j} : μ {} = ({}))", mx(n), fns[n].lean.as_deref().unwrap().trim()))
        .collect::<Vec<_>>()
        .join(" ");
    let fn_hyp_names: Vec<String> = (0..maps.len()).map(|j| format!("hm{j}")).collect();
    let mut simp_parts = vec![
        "holdsC".to_string(),
        "evalE".to_string(),
        "evalC_iff".to_string(),
        "upd".to_string(),
    ];
    simp_parts.extend(fn_hyp_names.iter().cloned());
    let simp_set = simp_parts.join(", ");

    let call_args = |item: &FactItem<'_>| -> String {
        let mut args: Vec<String> = item.used_params.iter().map(|p| format!("(ρ {})", ix(p))).collect();
        for (k_idx, _) in item.bound_keys.iter().enumerate() {
            args.push(if k_idx == 0 {
                "v".to_string()
            } else {
                format!("w{k_idx}")
            });
        }
        args.join(" ")
    };

    let mut bridge_blocks = Vec::new();
    let mut verifier_bridge = Vec::new();
    let mut challenge_bridge = Vec::new();

    if !single_facts.is_empty() {
        let mut lits = Vec::new();
        for fi in &single_facts {
            let ec = enc_lean_c(&fi.fact.holds, &vars, &maps, &id)?;
            let fv = match &fi.fact.forall {
                Some(k) => format!("some {}", ix(k)),
                None => "none".to_string(),
            };
            lits.push(format!("⟨{ec}, {fv}⟩"));
        }
        let plain_params = single_facts
            .iter()
            .map(|fi| format!("(hf{} : {})", fi.index, fi.prop_name))
            .collect::<Vec<_>>()
            .join(" ");
        let branches = single_facts
            .iter()
            .map(|fi| {
                let intro = if fi.fact.forall.is_some() { "intro v; " } else { "" };
                let args = call_args(fi);
                let cite = if args.is_empty() {
                    "hplain".to_string()
                } else {
                    format!("hplain {args}")
                };
                format!(
                    "  · simp only [MLaw.Holds]; {intro}have hplain := hf{}; unfold {} at hplain; exact (evalC_iff _ _ _).mpr (by simpa [{simp_set}] using {cite})",
                    fi.index, fi.prop_name
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        let cases = format!(
            "rcases hl with {}",
            vec!["rfl"; single_facts.len()].join(" | ")
        );
        bridge_blocks.push(format!(
            "def {id}_handoff_facts : List MLaw := {}\n\ntheorem {id}_handoff_facts_of_plain {plain_params}\n    (ρ : Nat → Nat) (μ : Nat → Nat → Nat) {fn_hyp_binders} :\n    ∀ l ∈ {id}_handoff_facts, l.Holds ρ μ := by\n  intro l hl\n  simp only [{id}_handoff_facts, List.mem_cons, List.not_mem_nil, or_false] at hl\n  {cases}\n{branches}",
            lean_list(&lits)
        ));
        let vname = format!("verified_{id}_handoff_facts");
        let vargs = single_facts
            .iter()
            .map(|fi| fi.verified_name.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        verifier_bridge.push(format!(
            "theorem {vname} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) {fn_hyp_binders} :\n    ∀ l ∈ GdpHandoffSpec.{id}_handoff_facts, l.Holds ρ μ :=\n  GdpHandoffSpec.{id}_handoff_facts_of_plain {vargs} ρ μ {}",
            fn_hyp_names.join(" ")
        ));
        challenge_bridge.push(format!(
            "theorem {vname} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) {fn_hyp_binders} :\n    ∀ l ∈ GdpHandoffSpec.{id}_handoff_facts, l.Holds ρ μ := sorry"
        ));
        required_theorems.push(vname);
    }

    if !multi_facts.is_empty() {
        let mut lits = Vec::new();
        for fi in &multi_facts {
            let ec = enc_lean_c(&fi.fact.holds, &vars, &maps, &id)?;
            let fk = ix(fi.fact.forall.as_deref().unwrap());
            let ks: Vec<String> = fi
                .fact
                .keys
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .map(|k| ix(k).to_string())
                .collect();
            lits.push(format!("(⟨{ec}, some {fk}⟩, {})", lean_list(&ks)));
        }
        let plain_params = multi_facts
            .iter()
            .map(|fi| format!("(hf{} : {})", fi.index, fi.prop_name))
            .collect::<Vec<_>>()
            .join(" ");
        let branches = multi_facts
            .iter()
            .map(|fi| {
                let ws = (0..fi.fact.keys.as_deref().unwrap_or(&[]).len())
                    .map(|k| format!("w{}", k + 1))
                    .collect::<Vec<_>>()
                    .join(" ");
                let args = call_args(fi);
                let cite = if args.is_empty() {
                    "hplain".to_string()
                } else {
                    format!("hplain {args}")
                };
                format!(
                    "  · simp only [holdsOver]; intro {ws}; simp only [MLaw.Holds]; intro v; have hplain := hf{}; unfold {} at hplain; exact (evalC_iff _ _ _).mpr (by simpa [{simp_set}] using {cite})",
                    fi.index, fi.prop_name
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        let cases = format!(
            "rcases hp with {}",
            vec!["rfl"; multi_facts.len()].join(" | ")
        );
        bridge_blocks.push(format!(
            "def {id}_handoff_pfacts : List (MLaw × List Nat) := {}\n\ntheorem {id}_handoff_pfacts_of_plain {plain_params}\n    (ρ : Nat → Nat) (μ : Nat → Nat → Nat) {fn_hyp_binders} :\n    ∀ p ∈ {id}_handoff_pfacts, holdsOver p.1 μ p.2 ρ := by\n  intro p hp\n  simp only [{id}_handoff_pfacts, List.mem_cons, List.not_mem_nil, or_false] at hp\n  {cases}\n{branches}",
            lean_list(&lits)
        ));
        let vname = format!("verified_{id}_handoff_pfacts");
        let vargs = multi_facts
            .iter()
            .map(|fi| fi.verified_name.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        verifier_bridge.push(format!(
            "theorem {vname} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) {fn_hyp_binders} :\n    ∀ p ∈ GdpHandoffSpec.{id}_handoff_pfacts, holdsOver p.1 μ p.2 ρ :=\n  GdpHandoffSpec.{id}_handoff_pfacts_of_plain {vargs} ρ μ {}",
            fn_hyp_names.join(" ")
        ));
        challenge_bridge.push(format!(
            "theorem {vname} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) {fn_hyp_binders} :\n    ∀ p ∈ GdpHandoffSpec.{id}_handoff_pfacts, holdsOver p.1 μ p.2 ρ := sorry"
        ));
        required_theorems.push(vname);
    }

    let defs_block = opts
        .defs
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|d| format!("\n{d}\n"))
        .unwrap_or_default();

    let spec_lean = format!(
        "import {import_module}\nopen Kern Cert\nset_option maxRecDepth 100000\n\n/-! Statement-pinned obligation spec for `{id}`. Regenerated from the canonical Machine AST on verification. -/\n{defs_block}\nnamespace GdpHandoffSpec\n{}\n\n{}\nend GdpHandoffSpec\n",
        prop_defs.join("\n\n"),
        bridge_blocks.join("\n\n"),
    );

    let proof_stub_lean = format!(
        "import Spec\nopen Kern Cert\n\n/-! Fill in the proofs below. Do not edit Spec.lean or Challenge.lean: verification regenerates them from the rule. -/\n\n{}\n",
        stub_theorems.join("\n\n"),
    );

    let axiom_prints = required_theorems
        .iter()
        .map(|t| format!("set_option pp.fullNames true in\n#print axioms {t}"))
        .collect::<Vec<_>>()
        .join("\n");

    let verifier_lean = format!(
        "import Spec\nimport Proof\nopen Kern Cert\n\n/-! Fixed verifier tail: type-checks Proof against regenerated GdpHandoffSpec and prints fully qualified axioms. -/\n\n{}\n{}\n{axiom_prints}\n",
        verified_theorems.join("\n"),
        if verifier_bridge.is_empty() {
            String::new()
        } else {
            format!("\n{}\n", verifier_bridge.join("\n\n"))
        },
    );

    let challenge_lean = format!(
        "import Spec\nopen Kern Cert\n\n/-! Canonical challenge statements for `lake comparator` (`{id}`). Regenerated from the canonical Machine AST. -/\n\n{}\n{}",
        challenge_theorems.join("\n"),
        if challenge_bridge.is_empty() {
            String::new()
        } else {
            format!("\n{}\n", challenge_bridge.join("\n\n"))
        },
    );

    let permitted_axioms: Vec<String> = opts.permitted_axioms.clone().unwrap_or_else(|| {
        STANDARD_PERMITTED_AXIOMS
            .iter()
            .map(|s| s.to_string())
            .collect()
    });
    let comp_val = json!({
        "challenge_module": "Challenge",
        "solution_module": "Verifier",
        "theorem_names": required_theorems,
        "permitted_axioms": permitted_axioms,
        "enable_nanoda": opts.enable_nanoda,
    });
    let comparator_json = format!(
        "{}\n",
        serde_json::to_string_pretty(&comp_val).map_err(|e| e.to_string())?
    );

    let spec_sha256 = sha256_hex(spec_lean.as_bytes());
    let challenge_sha256 = sha256_hex(challenge_lean.as_bytes());
    let comparator_sha256 = sha256_hex(comparator_json.as_bytes());
    let digest = sha256_hex(
        format!("{spec_sha256}:{challenge_sha256}:{comparator_sha256}").as_bytes(),
    );

    Ok(LeanHandoffBundle {
        schema: LEAN_HANDOFF_SCHEMA.to_string(),
        id,
        lean_version: LEAN_VERSION.to_string(),
        import_module: import_module.to_string(),
        fns: fn_list,
        spec_lean,
        proof_stub_lean,
        verifier_lean,
        challenge_lean,
        comparator_json,
        spec_sha256,
        challenge_sha256,
        comparator_sha256,
        required_theorems,
        digest,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{FnDef, RuleBuilder, when};
    use gdp_wired_solver::prove_laws;

    #[test]
    fn emits_lean_proof_replay_from_proven_machine() {
        let mut r = RuleBuilder::new("budget_lean");
        let cap = r.param("cap");
        let amt = r.input("amt");
        let used = r.state("used", 0);
        let ok = r.flag("ok", (used.clone() + amt.clone()).at_most(cap.clone()));
        r.set_state(&used, when(ok, used.clone() + amt, used.clone()));
        let law = r.law("under_cap", used.at_most(cap));
        let m = r.build();

        let mut opts = gdp_wired_solver::ProveOptions::default();
        let v = prove_laws(&m, &[law.clone()], &mut opts);
        assert!(v.proven && v.checked);

        let res = emit_lean_machine(
            &m,
            &[law],
            v.proof.as_ref().unwrap(),
            &EmitLeanOptions::default(),
        )
        .expect("emit_lean_machine must succeed");
        assert!(res.all_proven);
        assert!(res.goal_count >= 2);
        assert!(res.source.contains("import Kernel"));
        assert!(res.source.contains("namespace budget_lean"));
        assert!(res.source.contains("by decide +kernel"));
        assert!(res.source.contains("#print axioms budget_lean.t0"));
    }

    #[test]
    fn emits_statement_pinned_lean_handoff_bundle() {
        let mut fns = IndexMap::new();
        fns.insert(
            "fee".to_string(),
            FnDef {
                js: "(x) => Math.floor(x / 10)".to_string(),
                lean: Some("fun x => x / 10".to_string()),
                recur: None,
                arity: Some(1),
                call: None,
                direct: None,
            },
        );
        let m = Machine {
            name: "fee_model".to_string(),
            params: vec![],
            inputs: vec![],
            state: IndexMap::new(),
            fns: Some(fns),
            facts: Some(vec![Law::forall(
                "fee_le_arg",
                "x",
                C::le(E::get("fee", E::var("x")), E::var("x")),
            )]),
            ..Machine::default()
        };

        let bundle = emit_lean_handoff(
            &m,
            &EmitLeanHandoffOptions {
                id: "fee_handoff".to_string(),
                ..EmitLeanHandoffOptions::default()
            },
        )
        .expect("emit_lean_handoff must succeed");
        assert_eq!(bundle.schema, LEAN_HANDOFF_SCHEMA);
        assert_eq!(bundle.lean_version, LEAN_VERSION);
        assert_eq!(bundle.import_module, "Kernel");
        assert!(bundle.spec_lean.contains("namespace GdpHandoffSpec"));
        assert!(bundle.spec_lean.contains("fee_handoff_fact_0_prop"));
        assert!(bundle.verifier_lean.contains("#print axioms verified_fee_handoff_fact_0"));
        assert!(bundle.comparator_json.contains("\"challenge_module\": \"Challenge\""));
    }
}
