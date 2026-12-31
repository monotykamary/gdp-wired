//! Trusted DAG / lemma-indexed certificate checker (1:1 Rust twin of `lean-kernel/DagCert.lean`
//! and `kernel/dag-cert.ts`).
//!
//! Zero solver dependencies, panic-free, single linear pass:
//! - `DagCertNode::Leaf` asserts a nogood clause `lits` (non-constant signed linear atoms) refuted
//!   by a `Cert` derivation over `with_products(try_leaf_constraints(goal, root ++ lits), ...)`.
//! - `DagCertNode::Res` resolves two strictly earlier nodes `yes < i` and `no < i` on a non-constant
//!   linear `pivot`, verifying `(pivot, true) ∈ C_yes` and `(pivot, false) ∈ C_no`, and deriving
//!   `(C_yes \ {(pivot, true)}) ∪ (C_no \ {(pivot, false)})` without collapsing opposite polarities.
//!
//! Accepted iff every node replays cleanly and the final node derives the empty clause `[]`.

use crate::check::check_refutation;
use crate::kernel::{Path, PathAtom, canon, try_leaf_constraints, with_products};
use gdp_wired_ir::{Goal, Lin, Step, Tree, cmp_utf16, is_safe_int, safe_sub};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use serde_json::{Map as JsonMap, Number as JsonNumber, Value as JsonValue};
use std::cmp::Ordering;
use std::collections::HashSet;

pub const DAG_CERT_FORMAT: &str = "gdp-wired/dag-cert";
pub const DAG_CERT_VERSION: &str = "1.0";

/// A signed linear atom: `holds == true` asserts `lin <= 0`, `holds == false` asserts `1 - lin <= 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DagLit {
    pub lin: Lin,
    pub holds: bool,
}

/// A single step in a topologically ordered DAG refutation certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum DagCertNode {
    Leaf {
        lits: Vec<DagLit>,
        leaf: Vec<Step>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        products: Option<Vec<(usize, usize)>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        squares: Option<Vec<Lin>>,
    },
    Res {
        yes: usize,
        no: usize,
        pivot: Lin,
    },
}

/// Topologically ordered DAG / lemma-indexed refutation certificate.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DagCert {
    pub nodes: Vec<DagCertNode>,
}

#[inline]
fn is_safe_lin(lin: &Lin) -> bool {
    lin.terms.values().all(|&c| is_safe_int(c))
}

/// Valid non-constant literal linear form: every coefficient and its negation stay JS-safe
/// integers, `1 - const` stays JS-safe (so `flip(lin)` is exact), and at least one variable has
/// a nonzero coefficient (matching Lean's `!allZero l.coefs`).
fn is_valid_lit_lin(lin: &Lin) -> bool {
    let mut has_var = false;
    let mut c1: i64 = 0;
    for (key, &c) in &lin.terms {
        if !is_safe_int(c) || !c.checked_neg().is_some_and(is_safe_int) {
            return false;
        }
        if key == "1" {
            c1 = c;
        } else if c != 0 {
            has_var = true;
        }
    }
    has_var && safe_sub(1, c1).is_some()
}

fn normalize_lin(lin: &Lin) -> Lin {
    let mut terms = IndexMap::new();
    for (k, v) in lin.iter_js_order() {
        if v != 0 {
            terms.insert(k.to_string(), v);
        }
    }
    Lin { terms }
}

/// Canonical signed literal key matching Lean's `sameLit` and TypeScript's `dagLitKey`.
/// Opposite polarities of the same atom produce distinct keys `(atom, true)` vs `(atom, false)`.
pub fn dag_lit_key(lin: &Lin, holds: bool) -> (String, bool) {
    let mut keys: Vec<&str> = lin
        .terms
        .iter()
        .filter(|(_, c)| **c != 0)
        .map(|(k, _)| k.as_str())
        .collect();
    keys.sort_by(|a, b| cmp_utf16(a, b));

    let mut a = String::new();
    for (i, k) in keys.iter().enumerate() {
        if i > 0 {
            a.push(',');
        }
        a.push_str(k);
        a.push(':');
        a.push_str(&lin.terms[*k].to_string());
    }

    let mut flip_keys = keys.clone();
    if !flip_keys.contains(&"1") {
        flip_keys.push("1");
        flip_keys.sort_by(|x, y| cmp_utf16(x, y));
    }
    let mut b = String::new();
    let mut first = true;
    for k in flip_keys {
        let c = if k == "1" {
            1i64.saturating_sub(lin.constant())
        } else {
            lin.terms[k].saturating_neg()
        };
        if c != 0 {
            if !first {
                b.push(',');
            }
            first = false;
            b.push_str(k);
            b.push(':');
            b.push_str(&c.to_string());
        }
    }

    if cmp_utf16(&b, &a) == Ordering::Less {
        (b, !holds)
    } else {
        (a, holds)
    }
}

/// Builds `root ++ lits` preserving Lean's list semantics (every atom emitted as a row, first-wins lookup).
fn build_leaf_path(root: &Path, lits: &[DagLit]) -> Path {
    let mut out = Path::new();
    let mut dup: usize = 0;
    for a in root.values() {
        let id = canon(&a.lin);
        if out.contains_key(&id) {
            out.insert(format!("@{dup}"), a.clone());
            dup += 1;
        } else {
            out.insert(id, a.clone());
        }
    }
    for lit in lits {
        let norm = normalize_lin(&lit.lin);
        let id = canon(&norm);
        let atom = PathAtom {
            lin: norm,
            holds: lit.holds,
        };
        if out.contains_key(&id) {
            out.insert(format!("@{dup}"), atom);
            dup += 1;
        } else {
            out.insert(id, atom);
        }
    }
    out
}

/// Verifies a `DagCert` against `goal` below `root` in a single linear pass over `cert.nodes`.
/// Panic-free, zero solver dependencies, 1:1 mirror of `lean-kernel/DagCert.lean` and `kernel/dag-cert.ts`.
pub fn check_dag_cert(goal: &Goal, cert: &DagCert, root: &Path) -> bool {
    if cert.nodes.is_empty() {
        return false;
    }

    let mut derived: Vec<HashSet<(String, bool)>> = Vec::with_capacity(cert.nodes.len());

    for (i, node) in cert.nodes.iter().enumerate() {
        match node {
            DagCertNode::Leaf {
                lits,
                leaf,
                products,
                squares,
            } => {
                let mut clause: HashSet<(String, bool)> = HashSet::with_capacity(lits.len());
                for lit in lits {
                    if !is_valid_lit_lin(&lit.lin) {
                        return false;
                    }
                    clause.insert(dag_lit_key(&lit.lin, lit.holds));
                }

                let mut norm_squares = Vec::new();
                if let Some(sqs) = squares {
                    norm_squares.reserve(sqs.len());
                    for sq in sqs {
                        if !is_safe_lin(sq) {
                            return false;
                        }
                        norm_squares.push(normalize_lin(sq));
                    }
                }

                let leaf_path = build_leaf_path(root, lits);
                let Ok(base_rows) = try_leaf_constraints(goal, &leaf_path) else {
                    return false;
                };

                let prods: &[(usize, usize)] = products.as_deref().unwrap_or(&[]);
                let prefix_len = base_rows.len() + norm_squares.len();
                for (p_idx, &(a, b)) in prods.iter().enumerate() {
                    let limit = prefix_len + p_idx;
                    if a >= limit || b >= limit {
                        return false;
                    }
                }

                let all_rows = with_products(&base_rows, prods, &norm_squares);
                if !check_refutation(&all_rows, leaf, true) {
                    return false;
                }
                derived.push(clause);
            }
            DagCertNode::Res { yes, no, pivot } => {
                if *yes >= i || *no >= i || !is_valid_lit_lin(pivot) {
                    return false;
                }
                let yes_key = dag_lit_key(pivot, true);
                let no_key = dag_lit_key(pivot, false);
                let cy = &derived[*yes];
                let cn = &derived[*no];
                if !cy.contains(&yes_key) || !cn.contains(&no_key) {
                    return false;
                }
                let mut cres: HashSet<(String, bool)> =
                    HashSet::with_capacity(cy.len().saturating_add(cn.len()));
                for k in cy {
                    if k != &yes_key {
                        cres.insert(k.clone());
                    }
                }
                for k in cn {
                    if k != &no_key {
                        cres.insert(k.clone());
                    }
                }
                derived.push(cres);
            }
        }
    }

    derived.last().is_some_and(HashSet::is_empty)
}

/// Top-level DAG certificate checker from an empty root path (1:1 mirror of `Kern.checkDagGoal`).
pub fn check_dag_goal(goal: &Goal, cert: &DagCert) -> bool {
    check_dag_cert(goal, cert, &Path::new())
}

/// Converts any ordinary kernel split `Tree` into an equivalent linear-size `DagCert`.
pub fn tree_to_dag_cert(tree: &Tree) -> DagCert {
    fn go(t: &Tree, path: &mut Vec<DagLit>, nodes: &mut Vec<DagCertNode>) -> usize {
        match t {
            Tree::Leaf {
                leaf,
                products,
                squares,
            } => {
                let idx = nodes.len();
                nodes.push(DagCertNode::Leaf {
                    lits: path.clone(),
                    leaf: leaf.clone(),
                    products: products.clone(),
                    squares: squares.clone(),
                });
                idx
            }
            Tree::Split { split, yes, no } => {
                path.push(DagLit {
                    lin: split.clone(),
                    holds: true,
                });
                let y = go(yes, path, nodes);
                path.pop();
                path.push(DagLit {
                    lin: split.clone(),
                    holds: false,
                });
                let n = go(no, path, nodes);
                path.pop();
                let idx = nodes.len();
                nodes.push(DagCertNode::Res {
                    yes: y,
                    no: n,
                    pivot: split.clone(),
                });
                idx
            }
        }
    }
    let mut path = Vec::new();
    let mut nodes = Vec::new();
    go(tree, &mut path, &mut nodes);
    DagCert { nodes }
}

// --- Canonical JSON interchange with `same_json` round-trip guard --------------------------------

fn same_json(a: &JsonValue, b: &JsonValue) -> bool {
    match (a, b) {
        (JsonValue::Null, JsonValue::Null) => true,
        (JsonValue::Bool(x), JsonValue::Bool(y)) => x == y,
        (JsonValue::String(x), JsonValue::String(y)) => x == y,
        (JsonValue::Number(x), JsonValue::Number(y)) => {
            if let (Some(xi), Some(yi)) = (x.as_i64(), y.as_i64()) {
                xi == yi
            } else if let (Some(xu), Some(yu)) = (x.as_u64(), y.as_u64()) {
                xu == yu
            } else {
                false
            }
        }
        (JsonValue::Array(xs), JsonValue::Array(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| same_json(x, y))
        }
        (JsonValue::Object(xo), JsonValue::Object(yo)) => {
            xo.len() == yo.len()
                && xo
                    .iter()
                    .all(|(k, xv)| yo.get(k).is_some_and(|yv| same_json(xv, yv)))
        }
        _ => false,
    }
}

fn json_safe_i64(v: &JsonValue) -> Option<i64> {
    let n = v.as_i64()?;
    is_safe_int(n).then_some(n)
}

fn json_usize(v: &JsonValue) -> Option<usize> {
    let n = v.as_u64()?;
    (n <= gdp_wired_ir::SAFE_MAX as u64).then_some(n as usize)
}

fn exact_keys(obj: &JsonMap<String, JsonValue>, allowed: &[&str]) -> bool {
    obj.keys().all(|k| allowed.contains(&k.as_str()))
}

fn encode_lin_value(lin: &Lin) -> JsonValue {
    let mut keys: Vec<&str> = lin
        .terms
        .iter()
        .filter(|(_, c)| **c != 0)
        .map(|(k, _)| k.as_str())
        .collect();
    keys.sort_by(|a, b| cmp_utf16(a, b));
    let mut map = JsonMap::new();
    for k in keys {
        map.insert(k.to_string(), JsonValue::Number(JsonNumber::from(lin.terms[k])));
    }
    JsonValue::Object(map)
}

fn encode_step_value(step: &Step) -> JsonValue {
    let mut map = JsonMap::new();
    match step {
        Step::Input { index } => {
            map.insert("kind".into(), JsonValue::String("input".into()));
            map.insert("index".into(), JsonValue::Number(JsonNumber::from(*index as u64)));
        }
        Step::Combine { a, b, ma, mb } => {
            map.insert("kind".into(), JsonValue::String("combine".into()));
            map.insert("a".into(), JsonValue::Number(JsonNumber::from(*a as u64)));
            map.insert("b".into(), JsonValue::Number(JsonNumber::from(*b as u64)));
            map.insert("ma".into(), JsonValue::Number(JsonNumber::from(*ma)));
            map.insert("mb".into(), JsonValue::Number(JsonNumber::from(*mb)));
        }
        Step::Cut { of, g } => {
            map.insert("kind".into(), JsonValue::String("cut".into()));
            map.insert("of".into(), JsonValue::Number(JsonNumber::from(*of as u64)));
            map.insert("g".into(), JsonValue::Number(JsonNumber::from(*g)));
        }
    }
    JsonValue::Object(map)
}

fn encode_dag_cert_value(cert: &DagCert) -> JsonValue {
    let mut nodes = Vec::with_capacity(cert.nodes.len());
    for nd in &cert.nodes {
        let mut obj = JsonMap::new();
        match nd {
            DagCertNode::Res { yes, no, pivot } => {
                obj.insert("kind".into(), JsonValue::String("res".into()));
                obj.insert("yes".into(), JsonValue::Number(JsonNumber::from(*yes as u64)));
                obj.insert("no".into(), JsonValue::Number(JsonNumber::from(*no as u64)));
                obj.insert("pivot".into(), encode_lin_value(pivot));
            }
            DagCertNode::Leaf {
                lits,
                leaf,
                products,
                squares,
            } => {
                obj.insert("kind".into(), JsonValue::String("leaf".into()));
                let jlits = lits
                    .iter()
                    .map(|l| {
                        let mut m = JsonMap::new();
                        m.insert("lin".into(), encode_lin_value(&l.lin));
                        m.insert("holds".into(), JsonValue::Bool(l.holds));
                        JsonValue::Object(m)
                    })
                    .collect();
                obj.insert("lits".into(), JsonValue::Array(jlits));
                obj.insert(
                    "leaf".into(),
                    JsonValue::Array(leaf.iter().map(encode_step_value).collect()),
                );
                if let Some(prods) = products {
                    if !prods.is_empty() {
                        obj.insert(
                            "products".into(),
                            JsonValue::Array(
                                prods
                                    .iter()
                                    .map(|&(a, b)| {
                                        JsonValue::Array(vec![
                                            JsonValue::Number(JsonNumber::from(a as u64)),
                                            JsonValue::Number(JsonNumber::from(b as u64)),
                                        ])
                                    })
                                    .collect(),
                            ),
                        );
                    }
                }
                if let Some(sqs) = squares {
                    if !sqs.is_empty() {
                        obj.insert(
                            "squares".into(),
                            JsonValue::Array(sqs.iter().map(encode_lin_value).collect()),
                        );
                    }
                }
            }
        }
        nodes.push(JsonValue::Object(obj));
    }
    let mut root = JsonMap::new();
    root.insert("format".into(), JsonValue::String(DAG_CERT_FORMAT.into()));
    root.insert("version".into(), JsonValue::String(DAG_CERT_VERSION.into()));
    root.insert("nodes".into(), JsonValue::Array(nodes));
    JsonValue::Object(root)
}

fn decode_lin_value(v: &JsonValue) -> Option<Lin> {
    let obj = v.as_object()?;
    let mut terms = IndexMap::with_capacity(obj.len());
    for (k, val) in obj {
        let c = json_safe_i64(val)?;
        terms.insert(k.clone(), c);
    }
    Some(Lin { terms })
}

fn decode_step_value(v: &JsonValue) -> Option<Step> {
    let obj = v.as_object()?;
    match obj.get("kind")?.as_str()? {
        "input" => {
            if !exact_keys(obj, &["kind", "index"]) {
                return None;
            }
            Some(Step::Input {
                index: json_usize(obj.get("index")?)?,
            })
        }
        "combine" => {
            if !exact_keys(obj, &["kind", "a", "b", "ma", "mb"]) {
                return None;
            }
            let a = json_usize(obj.get("a")?)?;
            let b = json_usize(obj.get("b")?)?;
            let ma = json_safe_i64(obj.get("ma")?)?;
            let mb = json_safe_i64(obj.get("mb")?)?;
            if ma <= 0 || mb <= 0 {
                return None;
            }
            Some(Step::Combine { a, b, ma, mb })
        }
        "cut" => {
            if !exact_keys(obj, &["kind", "of", "g"]) {
                return None;
            }
            let of = json_usize(obj.get("of")?)?;
            let g = json_safe_i64(obj.get("g")?)?;
            if g <= 0 {
                return None;
            }
            Some(Step::Cut { of, g })
        }
        _ => None,
    }
}

fn decode_dag_cert_value(v: &JsonValue) -> Option<DagCert> {
    let obj = v.as_object()?;
    if !exact_keys(obj, &["format", "version", "nodes"]) {
        return None;
    }
    if obj.get("format")?.as_str()? != DAG_CERT_FORMAT
        || obj.get("version")?.as_str()? != DAG_CERT_VERSION
    {
        return None;
    }
    let raw_nodes = obj.get("nodes")?.as_array()?;
    let mut nodes = Vec::with_capacity(raw_nodes.len());
    for nd in raw_nodes {
        let no = nd.as_object()?;
        match no.get("kind")?.as_str()? {
            "res" => {
                if !exact_keys(no, &["kind", "yes", "no", "pivot"]) {
                    return None;
                }
                let yes = json_usize(no.get("yes")?)?;
                let no_idx = json_usize(no.get("no")?)?;
                let pivot = decode_lin_value(no.get("pivot")?)?;
                nodes.push(DagCertNode::Res {
                    yes,
                    no: no_idx,
                    pivot,
                });
            }
            "leaf" => {
                if !exact_keys(no, &["kind", "lits", "leaf", "products", "squares"]) {
                    return None;
                }
                let raw_lits = no.get("lits")?.as_array()?;
                let mut lits = Vec::with_capacity(raw_lits.len());
                for rl in raw_lits {
                    let lo = rl.as_object()?;
                    if !exact_keys(lo, &["lin", "holds"]) {
                        return None;
                    }
                    let lin = decode_lin_value(lo.get("lin")?)?;
                    let holds = lo.get("holds")?.as_bool()?;
                    lits.push(DagLit { lin, holds });
                }
                let raw_steps = no.get("leaf")?.as_array()?;
                let mut leaf = Vec::with_capacity(raw_steps.len());
                for rs in raw_steps {
                    leaf.push(decode_step_value(rs)?);
                }
                let products = match no.get("products") {
                    None => None,
                    Some(pv) => {
                        let arr = pv.as_array()?;
                        let mut ps = Vec::with_capacity(arr.len());
                        for item in arr {
                            let pair = item.as_array()?;
                            if pair.len() != 2 {
                                return None;
                            }
                            ps.push((json_usize(&pair[0])?, json_usize(&pair[1])?));
                        }
                        if ps.is_empty() { None } else { Some(ps) }
                    }
                };
                let squares = match no.get("squares") {
                    None => None,
                    Some(sv) => {
                        let arr = sv.as_array()?;
                        let mut sqs = Vec::with_capacity(arr.len());
                        for item in arr {
                            sqs.push(decode_lin_value(item)?);
                        }
                        if sqs.is_empty() { None } else { Some(sqs) }
                    }
                };
                nodes.push(DagCertNode::Leaf {
                    lits,
                    leaf,
                    products,
                    squares,
                });
            }
            _ => return None,
        }
    }
    Some(DagCert { nodes })
}

/// Encodes a `DagCert` into canonical interchange JSON (wire-compatible with `kernel/dag-cert.ts`).
pub fn encode_dag_cert_json(cert: &DagCert) -> String {
    encode_dag_cert_value(cert).to_string()
}

/// Decodes a canonical `DagCert` JSON document with a `same_json` round-trip guard:
/// refuses any document whose re-encoded canonical JSON differs from the parsed input.
pub fn decode_dag_cert_json(text: &str) -> Option<DagCert> {
    let raw: JsonValue = serde_json::from_str(text).ok()?;
    let cert = decode_dag_cert_value(&raw)?;
    let round_tripped = encode_dag_cert_value(&cert);
    same_json(&raw, &round_tripped).then_some(cert)
}

/// Decodes a `DagCert` JSON document with the canonical round-trip guard and checks it against `goal`.
pub fn check_dag_cert_json(goal: &Goal, text: &str, root: &Path) -> bool {
    let Some(cert) = decode_dag_cert_json(text) else {
        return false;
    };
    check_dag_cert(goal, &cert, root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{C, E, SAFE_MAX};

    fn diamond_goal(stages: usize) -> Goal {
        let mut hyps = vec![C::or(vec![
            C::le(E::var("a0"), E::konst(0)),
            C::le(E::var("b0"), E::konst(0)),
        ])];
        for i in 0..stages {
            hyps.push(C::or(vec![
                C::le(E::konst(1), E::var(format!("a{i}"))),
                C::le(E::var(format!("a{}", i + 1)), E::konst(0)),
                C::le(E::var(format!("b{}", i + 1)), E::konst(0)),
            ]));
            hyps.push(C::or(vec![
                C::le(E::konst(1), E::var(format!("b{i}"))),
                C::le(E::var(format!("a{}", i + 1)), E::konst(0)),
                C::le(E::var(format!("b{}", i + 1)), E::konst(0)),
            ]));
        }
        hyps.push(C::le(E::konst(1), E::var(format!("a{stages}"))));
        hyps.push(C::le(E::konst(1), E::var(format!("b{stages}"))));
        Goal::new(format!("diamond-{stages}"), hyps)
    }

    fn hand_built_diamond_cert(stages: usize) -> DagCert {
        let mut nodes = Vec::new();
        let pa = |i: usize| Lin::v(format!("a{i}"));
        let pb = |i: usize| Lin::v(format!("b{i}"));
        let mut a_node = vec![0usize; stages + 1];
        let mut b_node = vec![0usize; stages + 1];

        a_node[stages] = nodes.len();
        nodes.push(DagCertNode::Leaf {
            lits: vec![DagLit {
                lin: pa(stages),
                holds: true,
            }],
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
            products: None,
            squares: None,
        });
        b_node[stages] = nodes.len();
        nodes.push(DagCertNode::Leaf {
            lits: vec![DagLit {
                lin: pb(stages),
                holds: true,
            }],
            leaf: vec![
                Step::Input { index: 0 },
                Step::Input { index: 2 },
                Step::Combine {
                    a: 0,
                    b: 1,
                    ma: 1,
                    mb: 1,
                },
            ],
            products: None,
            squares: None,
        });

        for i in (0..stages).rev() {
            let la = nodes.len();
            nodes.push(DagCertNode::Leaf {
                lits: vec![
                    DagLit {
                        lin: pa(i),
                        holds: true,
                    },
                    DagLit {
                        lin: pa(i + 1),
                        holds: false,
                    },
                    DagLit {
                        lin: pb(i + 1),
                        holds: false,
                    },
                ],
                leaf: vec![Step::Input { index: 3 }],
                products: None,
                squares: None,
            });
            let ra1 = nodes.len();
            nodes.push(DagCertNode::Res {
                yes: a_node[i + 1],
                no: la,
                pivot: pa(i + 1),
            });
            a_node[i] = nodes.len();
            nodes.push(DagCertNode::Res {
                yes: b_node[i + 1],
                no: ra1,
                pivot: pb(i + 1),
            });

            let lb = nodes.len();
            nodes.push(DagCertNode::Leaf {
                lits: vec![
                    DagLit {
                        lin: pb(i),
                        holds: true,
                    },
                    DagLit {
                        lin: pa(i + 1),
                        holds: false,
                    },
                    DagLit {
                        lin: pb(i + 1),
                        holds: false,
                    },
                ],
                // Row 0..2 = lits, Row 3 = `1 - a_i <= 0` from stage-i `a_i` clause, Row 4 = `1 <= 0` from `b_i` clause.
                leaf: vec![Step::Input { index: 4 }],
                products: None,
                squares: None,
            });
            let rb1 = nodes.len();
            nodes.push(DagCertNode::Res {
                yes: a_node[i + 1],
                no: lb,
                pivot: pa(i + 1),
            });
            b_node[i] = nodes.len();
            nodes.push(DagCertNode::Res {
                yes: b_node[i + 1],
                no: rb1,
                pivot: pb(i + 1),
            });
        }

        let top_leaf = nodes.len();
        nodes.push(DagCertNode::Leaf {
            lits: vec![
                DagLit {
                    lin: pa(0),
                    holds: false,
                },
                DagLit {
                    lin: pb(0),
                    holds: false,
                },
            ],
            leaf: vec![Step::Input { index: 2 }],
            products: None,
            squares: None,
        });
        let r0 = nodes.len();
        nodes.push(DagCertNode::Res {
            yes: a_node[0],
            no: top_leaf,
            pivot: pa(0),
        });
        nodes.push(DagCertNode::Res {
            yes: b_node[0],
            no: r0,
            pivot: pb(0),
        });
        DagCert { nodes }
    }

    #[test]
    fn accepts_shared_lemma_diamond_dags_and_json_round_trip() {
        for stages in [2, 8, 25] {
            let g = diamond_goal(stages);
            let cert = hand_built_diamond_cert(stages);
            assert_eq!(cert.nodes.len(), 6 * stages + 5);
            assert!(check_dag_goal(&g, &cert));
            let json = encode_dag_cert_json(&cert);
            assert!(check_dag_cert_json(&g, &json, &Path::new()));
        }
    }

    #[test]
    fn rejects_tampered_indices_cycles_pivots_leaves_and_tautologies() {
        let g = diamond_goal(2);
        let valid = hand_built_diamond_cert(2);
        assert!(check_dag_goal(&g, &valid));
        let last = valid.nodes.len() - 1;

        // OOB index
        let mut c = valid.clone();
        c.nodes[last] = DagCertNode::Res {
            yes: 999,
            no: last - 1,
            pivot: Lin::v("b0"),
        };
        assert!(!check_dag_goal(&g, &c));

        // Self-reference cycle
        let mut c = valid.clone();
        c.nodes[last] = DagCertNode::Res {
            yes: last,
            no: last - 1,
            pivot: Lin::v("b0"),
        };
        assert!(!check_dag_goal(&g, &c));

        // Forward reference
        let mut c = valid.clone();
        c.nodes[9] = DagCertNode::Res {
            yes: 4,
            no: 14,
            pivot: Lin::v("a1"),
        };
        assert!(!check_dag_goal(&g, &c));

        // Wrong pivot
        let mut c = valid.clone();
        c.nodes[last] = DagCertNode::Res {
            yes: 13,
            no: 15,
            pivot: Lin::v("a0"),
        };
        assert!(!check_dag_goal(&g, &c));

        // Flipped pivot without swapping parents
        let mut c = valid.clone();
        c.nodes[last] = DagCertNode::Res {
            yes: 13,
            no: 15,
            pivot: Lin::k(1).sub(&Lin::v("b0")),
        };
        assert!(!check_dag_goal(&g, &c));

        // Swapped yes/no
        let mut c = valid.clone();
        c.nodes[last] = DagCertNode::Res {
            yes: 15,
            no: 13,
            pivot: Lin::v("b0"),
        };
        assert!(!check_dag_goal(&g, &c));

        // Constant pivot
        let mut c = valid.clone();
        c.nodes[last] = DagCertNode::Res {
            yes: 13,
            no: 15,
            pivot: Lin::k(0),
        };
        assert!(!check_dag_goal(&g, &c));

        // Forged leaf derivation
        let mut c = valid.clone();
        c.nodes[0] = DagCertNode::Leaf {
            lits: vec![DagLit {
                lin: Lin::v("a2"),
                holds: true,
            }],
            leaf: vec![Step::Input { index: 0 }],
            products: None,
            squares: None,
        };
        assert!(!check_dag_goal(&g, &c));

        // Truncated (non-empty final clause) and empty cert
        assert!(!check_dag_goal(
            &g,
            &DagCert {
                nodes: valid.nodes[..last].to_vec(),
            }
        ));
        assert!(!check_dag_goal(&g, &DagCert { nodes: vec![] }));

        // Non-safe flip constant (-SAFE_MAX -> 1 - (-SAFE_MAX) = 2^53)
        let mut unsafe_lin = Lin::v("x");
        unsafe_lin.terms.insert("1".into(), -SAFE_MAX);
        assert!(!check_dag_goal(
            &Goal::new("t", vec![C::le(E::var("x"), E::konst(0)), C::le(E::konst(1), E::var("x"))]),
            &DagCert {
                nodes: vec![DagCertNode::Leaf {
                    lits: vec![DagLit {
                        lin: unsafe_lin,
                        holds: true,
                    }],
                    leaf: vec![Step::Input { index: 0 }],
                    products: None,
                    squares: None,
                }],
            }
        ));

        // Tautological resolvent (opposite polarities on non-pivot y) cannot collapse to empty
        let sat = Goal::new("sat", vec![C::le(E::var("x"), E::konst(5))]);
        let taut = DagCert {
            nodes: vec![
                DagCertNode::Leaf {
                    lits: vec![
                        DagLit { lin: Lin::v("x"), holds: true },
                        DagLit { lin: Lin::v("y"), holds: true },
                        DagLit { lin: Lin::v("y"), holds: false },
                    ],
                    leaf: vec![
                        Step::Input { index: 1 },
                        Step::Input { index: 2 },
                        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
                    ],
                    products: None,
                    squares: None,
                },
                DagCertNode::Leaf {
                    lits: vec![
                        DagLit { lin: Lin::v("x"), holds: false },
                        DagLit { lin: Lin::v("y"), holds: false },
                        DagLit { lin: Lin::v("y"), holds: true },
                    ],
                    leaf: vec![
                        Step::Input { index: 1 },
                        Step::Input { index: 2 },
                        Step::Combine { a: 0, b: 1, ma: 1, mb: 1 },
                    ],
                    products: None,
                    squares: None,
                },
                DagCertNode::Res {
                    yes: 0,
                    no: 1,
                    pivot: Lin::v("x"),
                },
            ],
        };
        assert!(!check_dag_goal(&sat, &taut));

        // Tampered JSON round-trip rejection (extra field / zero coef / wrong version)
        let json = encode_dag_cert_json(&valid);
        let mut parsed: JsonValue = serde_json::from_str(&json).unwrap();
        parsed.as_object_mut().unwrap().insert("extra".into(), JsonValue::from(1));
        assert!(decode_dag_cert_json(&parsed.to_string()).is_none());
        assert!(!check_dag_cert_json(&g, &parsed.to_string(), &Path::new()));

        let mut bad_ver: JsonValue = serde_json::from_str(&json).unwrap();
        bad_ver.as_object_mut().unwrap().insert("version".into(), JsonValue::from("2.0"));
        assert!(decode_dag_cert_json(&bad_ver.to_string()).is_none());
    }
}
