//! Trusted linear derivation and witness checkers (1:1 port of `core/check.ts` and `Cert.lean` / `Rationals.lean`).

use gdp_wired_ir::{
    BigConstraint, BigInt, BigLin, BigStep, Constraint, Lin, Step, ceil_div_i64, is_safe_int,
    safe_add, safe_mul,
};
use indexmap::IndexMap;

#[inline]
fn exact_lin(lin: &Lin) -> bool {
    lin.terms.values().all(|&c| is_safe_int(c))
}

/// Checks a linear refutation derivation over integers (`integral = true`) or rationals (`integral = false`).
///
/// Matches `core/check.ts`'s `checkRefutation` verbatim:
/// - `Input`: index in bounds, every coefficient a JS safe integer (`|c| <= 2^53 - 1`); strict iff `!integral && c.strict`.
/// - `Combine`: `a < i`, `b < i`, safe positive multipliers `ma > 0`, `mb > 0`; every product and resulting
///   coefficient stays a safe integer; strict iff `strict[a] || strict[b]`.
/// - `Cut`: integer domain only (`integral == true`), `of < i`, safe `g > 0` dividing every variable coefficient
///   of `rows[of]`; variable coefficients divided by `g`, constant rounded up with `ceil_div_i64`; not strict.
/// - Final row: exists, every variable coefficient is `0`, and `constant > 0 || (last_strict && constant >= 0)`.
pub fn check_refutation(constraints: &[Constraint], steps: &[Step], integral: bool) -> bool {
    let mut rows: Vec<Lin> = Vec::with_capacity(steps.len());
    let mut strict: Vec<bool> = Vec::with_capacity(steps.len());

    for (i, s) in steps.iter().enumerate() {
        match s {
            Step::Input { index } => {
                let Some(c) = constraints.get(*index) else {
                    return false;
                };
                if !exact_lin(&c.lin) {
                    return false;
                }
                rows.push(c.lin.clone());
                strict.push(!integral && c.strict);
            }
            Step::Combine { a, b, ma, mb } => {
                if !(*a < i && *b < i && is_safe_int(*ma) && is_safe_int(*mb) && *ma > 0 && *mb > 0)
                {
                    return false;
                }
                let mut out: IndexMap<String, i64> = IndexMap::new();
                for (lin, m) in [(&rows[*a], *ma), (&rows[*b], *mb)] {
                    for (key, c) in lin.iter_js_order() {
                        let Some(prod) = safe_mul(m, c) else {
                            return false;
                        };
                        let cur = out.get(key).copied().unwrap_or(0);
                        // First operand's sum is 0 + prod = prod (safe); second operand checks safe_add
                        // which is equivalent to checking exact(out) after both rows.
                        let Some(sum) = safe_add(cur, prod) else {
                            return false;
                        };
                        out.insert(key.to_string(), sum);
                    }
                }
                let out_lin = Lin { terms: out };
                if !exact_lin(&out_lin) {
                    return false;
                }
                rows.push(out_lin);
                strict.push(strict[*a] || strict[*b]);
            }
            Step::Cut { of, g } => {
                if !integral {
                    return false;
                }
                if !(*of < i && is_safe_int(*g) && *g > 0) {
                    return false;
                }
                let row = &rows[*of];
                if !row.vars().all(|key| row.get(key) % *g == 0) {
                    return false;
                }
                let mut out: IndexMap<String, i64> = IndexMap::new();
                for key in row.vars() {
                    out.insert(key.to_string(), row.get(key) / *g);
                }
                out.insert("1".to_string(), ceil_div_i64(row.constant(), *g));
                rows.push(Lin { terms: out });
                strict.push(false);
            }
        }
    }

    let Some(last) = rows.last() else {
        return false;
    };
    let constant = last.constant();
    let last_strict = *strict.last().unwrap_or(&false);
    last.vars().all(|key| last.get(key) == 0) && (constant > 0 || (last_strict && constant >= 0))
}

/// Checks that an integer witness satisfies every constraint `lin <= 0`, with every coefficient,
/// witness value, product, and partial sum remaining a JS safe integer (`|v| <= 2^53 - 1`).
pub fn check_witness(constraints: &[Constraint], witness: &IndexMap<String, i64>) -> bool {
    constraints.iter().all(|c| {
        let mut sum: i64 = 0;
        for (key, a) in c.lin.iter_js_order() {
            let value = if key == "1" {
                1
            } else {
                let Some(&v) = witness.get(key) else {
                    return false;
                };
                v
            };
            if !is_safe_int(a) || !is_safe_int(value) {
                return false;
            }
            let Some(term) = safe_mul(a, value) else {
                return false;
            };
            let Some(next) = safe_add(sum, term) else {
                return false;
            };
            sum = next;
        }
        sum <= 0
    })
}

/// Arbitrary-precision twin of `check_refutation` (matching `core/check.ts`'s `checkRefutationBig`).
pub fn check_refutation_big(
    constraints: &[BigConstraint],
    steps: &[BigStep],
    integral: bool,
) -> bool {
    let mut rows: Vec<BigLin> = Vec::with_capacity(steps.len());
    let mut strict: Vec<bool> = Vec::with_capacity(steps.len());

    for (i, s) in steps.iter().enumerate() {
        match s {
            BigStep::Input { index } => {
                let Some(c) = constraints.get(*index) else {
                    return false;
                };
                rows.push(c.lin.clone());
                strict.push(!integral && c.strict);
            }
            BigStep::Combine { a, b, ma, mb } => {
                if !(*a < i && *b < i && ma.is_positive() && mb.is_positive()) {
                    return false;
                }
                let mut out: IndexMap<String, BigInt> = IndexMap::new();
                for (lin, m) in [(&rows[*a], ma), (&rows[*b], mb)] {
                    for (key, c) in lin.iter_js_order() {
                        let prod = m * c;
                        let next = match out.get(key) {
                            Some(cur) => cur + &prod,
                            None => prod,
                        };
                        out.insert(key.to_string(), next);
                    }
                }
                rows.push(BigLin { terms: out });
                strict.push(strict[*a] || strict[*b]);
            }
            BigStep::Cut { of, g } => {
                if !integral {
                    return false;
                }
                if !(*of < i && g.is_positive()) {
                    return false;
                }
                let row = &rows[*of];
                let zero = BigInt::zero();
                if !row
                    .vars()
                    .all(|key| (row.terms.get(key).unwrap_or(&zero) % g).is_zero())
                {
                    return false;
                }
                let mut out: IndexMap<String, BigInt> = IndexMap::new();
                for key in row.vars() {
                    let c = row.terms.get(key).unwrap_or(&zero);
                    out.insert(key.to_string(), c / g);
                }
                out.insert("1".to_string(), row.constant().ceil_div(g));
                rows.push(BigLin { terms: out });
                strict.push(false);
            }
        }
    }

    let Some(last) = rows.last() else {
        return false;
    };
    let constant = last.constant();
    let last_strict = *strict.last().unwrap_or(&false);
    let zero = BigInt::zero();
    last.vars()
        .all(|key| last.terms.get(key).unwrap_or(&zero).is_zero())
        && (constant.is_positive() || (last_strict && !constant.is_negative()))
}

/// Arbitrary-precision twin of `check_witness` (matching `core/check.ts`'s `checkWitnessBig`).
pub fn check_witness_big(constraints: &[BigConstraint], witness: &IndexMap<String, BigInt>) -> bool {
    constraints.iter().all(|c| {
        let mut sum = BigInt::zero();
        for (key, a) in c.lin.iter_js_order() {
            if key == "1" {
                sum = &sum + a;
            } else {
                let Some(value) = witness.get(key) else {
                    return false;
                };
                sum = &sum + &(a * value);
            }
        }
        !sum.is_positive()
    })
}
