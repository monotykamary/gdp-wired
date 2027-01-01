//! Native Rust proc-macro DSL for `gdp-wired`:
//!
//! - `#[derive(GdpChoice)]` — C-like enum encoding (`COUNT`, `NAMES`, `as_u64`, `try_from_u64`, `From`/`TryFrom`)
//! - `gdp_rule! { ... }` — First-class stateful rule macro generating compiled Rust execution + symbolic `gdp_wired_ir::Machine`, `Law`, and `StepLaw`
//! - `gdp_fun! { ... }` — Stateless decision function macro generating compiled `run()` + symbolic `Machine` and `Law`s
//! - `gdp_chart! { ... }` — Flat and hierarchical statechart macro generating `<Name>Phase`, compiled `step()` / `phase()`, and symbolic `Machine` + `Law`s

mod chart;
mod choice;
mod expr;
mod fun;
mod rule;
mod types;
mod util;
mod variant;

use proc_macro::TokenStream;

/// Derive `gdp-wired` finite choice encoding on a C-like Rust `enum`.
///
/// Generates `COUNT`, `NAMES`, `as_u64`, `try_from_u64`, `From<Self> for u64`,
/// and `TryFrom<u64> for Self`.
#[proc_macro_derive(GdpChoice)]
pub fn derive_gdp_choice(input: TokenStream) -> TokenStream {
    match choice::expand_gdp_choice(input.into()) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Derive `gdp-wired` tagged variant encoding on a Rust `enum` with unit and/or single-`u64`
/// tuple variants (`COUNT`, `NAMES`, `TAG_*`, `tag`, `payload`, `from_tag_payload`).
#[proc_macro_derive(GdpVariant)]
pub fn derive_gdp_variant(input: TokenStream) -> TokenStream {
    match variant::expand_gdp_variant(input.into()) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Define a stateful `gdp-wired` rule with compiled zero-overhead native Rust
/// execution AND symbolic `gdp_wired_ir::{Machine, Law, StepLaw}` generation.
#[proc_macro]
pub fn gdp_rule(input: TokenStream) -> TokenStream {
    match rule::expand_gdp_rule(input.into()) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Define a stateless `gdp-wired` decision function with compiled native `run()`
/// AND symbolic `gdp_wired_ir::{Machine, Law}` generation.
#[proc_macro]
pub fn gdp_fun(input: TokenStream) -> TokenStream {
    match fun::expand_gdp_fun(input.into()) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Define a flat or hierarchical `gdp-wired` statechart with `<Name>Phase`,
/// compiled `step()` / `phase()`, and symbolic `gdp_wired_ir::{Machine, Law}` generation.
#[proc_macro]
pub fn gdp_chart(input: TokenStream) -> TokenStream {
    match chart::expand_gdp_chart(input.into()) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use quote::quote;

    #[test]
    fn rule_law_rejects_input_variable_at_compile_time() {
        let input = quote! {
            pub rule BadLaw {
                params { b: Nat }
                inputs { c: Nat }
                state  { s: Nat = 0 }
                step { s = s + c; }
                law bad("references input") { s <= b + c }
            }
        };
        let err = rule::expand_gdp_rule(input).expect_err("must reject input `c` in state law");
        let msg = err.to_string();
        assert!(
            msg.contains("input variable `c`") && msg.contains("state law"),
            "unexpected error message: {msg}"
        );
    }

    #[test]
    fn rule_law_rejects_flag_at_compile_time() {
        let input = quote! {
            pub rule BadFlagLaw {
                params { b: Nat }
                inputs { c: Nat }
                state  { s: Nat = 0 }
                flags  { admit = s < b; }
                step   { s = if admit { s + c } else { s }; }
                law bad("references flag") { flag::admit => s <= b }
            }
        };
        let err = rule::expand_gdp_rule(input).expect_err("must reject flag in state law");
        let msg = err.to_string();
        assert!(msg.contains("flag `admit`"), "unexpected error message: {msg}");
    }

    #[test]
    fn rule_step_law_when_rejects_after_state() {
        let input = quote! {
            pub rule BadStepLaw {
                params { b: Nat }
                inputs { c: Nat }
                state  { s: Nat = 0 }
                step   { s = s + c; }
                step_law bad("after in when") {
                    when { after.s > 0 }
                    then { after.s >= s }
                }
            }
        };
        let err = rule::expand_gdp_rule(input).expect_err("must reject `after.s` in `when`");
        let msg = err.to_string();
        assert!(msg.contains("`then`"), "unexpected error message: {msg}");
    }

    #[test]
    fn rule_rejects_division_by_zero() {
        let input = quote! {
            pub rule DivZero {
                inputs { x: Nat }
                state  { s: Nat = 0 }
                step   { s = x.div_by(0); }
            }
        };
        let err = rule::expand_gdp_rule(input).expect_err("must reject div_by(0)");
        let msg = err.to_string();
        assert!(msg.contains("at least 1"), "unexpected error message: {msg}");
    }

    #[test]
    fn rule_pre_rejects_state_and_input() {
        let input = quote! {
            pub rule BadPre {
                params { b: Nat }
                inputs { c: Nat }
                state  { s: Nat = 0 }
                pre    { c <= b }
                step   { s = s; }
            }
        };
        let err = rule::expand_gdp_rule(input).expect_err("must reject input in `pre`");
        assert!(err.to_string().contains("input variable `c`"));
    }

    #[test]
    fn choice_rejects_non_unit_variants_and_structs() {
        let bad_struct = quote! {
            struct NotAnEnum { x: u64 }
        };
        assert!(choice::expand_gdp_choice(bad_struct).is_err());

        let bad_tuple = quote! {
            enum BadEnum { A, B(u64) }
        };
        assert!(choice::expand_gdp_choice(bad_tuple).is_err());

        let bad_disc = quote! {
            enum BadDisc { A = 1, B = 2 }
        };
        assert!(choice::expand_gdp_choice(bad_disc).is_err());
    }

    #[test]
    fn chart_rejects_input_in_law_and_unknown_state() {
        let bad_law = quote! {
            pub chart BadChart {
                states { A, B }
                initial A;
                inputs { x: Nat }
                state  { total: Nat = 0 }
                transitions { A -> B { total = x; } }
                law nope("uses input") { total <= x }
            }
        };
        let err = chart::expand_gdp_chart(bad_law).expect_err("must reject input in chart law");
        assert!(err.to_string().contains("input variable `x`"));

        let bad_init = quote! {
            pub chart BadInit {
                states { A, B }
                initial Ghost;
                transitions { A -> B {} }
            }
        };
        let err = chart::expand_gdp_chart(bad_init).expect_err("must reject unknown initial");
        assert!(err.to_string().contains("unknown initial state `Ghost`"));
    }

    #[test]
    fn fun_rejects_unknown_out_field() {
        let bad_fun = quote! {
            pub fn BadFun {
                inputs { x: Nat }
                returns { y: Nat = x + 1 }
                law nope("unknown out") { out.z == x }
            }
        };
        let err = fun::expand_gdp_fun(bad_fun).expect_err("must reject unknown `out.z`");
        assert!(err.to_string().contains("out.z"));
    }
}
