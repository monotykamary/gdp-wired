//! Shared Intermediate Representation, exact arithmetic, reference evaluator, and builder API
//! for the Rust `gdp-wired` core engine.

pub mod ast;
pub mod bigint;
pub mod builder;
pub mod eval;
pub mod lin;
pub mod rich_types;

pub use ast::*;
pub use bigint::{BigInt, BigRat};
pub use builder::*;
pub use eval::*;
pub use lin::*;
pub use rich_types::*;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bigint_arithmetic_and_ceil_div() {
        let a: BigInt = "100000000000000000000".parse().unwrap();
        let b: BigInt = "3".parse().unwrap();
        let (q, r) = a.div_rem(&b);
        assert_eq!(&(&q * &b) + &r, a);
        assert_eq!(r, BigInt::one());
        assert_eq!(BigInt::from(7i64).ceil_div(&BigInt::from(3i64)), BigInt::from(3i64));
        assert_eq!(BigInt::from(-7i64).ceil_div(&BigInt::from(3i64)), BigInt::from(-2i64));
        assert_eq!(BigInt::from(6i64).ceil_div(&BigInt::from(3i64)), BigInt::from(2i64));
    }

    #[test]
    fn lin_canon_utf16_and_flip() {
        let l = Lin::v("x").add(&Lin::k(-5));
        assert_eq!(l.canon(), "1:-5,x:1");
        assert_eq!(l.canon_flip(), "1:6,x:-1");
    }

    #[test]
    fn budget_eval_and_counterexample_search() {
        let mut r = RuleBuilder::new("uncapped");
        let b = r.param("b");
        let m = r.param("m");
        let c = r.input("c");
        let s = r.state("s", 0);
        r.set_state(&s, when(s.lt(&b), s.clone() + c, s.clone()));
        let bounded = r.law("bounded", s.at_most(b + m));
        let mach = r.build();
        let cex = search(&mach, &bounded, 4, 200).expect("must find counterexample");
        assert!(!cex.trace.is_empty());
        assert!(!eval_law(&bounded, &cex.params, &cex.final_state, &mach).unwrap());
    }
}
