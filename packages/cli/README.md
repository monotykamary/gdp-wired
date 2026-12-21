# gdp-wired-cli

Companion command-line runner for [**gdp-wired**](https://gdpwired.dev) — an automatic, kernel-checked prover for
stateful rules (budgets, caps, rate limits, workflows, access policies, and protocols) with Lean 4 replay and GPU
counterexample search.

## Choosing the right entry point

- **TypeScript / JavaScript projects:** install [`gdp-wired`](https://www.npmjs.com/package/gdp-wired) directly
  (`npm install gdp-wired`) to write typed rules (`rule()`, `fun()`, `chart()`, `relationalRule()`), prove them with
  `proveRule`, and ship compiled JS or runtime policy shields. See the [Guide](https://gdpwired.dev/guide).
- **Rust projects:** use the native 10-crate Rust SDK (`gdp_rule!`, `gdp_fun!`, `gdp_chart!`, zero-cost 0-byte
  `Proof<Tag, Names>`, `authz`, `unsafe_safety`, `prove_bv`, `verify_prophecy_rust`). See
  [Native Rust SDK & frontiers](https://gdpwired.dev/guide/rust).
- **Existing code in 11 languages (or CI-only extraction):** use `gdp-wired-cli` to extract rules from source files
  (Python, Ruby, Elixir, Java, Kotlin, Go, Rust, Swift, C, C++, TypeScript, Effect, XState), verify them against real
  runs, and prove stated laws.

## Usage

```sh
npx gdp-wired-cli check src/limiter.py
npx gdp-wired-cli check src/billing.ts --emit-test
```

Full documentation: [gdpwired.dev/languages](https://gdpwired.dev/languages) ·
[github.com/monotykamary/gdp-wired](https://github.com/monotykamary/gdp-wired)
