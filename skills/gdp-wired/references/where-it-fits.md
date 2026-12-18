# Where it fits

| | gdp-wired | Lean (human or agent) | Bend |
|---|---|---|---|
| What it proves | Laws about stateful rules | Anything with a checked Lean proof | Programs that carry their proofs |
| Proof you write | None | Hand proof, or agent proof behind a statement/axiom gate | The proof, in the program |
| Budget rule, `s ≤ b + m` | 1 line (`proveRule`), 25 ms | 8 proof lines, 488 ms (plus agent compute if synthesized) | 84 proof lines, 137 ms |
| False law / bug | Real minimized counterexample run | Proof fails to close (no run unless paired with a falsifier) | Type error (no run) |

Numbers: `compare/README.md` in the gdp-wired repo (one Modal run, median of 5, whole command).

## Use gdp-wired for

- Linear laws over the rationals: fees in fractions, fractional tokens, ledgers in decimals (`ratRule`).
- Budgets, caps, quotas, rate limits, sliding windows, ledgers, escrows, workflows, approvals, access policies,
  entitlements: anything that is params + requests + state + a step.
- Invariants, per-key laws, one-step and k-step laws, histories, orderings at any distance (ghosts), liveness under
  fairness, refinement, decisions over a request, noninterference between two requests.
- Laws that must keep holding as the code changes: the proof reruns in milliseconds.

## Pair it with gdp-ts

gdp-ts holds every call site to a check; gdp-wired proves the check. Where a codebase demands gdp-ts proofs, mint them
from a proven `guard` or `gate` ([with gdp-ts](gdp-ts.md)): the policy is proven, and no caller can skip it.

## Pair with finite model checkers (Everystate and TLA-ts)

`gdp-wired/tla` exports rules, charts, and machines to TLA+ (`toTla`) and integrates optionally with two zero-JVM
finite model checkers. Keep the boundary strict:

| Tool | Use it for | Never use it for |
|---|---|---|
| **gdp-wired** | Unbounded symbolic proofs of stateful rules (all inputs, all trace lengths, kernel + Lean 4 checked). | Arbitrary imperative JS glue or unstated deep induction (hand off to Lean). |
| **Everystate** (`checkWithEverystate`, `falsify*`, `findLasso*`, `conform*`, `sampleStates*`) | Fast synchronous in-prover falsification, liveness/loop lasso seeding, browser/Web Worker WASM checks, and production JSONL trace conformance. | Treating a finite `status: 'ok'` as an unbounded proof. |
| **TLA-ts** (`checkWithTlaTs`, `replayTlaTsTrace`, or standalone `npx tla`) | Zero-JVM SANY-strict / multi-worker Node TLC cross-checking of `toTla` specs, verified counterexample replay, or bounded interleaving checks on surrounding JS/TS orchestration outside `gdp-wired`'s fragment. | Supplying proof evidence to `gdp-wired`'s kernel, mirroring `everystate`'s synchronous in-prover hooks, or acting as a `gdp-wired` TypeScript reader. |

Always verify finite counterexamples with `replayEverystateTrace` or `replayTlaTsTrace` (and `recordInputs: true`) before
passing them to `minimizeRun` or `runToEvents`.

## Pair with coding and Lean agents

- **Inner loop (`gdp-wired-agent-consult` / `proveRule`):** consult gdp-wired first for budgets, caps, quotas, workflows,
  ledgers, and policies—it verifies or falsifies in milliseconds with zero tokens and produces real counterexample traces.
- **Escalation at the wall:** only when a claim genuinely crosses the wall below should an agent drop into Lean 4, and
  always behind a statement-pinned, `pp.fullNames` axiom-audited check (`leanchecker --fresh`).

## Hand off to Lean or Bend

- Induction the prover would have to invent (a recursive structure whose proof needs an unstated lemma). A
  recurrence on one natural whose lemma you can state stays here: `recur` proves the lemma by induction.
- Products of unknowns beyond what products of facts and sums of squares give (the prover tries both, as Lean's
  `nlinarith`; a map's cell may be a factor). Integer arithmetic with induction or products is undecidable; no
  automatic prover closes all of it.
- Nonlinear reals (products of unknowns, roots, a polynomial's sign) and transcendental functions (exp, log, sin):
  real closed fields are decidable, but not by linear certificates, and with exp or sin it isn't decidable at all.
  Linear laws over the rationals stay here (`ratRule`, `gdp-wired/rationals`): decimals, fractions, rates, exactly.
- Claims about a recursive structure that need a lemma nobody stated (or encoded as a number a Lean
  function decodes). Records and variants stay here, as values, in maps and in lists (`record`, `variant`, `.maps`,
  `.items`), and so do lists a request carries with folds over them (`.carriesList`), folds over a tree given as a
  value (`fold`, `proveFold`, any number of children with `.children`), and trees and lists of lists in a rule's state
  as tables of nodes (`.nodes`).
- Shipping an arbitrary algorithm as its proved source: Bend compiles the proved program itself; gdp-wired ships the
  rule as JavaScript.

Each "does not" has a route: a ghost (sums across a map's keys), a bound with
skips (spec steps that vary), an encoding (strings, datatypes as numbers), or
Lean itself ([Lean handoff](lean-handoff.md)).

## Trust

The kernel (`kernel/kernel.ts`, `core/check.ts`) is the only trusted code; the
prover, builders, runtimes and GPU searches are untrusted and checked against it.
The kernel's Lean twin is proven sound with the standard axioms only.
