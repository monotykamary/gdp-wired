# Symbolic proof and finite model checking

[The runner](run.ts) builds one gdp-wired rule and one law per case. It calls
`proveRule` on the rule and gives both finite checkers the same exported TLA+
module and configuration. This isolates the verification engines. The TLA-ts
TypeScript reader and its separate TLAPM proof workflow are outside this comparison.

## Run locally

From the repository root with Bun and npm installed, run

```sh
bun install --frozen-lockfile
dir=$(mktemp -d)
npm install --prefix "$dir" --ignore-scripts tla@0.0.22
TLA_PACKAGE="$dir/node_modules/tla/dist/index.js" bun compare/tla/run.ts
```

Each child has 30 seconds. A backend error, unexpected verdict or difference in
completed state counts fails the run. For one case, append its ID and one of
`proof`, `everystate` or `tla`. Avoid running the trillion-state case directly
with a finite backend. The batch skips both enumerations by design.

## One recorded run

[Raw JSON Lines](results.jsonl) from a Linux supercomputer job with Bun 1.4.3,
Everystate 0.4.13 and tla 0.0.22. Each cell gives a verdict and elapsed
milliseconds for a fresh child process, including startup and imports. This is
a single observation per pair. Use repeated runs on dedicated hardware for
performance decisions. The raw data also includes the in-process timer, peak
process RSS in KiB, model bounds and discovered helpers. The in-process timer
excludes fixture construction and includes lazy checker imports. All cases
have zero hand-written supporting invariants. Successful symbolic proofs were
kernel checked. No Lean replay was performed for this benchmark.

| Case | gdp-wired | Everystate | TLA-ts | Finite model |
| --- | --- | --- | --- | --- |
| counter10 | proven 144 | exhaustive 124 | exhaustive 198 | Saturates at 9 |
| counter1T | proven 119 | skipped | skipped | Saturates at 999,999,999,999 |
| budget | proven 119 | exhaustive 116 | exhaustive 176 | Budget 5, cap 10, costs 0–20 |
| miss | refuted 72 | exhaustive 118 | exhaustive 166 | Cap removed, costs 0–3 |
| uncapped | refuted 81 | refuted 96 | refuted 172 | Same bug, costs 0–20 |
| queue | proven 120 | exhaustive 111 | exhaustive 153 | Two producers and one consumer, occupancy 0–8 |
| mutex | proven 142 | exhaustive 95 | exhaustive 160 | Two clients, atomic entry and exit |
| mutexBroken | refuted 84 | refuted 102 | refuted 161 | Second client bypasses guard |
| ring | proven 149 | exhaustive 90 | exhaustive 156 | Three sites, atomic token transfer |
| ledger | proven 1614 | exhaustive 93 | exhaustive 165 | Three accounts, total at most 6 |
| pipeline | proven 257 | exhaustive 92 | exhaustive 157 | Four stages, inputs 0–4 |
| largeInput | refuted 140 | refuted 87 | refuted 157 | Explicit inputs 0, 1 and 1,000,000 |

**What to look for**

- In `miss` and `uncapped`, the symbolic law ranges over all natural budgets,
  caps and costs. The finite models fix budget 5 and cap 10. The narrow model
  passes even though a single cost of 16 would violate the law. Widening the
  domain exposes the violation. Neither finite success claims anything outside
  its configured model.
- For `ledger`, the finite runs visit 84 states. The symbolic prover discovers
  `a + b + c <= total` and proves `a <= total` for arbitrary deposits and moves.
  The four-stage pipeline uses induction of depth four without helper annotations.
- The queue checks occupancy only. The ring assumes atomic delivery. These
  examples do not establish FIFO order, network fault tolerance or liveness.

## Optional checker in application tests

Install `tla` in your test project and supply its checker explicitly.
The library has no runtime dependency on it. For a budget rule like the one
in [the example](../../examples/budget.ts), use

```ts
import {check} from 'tla'
import {checkWithTlaTs, replayTlaTsTrace} from 'gdp-wired/tla'

const {emitted, result, exhaustive} = await checkWithTlaTs(budget, check, {
  params: {b: 5, m: 2}, inputs: {c: 4}, laws: [bounded], recordInputs: true,
})
if (!exhaustive) {
  const replayed = replayTlaTsTrace(budget, emitted, result)
  console.error(result.status, replayed.verified ? replayed.requests : result.violation, emitted.cfg)
}
```

`exhaustive` requires success and an empty queue for the emitted model.
The result preserves backend diagnostics. Pass `onPrint` or `tlaOptions` to
forward output handlers or TLC flags (`workers`, `maxSetSize`, etc.).
Exceptions propagate, and overlapping calls to `checkWithTlaTs` are serialized
automatically per process. `replayTlaTsTrace` independently replays any
counterexample on `gdp-wired`'s own interpreter before you minimize or convert
it into regression tests. The adapter never supplies evidence to the proof
kernel; choose finite domains and state constraints that terminate exploration.

Run `TLA_PACKAGE="$dir/node_modules/tla/dist/index.js" bun compare/tla/run.ts --parity`
to also check SANY/TLC state-count parity across maps, `recur`, and `symmetryView`.

### Boundary with Everystate and TypeScript extraction

- **Everystate** owns `gdp-wired`'s synchronous in-prover hooks (`falsify*`, `findLasso*`,
  `sampleStates*`, `vetCandidates*`), browser WASM pairing, and JSONL trace `conform`.
- **TLA-ts** owns zero-JVM SANY-strict / multi-worker Node checking of `toTla` specs
  (and standalone `npx tla` checks of surrounding JS/TS interleavings outside `gdp-wired`'s
  fragment). Its TypeScript compiler lowers to an operational `ESRuntime` VM for concrete
  BFS rather than symbolic `Model` extraction, so it is a finite checker and SANY oracle,
  not a `gdp-wired` TypeScript reader foundation.
