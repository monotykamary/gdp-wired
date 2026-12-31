# Verified Heuristic Learning (`examples/verified-hl/`)

Closed-loop **Counterexample-Guided Heuristic Learning (CEGHL)** where `gdp-wired` acts as a
millisecond safety & invariant oracle for synthesizing a tiny, zero-NN, kernel-proven thermal and
concurrency interlock controller, shipped behind a fail-closed `PolicyShield`.

## How the Loop Works

1. **Zero-solver-trust oracle (`oracle.ts` / `oracle-cli.ts`):**
   - Builds an exact `gdp-wired` `Rule` from a candidate `ControllerPolicy` (6 small scalar/boolean
     interlock parameters — zero neural network weights).
   - Verifies `withinCapacity`, `noThermalRunaway`, `requestConservation`, and the step law
     `admitRespectsInterlock` through `kernel/kernel.ts`.
   - When unproven, runs `search` + `minimizeRunDetailed` and replays the 1-minimal counterexample
     through `interpret` + `evalC`, returning structured pre/post state diagnostics in milliseconds.
2. **Closed-loop repair & verified optimization (`synth.ts`, `synth.py`, and Rust `examples/verified_hl.rs`):**
   - Starts from an aggressive unsafe heuristic (no capacity guard, underestimated heat slope `1` vs
     true `3`, silent shedding drops).
   - Inspects each minimized counterexample trace to surgically patch the exact failing interlock.
   - Once kernel-proven, relaxes conservative margins to maximize workload throughput while rejecting
     any unsafe relaxation probe.
3. **Fail-closed runtime deployment:**
   - Wraps the proven zero-NN policy in `createShield` (`core/shield.ts`), verifies `redTeam` finds
     0 attacks, and emits a `gdp-wired/trace`-compatible JSONL audit trail.

## Run

```sh
bun examples/verified-hl/synth.ts
python3 examples/verified-hl/synth.py
bun test examples/verified-hl/verified-hl.test.ts
cd rust && cargo run -p gdp-wired --example verified_hl
```
