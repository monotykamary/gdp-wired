# Reproducible HL Solver-Tournament Harness (`research/hl-tuner/`)

Inspired by Jiayi Weng's *Beating Neural Nets with Code* (Heuristic Learning, Appendix A.3 / A.5),
this directory implements a zero-leakage, SHA-256 lineage-tracked tournament harness for distilling
and selecting static, zero-token `ProofReflexTable` priorities (`core/proof-reflex.ts` and
`rust/crates/gdp-wired-discover/src/proof_reflex.rs`).

## Discipline (Appendix A.3 / A.5)

1. **Three strictly disjoint stratified splits (`splits.ts`, 72 tasks total — 24 per split):**
   - `fit`: proof-trace feature extraction (`extract-traces.ts`) and initial empirical-Bayes distillation **only**.
   - `dev`: multi-session tournament ranking and champion promotion **only**.
   - `heldout`: **frozen** final unbiased evaluation run once after selection is finalized.
   Every split covers all 5 benchmark corpora (**DuoAI**, **IC3Syn**, **CHC-COMP**, **TermComp**,
   and the **real-world corpus**) and includes negative/broken soundness-gate tasks.
2. **Zero-solver-trust & counted work:**
   - Every policy is strictly untrusted; only `proven && checked` proofs accepted by `kernel/kernel.ts`
     count, and any false positive on a `refused` task immediately disqualifies the candidate.
   - Ranking uses counted solver work (`work.n`) and proven count, never wall-clock speed.
3. **Standalone verifier (`verify.ts`) & SHA-256 lineage (`lineage.csv`):**
   - `verify.ts` is completely decoupled from extraction/mutation code and pins both `splitsSha256`
     and `policySha256` (FIPS 180-4 SHA-256 over canonical policy JSON) in every receipt.

## Running on `supercomputer`

```sh
# 1. Extract proof traces strictly on `fit` and distill Session-1 candidates
bun research/hl-tuner/extract-traces.ts --split fit --out-dir runs/hl-tuner/s1

# 2. Emit parallel supercomputer jobs for `dev` evaluation (including baseline)
bun research/hl-tuner/tournament.ts emit-jobs \
  --split dev --include-baseline \
  --candidates-dir runs/hl-tuner/s1/candidates \
  --out-jobs runs/hl-tuner/s1-dev-jobs.json

supercomputer run --jobs runs/hl-tuner/s1-dev-jobs.json --out runs/hl-tuner/s1-dev-out

# 3. Ingest receipts into SHA-256 tracked lineage.csv
bun research/hl-tuner/tournament.ts ingest \
  --session s1 --generation 1 \
  --results-dir runs/hl-tuner/s1-dev-out \
  --baseline runs/hl-tuner/s1-dev-out/baseline-dev.files/receipt.json \
  --lineage research/hl-tuner/lineage.csv

# 4. Propose Session-2 mutations from the dev champion, re-run on `dev`, then run frozen `heldout` ONCE.
```

## Verified Results (`reflex-v1-champion`)

- **Frozen splits SHA-256:** `1b5e51344985b2ecc53c763a52eebb8d9ed40a2808fcc93e5f6dd6e41c29d97c` (`24 fit / 24 dev / 24 heldout`)
- **Baseline policy SHA-256:** `fc3d1def353226b02f461866b77ce96e8997d5030f9e044ba9cd9c832e953065` (`baseline-0`, `enabled: false`)
- **Compiled champion SHA-256 (TS & Rust 1:1 parity):** `c599ea5e352f19a6f13617c548328512e058334ed528bd546846b926199feb2b` (`champion.json`, 974 bytes canonical JSON)

| Split | Policy | Proven | Refused (sound) | FP | Common Proven `work.n` Ratio | Geom-Mean `work.n` Ratio | Total `work.n` | Total `fullWork` | Gained / Lost | Receipt |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `dev` | `baseline-0` | 15 / 21 | 3 / 3 | 0 | `1.0000` | `1.0000` | 4,563,278 | 8,552,440 | — | `receipts/dev-baseline.json` |
| `dev` | `reflex-v1-champion` | **16 / 21** | 3 / 3 | 0 | **`0.9907` (-0.93%)** | **`0.9844` (-1.56%)** | 5,761,709 | 9,422,406 | **+1 (`duoai/distributed_lock`) / 0** | `receipts/dev-champion.json` |
| `heldout` (frozen, 1x) | `baseline-0` | 8 / 21 | 3 / 3 | 0 | `1.0000` | `1.0000` | 6,650,216 | 8,054,635 | — | `receipts/heldout-baseline.json` |
| `heldout` (frozen, 1x) | `reflex-v1-champion` | **8 / 21** | 3 / 3 | 0 | **`0.9668` (-3.32%)** | **`0.9701` (-2.99%)** | **4,055,355 (-39.0%)** | **5,870,874 (-27.1%)** | **0 / 0** | `receipts/heldout-champion.json` |

Key verified task-level `work.n` improvements:
- **`dev`:** unlocks `duoai/distributed_lock` (baseline exhausted budget → champion kernel-proven with 20 discovered lemmas), `chc/loop2` `0.800x` (-20.0%), `realworld/medusa-reservations` `0.966x`, `realworld/gitea-reviews` `0.998x`.
- **Frozen `heldout`:** `termcomp/AProVEMath` `0.761x` (-23.9%), `realworld/tigerbeetle-transfers` `0.388x` (-61.2%), `realworld/oz-Governor` `0.821x` (-17.9%), `duoai/ring_leader_election` `0.960x`, with **0 lost proofs** and **0 false positives**.
