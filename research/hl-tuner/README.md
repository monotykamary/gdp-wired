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

## Verified Results (`reflex-v2-champion`)

- **Frozen splits SHA-256:** `1b5e51344985b2ecc53c763a52eebb8d9ed40a2808fcc93e5f6dd6e41c29d97c` (`24 fit / 24 dev / 24 heldout`)
- **Baseline policy SHA-256:** `fc3d1def353226b02f461866b77ce96e8997d5030f9e044ba9cd9c832e953065` (`baseline-0`, `enabled: false`)
- **Compiled champion SHA-256 (TS & Rust 1:1 parity):** `bde05878c66277801e0390e3d0efdf380e1a1fd8f5e3ab2633497352357c303f` (`champion.json`, 1,171 bytes canonical JSON; Sessions 7–9 dev tournament over `reflex-v1-champion` `c599ea5e...`)

| Split | Policy | Proven | Refused (sound) | FP | Common Proven `work.n` Ratio | Geom-Mean `work.n` Ratio | Total `work.n` | Total `fullWork` | Gained / Lost | Receipt |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `dev` | `baseline-0` | 15 / 21 | 3 / 3 | 0 | `1.0000` | `1.0000` | 4,439,199 | 8,455,345 | — | `receipts/dev-baseline.json` |
| `dev` | `reflex-v2-champion` | **16 / 21** | 3 / 3 | 0 | **`0.9445` (-5.55%)** | **`0.9626` (-3.74%)** | 5,500,466 | 8,988,572 | **+1 (`duoai/distributed_lock`) / 0** | `receipts/dev-champion.json` |
| `heldout` (frozen, 1x) | `baseline-0` | 8 / 21 | 3 / 3 | 0 | `1.0000` | `1.0000` | 5,079,892 | 5,834,977 | — | `receipts/heldout-baseline.json` |
| `heldout` (frozen, 1x) | `reflex-v2-champion` | **8 / 21** | 3 / 3 | 0 | **`0.9775` (-2.25%)** | **`0.9559` (-4.41%)** | 6,461,720 | 5,903,247 | **0 / 0** | `receipts/heldout-champion.json` |

Key verified improvements (zero protocol-specific heuristics, `kernel/kernel.ts` untouched, 0 false positives):
- **`dev`:** unlocks `duoai/distributed_lock` (20 discovered lemmas), `chc/loop2` `-20.0%`, `realworld/gitea-reviews` `-11.7%`, with `-5.55%` common work reduction (vs `-0.93%` for `reflex-v1-champion`).
- **Frozen `heldout` (evaluated once):** `termcomp/AProVEMath` `-33.2%`, geom-mean work ratio `0.9559` (`-4.41%`), `0` lost proofs, `0` false positives.
- **60 s Protocol Autoproving (zero handwritten invariants):**
  - **IC3Syn sample (8 / 8 proven, 8 / 8 broken refuted):** `learning_switch_i4` (**PROVEN** in 58.6 s, 26 laws, broken refuted 8.8 s; previously unknown), `learning_switch` (**PROVEN** in 49.3 s, 13 laws, broken refuted 13.0 s; previously unknown), `consensus_wo_decide` (24.1 s), `sharded_kv` (11.2 s), `two_phase_commit` (18.7 s), `firewall` (10.5 s), `toy_consensus_epr` (2.3 s), `simple_decentralized_lock` (2.6 s).
  - **DuoAI 10 (7 / 10 proven, 10 / 10 broken refuted):** `lock_server_sync` 18.9 s → 11.7 s (`-38%`), `lock_server_async` 43.5 s → 36.4 s (`-16%`), `decentralized_lock` 24.8 s → 13.2 s (`-47%`), `distributed_lock` 57.5 s → 36.1 s (`-37%`), `two_phase_commit` 22.5 s → 14.2 s (`-37%`), `toy_consensus_forall` 19.5 s → 11.5 s (`-41%`), `ticket_lock` 28.1 s.
