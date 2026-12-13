# Polyregular equivalence validation

**The binary square has a certified interpretation.** On a word of length n it emits n copies of that word. For example, [0,1] becomes [0,1,0,1]. The construction applies to all finite binary words, including the empty word. No production code depends on this experiment.

## Compare TypeScript functions

The [source API](typescript.ts) accepts named functions in different files or in one file. The [example](copy-example.ts) puts negation after copying in `a` and before copying in `b`.

```ts
import {proveEquivalent, checkEquivalent} from './typescript.ts'

const source = new URL('./copy-example.ts', import.meta.url)
const left = {source, entry: 'a'}
const right = {source, entry: 'b'}
const result = proveEquivalent(left, right)
if (result.kind === 'unsupported') throw new Error(result.reason)
const checked = checkEquivalent(left, right, JSON.stringify(result))
if (!checked) throw new Error('replay failed')
console.log(checked.kind, checked.translation) // equivalent unchecked
```

Use a path, file URL or `{code, file}` for each source. The research entry point imports gdp-wired's [TypeScript reader](../../core/extract-read.ts). The [extractor](extract.ts) parses the file without executing it. It accepts plain named function declarations and top-level `const` arrows, with optional exports. Use one `boolean[]` or `readonly boolean[]` parameter, a single expression or return statement, and a chain containing exactly one supported `flatMap`.

* `xs.flatMap(() => xs)` copies the input. After a transformation, return the third callback argument instead, as in `xs.map(x => !x).flatMap((_, i, ys) => ys)`. Returning the outer `xs` here would discard the map. The extractor refuses that case.
* `xs.flatMap(() => xs.toReversed()).toReversed()` is the reverse-copy base. The same pattern works with the third callback argument.
* Before and after copying, use `toReversed()` and `map` with the element, its negation, or a Boolean literal. The extractor refuses mutations, index-dependent decisions, arbitrary callbacks, imports, top-level effects and unsupported syntax.

### What the certificate covers

The certificate identifies each function by its name and the SHA-256 of the entire source text. Even a comment edit requires regeneration. Checking reads the requested functions again, compares both extracted plans and verifies the embedded pipeline certificate. A disagreement carries `proof.input`, `proof.leftOutput` and `proof.rightOutput`.

[Lowering.lean](Lowering.lean) proves that all supported operations commute with the copying step. The generated `sourceResult` states the equality or concrete disagreement in the **original operation order**. Lean checks the plan semantics and the reduction to the three probes. The TypeScript AST reader remains outside Lean, so the certificate records `translation: "unchecked"`. Use well-typed TypeScript and ordinary dense Boolean arrays with standard array methods. The model compares returned elements and order on successful runs. It excludes sparse arrays, proxies, overridden methods, allocation limits and exceptions.

### Source CLI

Inside a Node 24.22.1 job with dependencies installed, run the following from `research/polyregular`. The compiler flag supports TypeScript parameter properties in the shared reader.

```sh
node=/opt/node/bin/node
left=copy-example.ts#a
right=copy-example.ts#b
"$node" --experimental-transform-types source-cli.ts prove "$left" "$right" > proof.json
"$node" --experimental-transform-types source-cli.ts check "$left" "$right" proof.json
"$node" --experimental-transform-types source-cli.ts lean "$left" "$right" proof.json > Same.lean
export LEAN_PATH=. ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0
for m in Square Pipeline Lowering Same; do lean -o "$m.olean" "$m.lean" || exit 1; done
leanchecker --fresh Same
```

The [source job](source.sh) exercises both CLI verdicts, compiles four emitted theorems and checks their proofs. [Source tests](source-tests.ts) run only the checked-in example functions, compare their actual results with extracted programs and replay witnesses. They also check source edits, tampered certificates and unsupported functions.

## JSON pipeline API

The research CLI compares two JSON programs over Boolean lists. Each program starts with `square` or `reverseCopy`, then applies zero or more operations from left to right. The first base repeats the input once for each letter. The second repeats its reversal, then reverses the entire result.

| Operation | Effect |
| --- | --- |
| `id` | Keep every bit |
| `not` | Flip each bit |
| `zero`, `one` | Set all bits to false or true |
| `reverse` | Reverse the whole output |

For example, `["square","not","reverse"]` and `["reverseCopy","reverse","not"]` agree on all inputs. Removing the final reversal from `["square","reverse"]` changes its output on `[false,true]` from `[true,false,true,false]` to `[false,true,false,true]`. Both programs still agree on each singleton input.

### Certificates and replay

[prove.ts](prove.ts) records the images of the two letters and a reversal flag in a single pass. [verify.ts](verify.ts) independently reruns the [literal interpreter](language.ts) on the expected programs. It requires an exact match on the two program arrays, certificate version, verdict and output data. An equality certificate contains the three common outputs in probe order. An inequality certificate contains one distinguishing input and both outputs. Unsupported programs get no certificate.

[Pipeline.lean](Pipeline.lean) proves that every supported program reduces to a pointwise map and an optional reversal of the square. The probes `[false]` and `[true]` determine the map. If the map is nonconstant, `[false,true]` detects order. For a constant map both orders coincide. Therefore equality on the three probes implies equality on **all** finite words. This proof uses [Square.lean](Square.lean) and Lean core alone. It avoids the general enumeration bound.

The following commands illustrate the CLI inside a Node 24.22.1 job. `prove` writes JSON, `check` prints a validated verdict, and `lean` emits a Lean theorem after checking the JSON.

```sh
cd research/polyregular
left='["square","not","reverse"]'
right='["reverseCopy","reverse","not"]'
/opt/node/bin/node cli.ts prove "$left" "$right" > proof.json
/opt/node/bin/node cli.ts check "$left" "$right" proof.json
/opt/node/bin/node cli.ts lean "$left" "$right" proof.json > Agree.lean
export LEAN_PATH=. ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0
lean -o Square.olean Square.lean
lean -o Pipeline.olean Pipeline.lean
lean -o Agree.olean Agree.lean
leanchecker --fresh Agree
```

Both checked verdicts exit successfully. Rejected certificates exit 1. Invalid arguments or an unsupported `prove` request exit 2. The emitted theorem states universal equality or a concrete inequality. Lean checks the rendered program pair, so compare those literals with the intended request when auditing the translation. The TypeScript parser and emitter are outside the Lean proof. This lower-level interface accepts JSON arrays directly. The source API above handles extraction separately.

## Upstream interpretation

1. [Grid.lean](Grid.lean) and [SquareView.lean](SquareView.lean) show that every live position after the origin has one row and column. In a word of length n the pair (i,j) has rank i × n + j + 1 and emits letter j. The view spells the list transformation in [CertifiedSquare.lean](CertifiedSquare.lean).
2. [FiniteReader.lean](FiniteReader.lean) packs a finite state into a bounded natural. [Axis.lean](Axis.lean) proves the update for two marks on one axis. [SquareQueries.lean](SquareQueries.lean) proves `Bridge.marked` for every splitting into blocks and every upstream query. This includes coincident marks, invalid slots, empty blocks, and predecessor queries against rank zero.
3. [CertifiedSquare.lean](CertifiedSquare.lean) supplies `Bridge.cert` and the strict tag bound 2. `Bridge.cutoff` specializes upstream's short-witness theorem against **any** certified binary interpretation with a common tag bound. `Bridge.decideAgainst` instantiates its decision procedure. The reverse-copy example reuses the independently proved list equality to transport the certificate. It checks the interface without discovering that equality by search.
4. [Relabel.lean](Relabel.lean) proves that applying any Boolean function to each output letter preserves certification. Negating each bit disagrees on [false]. `boundedDisagreement` proves that the upstream finite check must fail for this variant without expanding the bound.

## A smaller executable decision procedure

For two copies of the square followed by respective letter maps f and g, compare f and g on false and true. These are exactly the outputs on the two singleton inputs. If both agree then the functions are equal, so every output agrees. Otherwise the mismatching singleton is a witness. `sameLabels_spec` proves both directions for the executable `sameLabels`. The examples accept double negation versus identity and reject single negation versus identity. This shortcut relies on the shared square structure.

## Evidence

* Batch `20261213-200706-g2eamy` passed strict TypeScript checks, verified six fixture functions on all 127 Boolean words through length six and checked all 36 ordered pairs. The tests rejected 27 unsupported sources and a missing entry. Fresh kernel replay passed for `Lowering` and four generated proofs. Deleting the pre-copy negation from the statement while keeping the original pipeline proof caused Lean to reject the altered theorem.

* Batch `20261213-195553-qyrwvp` passed strict TypeScript checks and compared all 3,844 ordered pairs of 62 pipelines against literal execution on 63 words. The checker accepted 836 equalities and 3,008 disagreements. All 16 [adversarial cases](attacks.json) passed. Fresh Lean replay passed for the completeness theorem and four emitted proofs. Lean rejected the altered singleton witness. The finite sample tests the implementation. The all-length guarantee comes from `Pipeline.complete`.

* Batch `20261213-194417-x12vzp` completed the clean build and fresh kernel replay in 369 seconds. Lean 4.34.0 rebuilt all 63 upstream modules and checked all eight local modules with warnings treated as errors locally. Every reported axiom list was a subset of `propext`, `Classical.choice` and `Quot.sound`.

* Batch `20261213-192515-e75gmr` rebuilt all 63 modules of [polyregular-lean at 98ce848](https://github.com/VictorTaelin/polyregular-lean/blob/98ce848503b3b3ff7bdedc6eb031255165e49cb6/General.lean#L14-L50) with Lean 4.34.0. `leanchecker --fresh General` exited successfully. Both `short_witness` and `polyregular_all` reported only `propext`, `Classical.choice` and `Quot.sound`. Two deprecation warnings came from Blocks.lean.
* Batch `20261213-192920-184g09` checked [Square.lean](Square.lean). For every list over any type, copying the list once per element equals copying its reversal once per element and reversing the result. This direct induction uses only `propext`. It establishes a reference result independently of the upstream theorem.
* [square.mjs](square.mjs) compared a reader using numbered marks against explicit row-major ranks. All 143,658 queries agreed across 351 three-block splits of all binary words of lengths 0 through 4, including empty blocks and selected malformed slots. Dropping coincident marks caused 1,254 failed membership checks.
* [compare.mjs](compare.mjs) passed both outputs through the current gdp-wired sequence equality operator for all 31 words. The interpreter and compiled rule both detected the missing final reversal on [1, 0]. GDP only compared the supplied outputs. The transformations ran outside the rule.

## Limits

The [bound](https://github.com/VictorTaelin/polyregular-lean/blob/98ce848503b3b3ff7bdedc6eb031255165e49cb6/Cover.lean#L63-L69) already exceeds 2^1,329,416 for a binary alphabet and two dimension-two readers. Even substituting just one state per reader as a lower bound gives cells = 24, colors = 4 and limit = (1 + 576 + 576² + 1) × 4 = 1,329,416. The cost includes the sum of powers of two through that exponent. This is a lower bound on the published cutoff, not on the shortest real counterexample.

The general reader uses classical choice to decode packed states. The full decision procedure is a Lean construction, with no practical execution claim. The [audit](audit.md) records the conventions and an additional fixture with a nonempty output on empty input. The proof above covers the ordinary square only. It does not verify the JavaScript reader, translate arbitrary source code or establish completeness for general stateful rules.

## Reproduce from the repo root

Use fresh output directories for each run. The upstream job downloads a checksum-pinned archive and uses its build script. Each job saves its log in the batch outputs.

```sh
export SUPERCOMPUTER_CONTROLLER=1 SUPERCOMPUTER_NO_BUILD=1
supercomputer run --jobs research/polyregular/source.json --out "$PWD/runs/polyregular-source"
supercomputer run --jobs research/polyregular/pipeline.json --out "$PWD/runs/polyregular-pipeline"
supercomputer run --jobs research/polyregular/bridge.json --out "$PWD/runs/polyregular-bridge"
# Optional upstream-only run
supercomputer run --jobs research/polyregular/jobs.json --out "$PWD/runs/polyregular-replay"
supercomputer run --jobs research/polyregular/example.json --out "$PWD/runs/polyregular-example"
```
