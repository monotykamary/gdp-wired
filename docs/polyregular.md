# Comparing Boolean array transformations

The experimental `gdp-wired/polyregular` entry point reads two TypeScript functions and checks whether their extracted operations return the same sequence on every finite Boolean list. It requires Node and the optional TypeScript peer.

```sh
npm install -D gdp-wired typescript
```

Save these functions in `copy.ts`.

```ts
export function a(xs: boolean[]) {
  return xs.flatMap(() => xs).map(x => !x)
}
export function b(xs: boolean[]) {
  return xs.map(x => !x).flatMap((_, i, ys) => ys)
}
```

The first function flips each bit after copying. The second flips the input first. Both return the same sequence.

```ts
import {proveEquivalent, checkEquivalent} from 'gdp-wired/polyregular'

const left = {source: './copy.ts', entry: 'a'}
const right = {source: './copy.ts', entry: 'b'}
const result = proveEquivalent(left, right)
if (result.kind === 'unsupported') throw new Error(result.reason)
const replay = checkEquivalent(left, right, JSON.stringify(result))
if (!replay) throw new Error('Certificate rejected')
console.log(replay.kind, replay.translation) // equivalent unchecked
if (replay.proof.kind === 'different') console.log(replay.proof.input)
```

Each source can be a file path, a file URL or an object with `code` and an optional `file`. The checker re-reads the named entries and compares the SHA-256 of each complete source text. A comment edit requires a new certificate. The reader parses code without executing it.

## Supported functions

Use plain named functions or top-level constant arrows with one `boolean[]` or `readonly boolean[]` input and one return expression. Keep the module free of imports and top-level effects. The chain needs exactly one copying step.

- `xs.flatMap(() => xs)` repeats the input once per element. After a transformation, return the current array through the third callback parameter, as in `b`.
- `xs.flatMap(() => xs.toReversed()).toReversed()` reverses each copy and then the whole result.
- Before or after copying, use `toReversed()` or `map` with an arrow returning the element, its negation, `true` or `false`.

The reader refuses unsupported operations, including mutation and index-dependent decisions. It assumes well-typed code, ordinary dense Boolean arrays, standard methods and successful execution. It compares element order and values. It excludes sparse arrays, proxies, exceptions and allocation limits.

**The TypeScript translation is unchecked.** Lean verifies the extracted operations, including their ordering. Inspect the recorded plans against the code before relying on them. The check on singleton inputs determines both output labels. A third input, `[false,true]`, distinguishes opposite output orders whenever the labels differ. If the labels are equal, order has no effect. This argument applies only to the supported language.

## CLI and Lean replay

```sh
npx gdp-wired-polyregular prove copy.ts#a copy.ts#b > proof.json
npx gdp-wired-polyregular check copy.ts#a copy.ts#b proof.json
npx gdp-wired-polyregular lean copy.ts#a copy.ts#b proof.json > Result.lean
```

Both `equivalent` and `different` are successful verdicts. Inspect the verdict for CI assertions. An unsupported prove request exits 2. A rejected certificate exits 1. The two CLI commands that read a certificate require the same source pair and entry names.

For independent replay, use Lean 4.34.0 and a fresh directory. The three library modules ship beside the package entry point. No upstream download is required.

```sh
work=$(mktemp -d)
lib=$(node --input-type=module -e "import {fileURLToPath} from 'node:url'; console.log(fileURLToPath(new URL('.', import.meta.resolve('gdp-wired/polyregular'))))")
cp "$lib/Square.lean" "$lib/Pipeline.lean" "$lib/Lowering.lean" Result.lean "$work/"
cd "$work"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0 LEAN_PATH=.
for m in Square Pipeline Lowering Result; do lean -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done
leanchecker --fresh Result
```
