import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import * as fixture from './copy-example.ts'
import {lower} from './extract.ts'
import {run} from './language.ts'
import {proveEquivalent, checkEquivalent, emitEquivalentLean, extractProgram, type Target} from './typescript.ts'

const file = new URL('./copy-example.ts',import.meta.url)
const named = (entry: string): Target => ({source:file,entry})
const inline = (code: string): Target => ({source:{code,file:'test.ts'},entry:'f'})
const a = named('a'), b = named('b')
const same = proveEquivalent(a,b)
assert.equal(same.kind,'equivalent')
assert.deepEqual(same.left.before,[])
assert.deepEqual(same.right.before,['not'])
assert.deepEqual(same.right.after,[])
assert.equal(same.translation,'unchecked')
const json = JSON.stringify(same)
assert.deepEqual(checkEquivalent(a,b,json),same)
assert.equal(checkEquivalent(b,a,json),undefined)
assert.equal(checkEquivalent(a,named('paired'),json),undefined)
assert.equal(checkEquivalent(a,b,'{'),undefined)
const edited = {source:{code:readFileSync(file,'utf8') + '\n// edit'},entry:'a'}
assert.equal(checkEquivalent(edited,b,json),undefined)
for (const altered of [
  {...same,translation:'verified'}, {...same,kind:'different'},
  {...same,right:same.left}, {...same,left:{...same.left,sha256:'unbound'}},
  {...same,proof:{...same.proof,outputs:[]}}, {...same,unexpected:true},
]) {
  assert.equal(checkEquivalent(a,b,JSON.stringify(altered)),undefined)
  assert.throws(() => emitEquivalentLean(a,b,JSON.stringify(altered)))
}

// Only this checked-in fixture is executed. Never import an extraction target.
const words: boolean[][] = []
for (let n=0; n<=6; n++) for (let bits=0; bits<2**n; bits++) {
  words.push(Array.from({length:n},(_,i) => Boolean((bits>>i)&1)))
}
const entries = Object.entries(fixture)
for (const [name,fn] of entries) {
  const program = lower(extractProgram(named(name)))
  for (const w of words) assert.deepEqual(run(program,w),fn([...w]))
  for (const [other,g] of entries) {
    const left = named(name), right = named(other)
    const proof = proveEquivalent(left,right)
    assert.notEqual(proof.kind,'unsupported')
    const checked = checkEquivalent(left,right,JSON.stringify(proof))
    assert.ok(checked)
    if (checked.proof.kind === 'different') {
      const {input,leftOutput,rightOutput} = checked.proof
      assert.deepEqual(fn([...input]),leftOutput)
      assert.deepEqual(g([...input]),rightOutput)
      assert.notDeepEqual(leftOutput,rightOutput)
    } else {
      for (const w of words) assert.deepEqual(fn([...w]),g([...w]))
    }
  }
}
console.log({functions:entries.length, words:words.length, comparisons:entries.length**2})

const cases = [
  'xs.map(x => !x).flatMap(() => xs)', // returns the original, unmapped array
  'xs.flatMap(xs => xs)',               // returns an element, not the receiver
  'xs.flatMap((_, xs) => xs)',
  'xs.flatMap((a,a,b) => b)',
  'xs.flatMap((...args) => args)',
  'xs.flatMap((x = sideEffect()) => xs)',
  'xs.flatMap(async () => xs)',
  'xs.flatMap(() => xs, sideEffect())',
  'xs.flatMap(() => xs.reverse())',
  'xs.flatMap(() => xs.toReversed())',
  'xs.flatMap(() => xs).reverse()',
  'xs.flatMap(() => xs).map((x,i) => i === 0)',
  'xs.flatMap(() => xs).map(x => !xs)',
  'xs.flatMap(() => xs).map(x => { xs.pop(); return x })',
  'xs.flatMap(() => xs).filter(x => x)',
  'xs.flatMap(() => xs).flatMap(() => xs)',
  'xs?.flatMap(() => xs)',
  'xs.flatMap?.(() => xs)',
  'xs["flatMap"](() => xs)',
  'xs.flatMap(() => xs).toReversed(sideEffect())',
  'xs.map(x => x)',
  'xs.flatMap(() => xs',
].map(expr => 'function f(xs: boolean[]) { return ' + expr + ' }')
cases.push(
  'function f(xs: number[]) { return xs.flatMap(() => xs) }',
  'function f(xs: boolean[]) { xs.reverse(); return xs.flatMap(() => xs) }',
  'function f(xs: boolean[]) { return xs.flatMap(() => xs) } function f() {}',
  'async function f(xs: boolean[]) { return xs.flatMap(() => xs) }',
  'throw Error("never execute"); function f(xs: boolean[]) { return xs.flatMap(() => xs) }',
)
for (const code of cases) {
  const verdict = proveEquivalent(inline(code),a)
  assert.equal(verdict.kind,'unsupported',code)
  assert.match(verdict.reason,/test\.ts/)
  assert.equal(checkEquivalent(inline(code),a,json),undefined)
}
assert.equal(proveEquivalent(named('absent'),b).kind,'unsupported')
const nested = inline('const f = (x: boolean[]) => x.map(x => !x).flatMap((x,i,xs) => xs)')
assert.equal(proveEquivalent(nested,b).kind,'equivalent')
console.log('Unsupported sources refused',cases.length)
