import assert from 'node:assert/strict'
import {rule, when} from '../../core/dsl.ts'

// The transformations are outside the rule. GDP checks their concrete outputs.
const r = rule('compare').carriesSeq('A', 'B').state({same: 0})
  .step(({A, B}) => ({same: when(A.equals(B), 1, 0)}))
const params = r.encodeParams({})
for (const run of [r.interpreter(), r.compiled()]) {
  let mismatch
  for (let n = 0; n <= 4; n++) for (let bits = 0; bits < 2**n; bits++) {
    const w = Array.from({length:n}, (_,i) => (bits >> i) & 1)
    const A = w.flatMap(() => w)
    const reversed = w.flatMap(() => w.toReversed())
    const same = B => r.decode(run.step(params, run.init(params), r.encodeInput({A,B}))).same
    assert.equal(same(reversed.toReversed()), 1)
    assert.equal(same(reversed), Number(w.every((x,i) => x === w[n-i-1])))
    if (!same(reversed)) mismatch ??= w
  }
  assert.deepEqual(mismatch, [1,0])
  console.log('First mismatch without final reverse', mismatch)
}
