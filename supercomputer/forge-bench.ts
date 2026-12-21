import {min, nat, rule, when} from '../core/dsl.ts'
import {loadNativeBridge, loadWasmBridge} from '../core/rust-bridge.ts'
import {checkDocument} from '../interchange/check.ts'

const file = process.argv[2]!
const bridge = file.endsWith('.wasm')
  ? await loadWasmBridge(await Bun.file(file).arrayBuffer())
  : loadNativeBridge(file)
const cases = [true, false].map(capped => {
  const budget = rule('budget').params({b: nat, m: nat}).inputs({c: nat}).state({s: 0})
    .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(capped ? min(c, m) : c), s)}))
  const law = budget.law('bounded', ({s, b, m}) => s.atMost(b.plus(m)))
  return () => {
    const v = bridge.proveLaws(budget.machine, [law])
    if (v.proven !== capped || (capped && !v.checked)) throw new Error('wrong verdict')
    return v
  }
})
const cert = cases[0]!().certificate
if (!cert || !checkDocument(cert).accepted) throw new Error('certificate rejected')
const samples: number[] = []
for (let i = 0; i < 8; i++) {
  const start = performance.now()
  for (let j = 0; j < 100; j++) for (const run of cases) run()
  if (i) samples.push(performance.now() - start)
}
console.log(file, 'median ms per 200 solves', samples.sort((a, b) => a - b)[3], samples)
