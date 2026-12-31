// JSON stdin/stdout CLI wrapper around the millisecond `gdp-wired` oracle so Python, Rust,
// or any external Heuristic Learning loop can query kernel verification + minimized counterexamples.
//
// Usage:
//   echo '{"name":"p0","capacityGuard":false,...}' | bun examples/verified-hl/oracle-cli.ts
import {readFileSync} from 'node:fs'
import type {ControllerPolicy} from './spec.ts'
import {evaluatePolicyOracle} from './oracle.ts'

const raw = process.argv[2] ?? readFileSync(0, 'utf8')
const policy = JSON.parse(raw) as ControllerPolicy
const result = evaluatePolicyOracle(policy)
console.log(JSON.stringify(result))
