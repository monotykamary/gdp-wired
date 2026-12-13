import {isDeepStrictEqual} from 'node:util'
import {Refusal} from '../../core/extract-read.ts'
import {extractProgram, lower, type Plan, type Target} from './extract.ts'
import type {Certificate, Op} from './language.ts'
import {prove} from './prove.ts'
import {verify, emitLean} from './verify.ts'

export {extractProgram, type Plan, type Target} from './extract.ts'

const format = 'polyregular/typescript/v1'
function bind(left: Plan, right: Plan, proof: Certificate) {
  return {format, kind:proof.kind, translation:'unchecked' as const, left, right, proof}
}

export function proveEquivalent(left: Target, right: Target) {
  try {
    const a = extractProgram(left), b = extractProgram(right)
    const proof = prove(lower(a),lower(b))
    if (proof.kind === 'unsupported') throw new Error('inconsistent lowering')
    return bind(a,b,proof)
  } catch (e) {
    if (e instanceof Refusal) return {kind:'unsupported' as const, reason:e.message}
    throw e
  }
}

export function checkEquivalent(left: Target, right: Target, json: string) {
  try {
    const raw: unknown = JSON.parse(json)
    if (!raw || typeof raw !== 'object' || !('proof' in raw)) return
    const a = extractProgram(left), b = extractProgram(right)
    const proof = verify(lower(a),lower(b),JSON.stringify(raw.proof))
    if (!proof) return
    const expected = bind(a,b,proof)
    return isDeepStrictEqual(raw,expected) ? expected : undefined
  } catch (e) {
    if (e instanceof SyntaxError || e instanceof Refusal) return
    throw e
  }
}

function sourceTerm(p: Plan) {
  const ops = (xs: Op[]) => '[' + xs.map(x => '.' + x).join(', ') + ']'
  return 'source ' + ops(p.before) + ' .' + p.base + ' ' + ops(p.after)
}

// Reconstruct both the original operation order and the lowered statement.
// Only tokens from checked plans and Boolean witnesses enter the Lean source.
export function emitEquivalentLean(left: Target, right: Target, json: string): string {
  const checked = checkEquivalent(left,right,json)
  if (!checked) throw new Error('Certificate does not match the requested functions')
  const {left:a,right:b,proof} = checked
  const ir = emitLean(lower(a),lower(b),JSON.stringify(proof))
  const equal = proof.kind === 'equivalent'
  const arg = equal ? 'w' : JSON.stringify(proof.input)
  const claim = (equal ? '∀ w, ' : '') + sourceTerm(a) + ' ' + arg +
    (equal ? ' = ' : ' ≠ ') + sourceTerm(b) + ' ' + arg
  return 'import Lowering\n' + ir + '\ntheorem sourceResult : ' + claim + ' := by\n' +
    (equal ? '  intro w\n' : '') + '  simp only [lower]\n  exact result' +
    (equal ? ' w' : '') + '\n#print axioms sourceResult\n'
}
