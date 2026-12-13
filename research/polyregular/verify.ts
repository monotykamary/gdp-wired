import {isDeepStrictEqual as equal} from 'node:util'
import {format, parse, run, type Certificate, type Program, type Word} from './language.ts'

const probes = [[false], [true], [false,true]] as const

// The expected pair comes from the caller, never from the supplied proof.
// Rebuild the only allowed fields from literal execution. Do not import the producer.
export function verify(a: unknown, b: unknown, json: string): Certificate | undefined {
  const left = parse(a), right = parse(b)
  if (!left || !right) return
  let raw: unknown
  try { raw = JSON.parse(json) } catch { return }
  if (!raw || typeof raw !== 'object' || !('kind' in raw)) return
  const claim = {format, left, right} as const
  let checked: Certificate
  if (raw.kind === 'equivalent') {
    const outputs: [Word, Word, Word] = [run(left,probes[0]), run(left,probes[1]), run(left,probes[2])]
    if (!probes.every((w,i) => equal(outputs[i],run(right,w)))) return
    checked = {...claim, kind: 'equivalent', outputs}
  } else if (raw.kind === 'different' && 'input' in raw) {
    const input = probes.find(w => equal(w,raw.input))
    if (!input) return
    const leftOutput = run(left,input), rightOutput = run(right,input)
    if (equal(leftOutput,rightOutput)) return
    checked = {...claim, kind: 'different', input: [...input], leftOutput, rightOutput}
  } else return
  return equal(raw,checked) ? checked : undefined
}

function program([base,...ops]: Program) {
  return '(.' + base + ', [' + ops.map(op => '.' + op).join(', ') + '])'
}

// Only render freshly checked tokens and computed Booleans. Lean checks the
// original programs directly, without trusting a claimed normal form.
export function emitLean(a: unknown, b: unknown, json: string): string {
  const cert = verify(a,b,json)
  if (!cert) throw new Error('Invalid certificate or unsupported programs')
  const left = program(cert.left), right = program(cert.right)
  const header = 'import Pipeline\nopen Pipeline\n\n'
  if (cert.kind === 'different') {
    const w = JSON.stringify(cert.input)
    return header + 'theorem result : run ' + left + ' ' + w + ' ≠ run ' + right + ' ' + w + ' := by decide\n#print axioms result\n'
  }
  const goals = cert.outputs.map((bits,i) => {
    const w = JSON.stringify(probes[i]), xs = JSON.stringify(bits)
    return '(show run ' + left + ' ' + w + ' = ' + xs + ' from rfl).trans ' +
      '(show ' + xs + ' = run ' + right + ' ' + w + ' from rfl)'
  })
  return header + 'theorem result : ∀ w, run ' + left + ' w = run ' + right + ' w := by\n' +
    '  apply (complete _ _).mp\n  exact ⟨' + goals.join(',\n    ') + '⟩\n#print axioms result\n'
}
