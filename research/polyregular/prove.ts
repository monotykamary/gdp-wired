import {format, parse, type Certificate, type Program, type Word} from './language.ts'

// Summarize the two letters and the order without constructing a quadratic word.
function summarize([, ...ops]: Program) {
  let zero = false, one = true, reversed = false
  for (const op of ops) {
    switch (op) {
      case 'not': zero = !zero; one = !one; break
      case 'zero': zero = one = false; break
      case 'one': zero = one = true; break
      case 'reverse': reversed = !reversed; break
      case 'id': break
    }
  }
  const [a,b] = reversed ? [one,zero] : [zero,one]
  return {zero, one, mixed: [a,b,a,b]}
}

export function prove(a: unknown, b: unknown): Certificate | {kind: 'unsupported'} {
  const left = parse(a), right = parse(b)
  if (!left || !right) return {kind: 'unsupported'}
  const claim = {format, left, right} as const
  const x = summarize(left), y = summarize(right)
  const different = (input: Word, leftOutput: Word, rightOutput: Word): Certificate =>
    ({...claim, kind: 'different', input, leftOutput, rightOutput})
  if (x.zero !== y.zero) return different([false], [x.zero], [y.zero])
  if (x.one !== y.one) return different([true], [x.one], [y.one])
  if (x.mixed[0] !== y.mixed[0]) return different([false,true], x.mixed, y.mixed)
  return {...claim, kind: 'equivalent', outputs: [[x.zero],[x.one],x.mixed]}
}
