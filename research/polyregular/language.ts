// JSON syntax only. No callbacks or source evaluation.
export type Base = 'square' | 'reverseCopy'
export type Op = 'id' | 'not' | 'zero' | 'one' | 'reverse'
export type Program = readonly [Base, ...Op[]]
export type Word = readonly boolean[]

export function parse(value: unknown): Program | undefined {
  if (!Array.isArray(value)) return
  const base: unknown = value[0]
  if (base !== 'square' && base !== 'reverseCopy') return
  const ops: Op[] = []
  for (let i = 1; i < value.length; i++) {
    const op: unknown = value[i]
    switch (op) {
      case 'id': case 'not': case 'zero': case 'one': case 'reverse': ops.push(op); break
      default: return
    }
  }
  return [base, ...ops]
}

// Literal interpreter corresponding to Pipeline.run.
export function run([base, ...ops]: Program, w: Word): Word {
  const block = base === 'square' ? w : [...w].reverse()
  let xs = w.flatMap(() => block)
  if (base === 'reverseCopy') xs.reverse()
  for (const op of ops) {
    switch (op) {
      case 'id': break
      case 'not': xs = xs.map(x => !x); break
      case 'zero': xs.fill(false); break
      case 'one': xs.fill(true); break
      case 'reverse': xs.reverse(); break
    }
  }
  return xs
}

export const format = 'polyregular/binary-square/v1'
type Claim = {format: typeof format, left: Program, right: Program}
export type Certificate = Claim & (
  | {kind: 'equivalent', outputs: [Word, Word, Word]}
  | {kind: 'different', input: Word, leftOutput: Word, rightOutput: Word}
)
