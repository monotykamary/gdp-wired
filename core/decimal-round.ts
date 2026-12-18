// Exact half-even decimal scaling from IEEE-754 shortest round-trip string (`String(x)`), with zero float
// multiplication. Shared by `decimal(places, {round: 'half-even'})` in `core/dsl.ts` (`encodeInput`) and emitted
// standalone TypeScript files in `core/emit.ts`.

export function scaleDecimalHalfEven(x: number | string, places: number, name: string): number {
  if (typeof x === 'number' && !Number.isFinite(x)) throw new RangeError(`${name}: expected finite decimal`)
  const raw = typeof x === 'number' ? String(x) : x.trim()
  const m = /^([+-]?)(?:(\d+)(?:\.(\d*))?|\.(\d+))(?:[eE]([+-]?\d+))?$/.exec(raw)
  if (!m) throw new RangeError(`${name}: invalid decimal ${String(x)}`)
  const neg = m[1] === '-'
  const intPart = m[2] ?? ''
  const fracPart = m[3] ?? m[4] ?? ''
  const exp = m[5] ? Number(m[5]) : 0
  if (!Number.isSafeInteger(exp)) throw new RangeError(`${name}: decimal exponent out of range`)
  const digits = (intPart + fracPart).replace(/^0+/, '')
  if (digits.length === 0) return 0
  const shift = exp - fracPart.length + places
  if (shift >= 0) {
    if (digits.length + shift > 16) throw new RangeError(`${name}: decimal out of safe integer range`)
    const n = Number(digits + '0'.repeat(shift))
    if (!Number.isSafeInteger(n)) throw new RangeError(`${name}: decimal out of safe integer range`)
    return neg && n !== 0 ? -n : n
  }
  const cut = digits.length + shift
  if (cut < 0) return 0
  if (cut > 16) throw new RangeError(`${name}: decimal out of safe integer range`)
  const wholeStr = cut === 0 ? '0' : digits.slice(0, cut)
  const firstDrop = digits.charAt(cut)
  const rest = digits.slice(cut + 1)
  const whole = Number(wholeStr)
  if (!Number.isSafeInteger(whole)) throw new RangeError(`${name}: decimal out of safe integer range`)
  const odd = '13579'.includes(wholeStr.charAt(wholeStr.length - 1))
  const hasMore = /[1-9]/.test(rest)
  const up = firstDrop > '5' || (firstDrop === '5' && (hasMore || odd))
  const n = up ? whole + 1 : whole
  if (!Number.isSafeInteger(n)) throw new RangeError(`${name}: decimal out of safe integer range`)
  return neg && n !== 0 ? -n : n
}

// Emitted standalone helper, matching `scaleDecimalHalfEven` statement-for-statement (enforced by core/emit.test.ts).
export const DEC_ROUND_HELPER_LINES: readonly string[] = [
  'function $decRound(x: number, places: number, name: string): number {',
  '  if (!Number.isFinite(x)) throw new RangeError(`${name}: expected finite decimal`)',
  '  const raw = String(x)',
  '  const m = /^([+-]?)(?:(\\d+)(?:\\.(\\d*))?|\\.(\\d+))(?:[eE]([+-]?\\d+))?$/.exec(raw)',
  '  if (!m) throw new RangeError(`${name}: invalid decimal ${String(x)}`)',
  "  const neg = m[1] === '-'",
  "  const intPart = m[2] ?? ''",
  "  const fracPart = m[3] ?? m[4] ?? ''",
  '  const exp = m[5] ? Number(m[5]) : 0',
  '  if (!Number.isSafeInteger(exp)) throw new RangeError(`${name}: decimal exponent out of range`)',
  "  const digits = (intPart + fracPart).replace(/^0+/, '')",
  '  if (digits.length === 0) return 0',
  '  const shift = exp - fracPart.length + places',
  '  if (shift >= 0) {',
  '    if (digits.length + shift > 16) throw new RangeError(`${name}: decimal out of safe integer range`)',
  "    const n = Number(digits + '0'.repeat(shift))",
  '    if (!Number.isSafeInteger(n)) throw new RangeError(`${name}: decimal out of safe integer range`)',
  '    return neg && n !== 0 ? -n : n',
  '  }',
  '  const cut = digits.length + shift',
  '  if (cut < 0) return 0',
  '  if (cut > 16) throw new RangeError(`${name}: decimal out of safe integer range`)',
  "  const wholeStr = cut === 0 ? '0' : digits.slice(0, cut)",
  '  const firstDrop = digits.charAt(cut)',
  '  const rest = digits.slice(cut + 1)',
  '  const whole = Number(wholeStr)',
  '  if (!Number.isSafeInteger(whole)) throw new RangeError(`${name}: decimal out of safe integer range`)',
  "  const odd = '13579'.includes(wholeStr.charAt(wholeStr.length - 1))",
  '  const hasMore = /[1-9]/.test(rest)',
  "  const up = firstDrop > '5' || (firstDrop === '5' && (hasMore || odd))",
  '  const n = up ? whole + 1 : whole',
  '  if (!Number.isSafeInteger(n)) throw new RangeError(`${name}: decimal out of safe integer range`)',
  '  return neg && n !== 0 ? -n : n',
  '}',
]

// Exact strict decimal scaling to bigint (no float multiplication, arbitrary precision up to 38+ places).
// For JS numbers with places <= 8, rounds off float ULP noise via toFixed(places + 3) so expressions like 0.1 + 0.2
// remain compatible with decimal(2); for strings or places > 8, reads exact decimal digits with zero float rounding.
export function scaleDecimalBig(x: number | string, places: number, name: string): bigint {
  if (typeof x === 'number') {
    if (!Number.isFinite(x)) throw new RangeError(`${name}: expected finite decimal`)
    if (places <= 8) {
      const text = x.toFixed(places + 3)
      const m = /^(-?)(\d+)(?:\.(\d+))?$/.exec(text)
      if (!m) throw new RangeError(`${String(x)} is not ${name}`)
      const frac = (m[3] ?? '').replace(/0+$/, '')
      if (frac.length > places) throw new RangeError(`${String(x)} needs more than ${places} decimal places`)
      const n = BigInt(m[2]!) * (10n ** BigInt(places)) + BigInt(frac.padEnd(places, '0') || '0')
      return m[1] && n !== 0n ? -n : n
    }
  }
  const raw = typeof x === 'number' ? String(x) : x.trim()
  const m = /^([+-]?)(?:(\d+)(?:\.(\d*))?|\.(\d+))(?:[eE]([+-]?\d+))?$/.exec(raw)
  if (!m) throw new RangeError(`${String(x)} is not ${name}`)
  const neg = m[1] === '-'
  const intPart = m[2] ?? ''
  const fracPart = m[3] ?? m[4] ?? ''
  const exp = m[5] ? Number(m[5]) : 0
  if (!Number.isSafeInteger(exp)) throw new RangeError(`${name}: decimal exponent out of range`)
  const digits = (intPart + fracPart).replace(/^0+/, '')
  if (digits.length === 0) return 0n
  const shift = exp - fracPart.length + places
  if (shift >= 0) {
    if (digits.length + shift > 1000) throw new RangeError(`${name}: decimal exponent out of range`)
    const n = BigInt(digits + '0'.repeat(shift))
    return neg ? -n : n
  }
  const cut = digits.length + shift
  const dropped = cut <= 0 ? digits : digits.slice(cut)
  if (/[1-9]/.test(dropped)) throw new RangeError(`${String(x)} needs more than ${places} decimal places`)
  if (cut <= 0) return 0n
  const n = BigInt(digits.slice(0, cut))
  return neg ? -n : n
}

// Exact half-even decimal scaling to bigint (arbitrary precision, no 16-digit safe-integer cap).
export function scaleDecimalHalfEvenBig(x: number | string, places: number, name: string): bigint {
  if (typeof x === 'number' && !Number.isFinite(x)) throw new RangeError(`${name}: expected finite decimal`)
  const raw = typeof x === 'number' ? String(x) : x.trim()
  const m = /^([+-]?)(?:(\d+)(?:\.(\d*))?|\.(\d+))(?:[eE]([+-]?\d+))?$/.exec(raw)
  if (!m) throw new RangeError(`${name}: invalid decimal ${String(x)}`)
  const neg = m[1] === '-'
  const intPart = m[2] ?? ''
  const fracPart = m[3] ?? m[4] ?? ''
  const exp = m[5] ? Number(m[5]) : 0
  if (!Number.isSafeInteger(exp)) throw new RangeError(`${name}: decimal exponent out of range`)
  const digits = (intPart + fracPart).replace(/^0+/, '')
  if (digits.length === 0) return 0n
  const shift = exp - fracPart.length + places
  if (shift >= 0) {
    if (digits.length + shift > 1000) throw new RangeError(`${name}: decimal exponent out of range`)
    const n = BigInt(digits + '0'.repeat(shift))
    return neg && n !== 0n ? -n : n
  }
  const cut = digits.length + shift
  if (cut < 0) return 0n
  if (cut > 1000) throw new RangeError(`${name}: decimal exponent out of range`)
  const wholeStr = cut === 0 ? '0' : digits.slice(0, cut)
  const firstDrop = digits.charAt(cut)
  const rest = digits.slice(cut + 1)
  const whole = BigInt(wholeStr)
  const odd = '13579'.includes(wholeStr.charAt(wholeStr.length - 1))
  const hasMore = /[1-9]/.test(rest)
  const up = firstDrop > '5' || (firstDrop === '5' && (hasMore || odd))
  const n = up ? whole + 1n : whole
  return neg && n !== 0n ? -n : n
}

// Exact canonical decimal string from a scaled bigint: 0 -> "0", 150 at 2 -> "1.5", 1 at 18 -> "0.000000000000000001".
export function formatDecimalBig(scaled: bigint, places: number): string {
  if (scaled === 0n) return '0'
  const neg = scaled < 0n
  const abs = neg ? -scaled : scaled
  if (places === 0) return `${neg ? '-' : ''}${abs}`
  const s = abs.toString().padStart(places + 1, '0')
  const whole = s.slice(0, s.length - places)
  const frac = s.slice(s.length - places).replace(/0+$/, '')
  return `${neg ? '-' : ''}${frac ? `${whole}.${frac}` : whole}`
}

export const DEC_BIG_HELPER_LINES: readonly string[] = [
  'function $decBig(x: number | string, places: number, name: string): bigint {',
  "  if (typeof x === 'number') {",
  '    if (!Number.isFinite(x)) throw new RangeError(`${name}: expected finite decimal`)',
  '    if (places <= 8) {',
  '      const text = x.toFixed(places + 3)',
  '      const m = /^(-?)(\\d+)(?:\\.(\\d+))?$/.exec(text)',
  '      if (!m) throw new RangeError(`${String(x)} is not ${name}`)',
  "      const frac = (m[3] ?? '').replace(/0+$/, '')",
  '      if (frac.length > places) throw new RangeError(`${String(x)} needs more than ${places} decimal places`)',
  "      const n = BigInt(m[2]!) * (10n ** BigInt(places)) + BigInt(frac.padEnd(places, '0') || '0')",
  '      return m[1] && n !== 0n ? -n : n',
  '    }',
  '  }',
  "  const raw = typeof x === 'number' ? String(x) : x.trim()",
  '  const m = /^([+-]?)(?:(\\d+)(?:\\.(\\d*))?|\\.(\\d+))(?:[eE]([+-]?\\d+))?$/.exec(raw)',
  '  if (!m) throw new RangeError(`${String(x)} is not ${name}`)',
  "  const neg = m[1] === '-'",
  "  const intPart = m[2] ?? ''",
  "  const fracPart = m[3] ?? m[4] ?? ''",
  '  const exp = m[5] ? Number(m[5]) : 0',
  '  if (!Number.isSafeInteger(exp)) throw new RangeError(`${name}: decimal exponent out of range`)',
  "  const digits = (intPart + fracPart).replace(/^0+/, '')",
  '  if (digits.length === 0) return 0n',
  '  const shift = exp - fracPart.length + places',
  '  if (shift >= 0) {',
  '    if (digits.length + shift > 1000) throw new RangeError(`${name}: decimal exponent out of range`)',
  "    const n = BigInt(digits + '0'.repeat(shift))",
  '    return neg ? -n : n',
  '  }',
  '  const cut = digits.length + shift',
  '  const dropped = cut <= 0 ? digits : digits.slice(cut)',
  '  if (/[1-9]/.test(dropped)) throw new RangeError(`${String(x)} needs more than ${places} decimal places`)',
  '  if (cut <= 0) return 0n',
  '  const n = BigInt(digits.slice(0, cut))',
  '  return neg ? -n : n',
  '}',
]

export const DEC_ROUND_BIG_HELPER_LINES: readonly string[] = [
  'function $decRoundBig(x: number | string, places: number, name: string): bigint {',
  "  if (typeof x === 'number' && !Number.isFinite(x)) throw new RangeError(`${name}: expected finite decimal`)",
  "  const raw = typeof x === 'number' ? String(x) : x.trim()",
  '  const m = /^([+-]?)(?:(\\d+)(?:\\.(\\d*))?|\\.(\\d+))(?:[eE]([+-]?\\d+))?$/.exec(raw)',
  '  if (!m) throw new RangeError(`${name}: invalid decimal ${String(x)}`)',
  "  const neg = m[1] === '-'",
  "  const intPart = m[2] ?? ''",
  "  const fracPart = m[3] ?? m[4] ?? ''",
  '  const exp = m[5] ? Number(m[5]) : 0',
  '  if (!Number.isSafeInteger(exp)) throw new RangeError(`${name}: decimal exponent out of range`)',
  "  const digits = (intPart + fracPart).replace(/^0+/, '')",
  '  if (digits.length === 0) return 0n',
  '  const shift = exp - fracPart.length + places',
  '  if (shift >= 0) {',
  '    if (digits.length + shift > 1000) throw new RangeError(`${name}: decimal exponent out of range`)',
  "    const n = BigInt(digits + '0'.repeat(shift))",
  '    return neg && n !== 0n ? -n : n',
  '  }',
  '  const cut = digits.length + shift',
  '  if (cut < 0) return 0n',
  '  if (cut > 1000) throw new RangeError(`${name}: decimal exponent out of range`)',
  "  const wholeStr = cut === 0 ? '0' : digits.slice(0, cut)",
  '  const firstDrop = digits.charAt(cut)',
  '  const rest = digits.slice(cut + 1)',
  '  const whole = BigInt(wholeStr)',
  "  const odd = '13579'.includes(wholeStr.charAt(wholeStr.length - 1))",
  '  const hasMore = /[1-9]/.test(rest)',
  "  const up = firstDrop > '5' || (firstDrop === '5' && (hasMore || odd))",
  '  const n = up ? whole + 1n : whole',
  '  return neg && n !== 0n ? -n : n',
  '}',
]

export const FMT_DEC_BIG_HELPER_LINES: readonly string[] = [
  'function $fmtDecBig(scaled: bigint, places: number): string {',
  "  if (scaled === 0n) return '0'",
  '  const neg = scaled < 0n',
  '  const abs = neg ? -scaled : scaled',
  "  if (places === 0) return `${neg ? '-' : ''}${abs}`",
  "  const s = abs.toString().padStart(places + 1, '0')",
  '  const whole = s.slice(0, s.length - places)',
  "  const frac = s.slice(s.length - places).replace(/0+$/, '')",
  "  return `${neg ? '-' : ''}${frac ? `${whole}.${frac}` : whole}`",
  '}',
]
