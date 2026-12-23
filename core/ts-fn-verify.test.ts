import {describe, expect, test} from 'bun:test'
import {type Goal, check} from '../kernel/kernel.ts'
import {atMost, less, n, not, plus, same, times, x} from './machine.ts'
import {
  extractTsFnMetadata,
  proveGoalFast,
  tryFastDischargeGoal,
  verifyTsFunctions,
  verifyTsSource,
} from './ts-fn-verify.ts'

describe('core/ts-fn-verify: Fast Deterministic Pre-Pass (Zero-Trust Kernel-Checked)', () => {
  test('discharges constant contradiction, interval empty, integer GCD cut, opposing rows, DBM negative cycle, and multi-var interval eval', () => {
    // 1. Constant contradiction: 5 <= 3
    const gConst: Goal = {name: 'const', hyps: [atMost(n(5), n(3))]}
    const rConst = tryFastDischargeGoal(gConst)
    expect(rConst?.strategy).toBe('const-contra')
    expect(check(gConst, rConst!.tree)).toBe(true)

    // 2. Interval empty: x >= 10 && x <= 5
    const gInterval: Goal = {name: 'interval', hyps: [atMost(n(10), x('x')), atMost(x('x'), n(5))]}
    const rInterval = tryFastDischargeGoal(gInterval)
    expect(rInterval?.strategy).toBe('interval-empty')
    expect(check(gInterval, rInterval!.tree)).toBe(true)

    // 3. Integer GCD cut: 2*x = 1 (satisfiable over Q at x=0.5, UNSAT over Z!)
    const gCut: Goal = {name: 'cut', hyps: [same(times(2, x('x')), n(1))]}
    const rCut = tryFastDischargeGoal(gCut)
    expect(rCut?.strategy).toBe('interval-cut')
    expect(check(gCut, rCut!.tree)).toBe(true)

    // 4. Opposing parallel half-spaces: rows <= 25*q && 25*q < rows
    const gOpp: Goal = {
      name: 'opposing',
      hyps: [atMost(x('rows'), times(25, x('q'))), less(times(25, x('q')), x('rows'))],
    }
    const rOpp = tryFastDischargeGoal(gOpp)
    expect(rOpp?.strategy).toBe('opposing-rows')
    expect(check(gOpp, rOpp!.tree)).toBe(true)

    // 5. Difference-bound negative cycle: a <= b && b <= c && c < a
    const gDiff: Goal = {
      name: 'diff-cycle',
      hyps: [atMost(x('a'), x('b')), atMost(x('b'), x('c')), less(x('c'), x('a'))],
    }
    const rDiff = tryFastDischargeGoal(gDiff)
    expect(rDiff?.strategy).toBe('diff-neg-cycle')
    expect(check(gDiff, rDiff!.tree)).toBe(true)

    // 6. Multi-variable interval eval: x >= 10 && y >= 20 && x + y <= 25
    const gMulti: Goal = {
      name: 'multi-eval',
      hyps: [atMost(n(10), x('x')), atMost(n(20), x('y')), atMost(plus(x('x'), x('y')), n(25))],
    }
    const rMulti = tryFastDischargeGoal(gMulti)
    expect(rMulti?.strategy).toBe('interval-eval')
    expect(check(gMulti, rMulti!.tree)).toBe(true)
  })

  test('proveGoalFast falls back cleanly to kernel/prove.ts grow() on branching goals and returns witness on SAT', () => {
    // Disjunctive goal requiring split: x <= 5 && !(x <= 3 || x >= 4)
    const gBranch: Goal = {
      name: 'branch',
      hyps: [atMost(x('x'), n(5)), not({op: 'or', xs: [atMost(x('x'), n(3)), atMost(n(4), x('x'))]})],
    }
    const rBranch = proveGoalFast(gBranch)
    expect(rBranch.proven).toBe(true)
    expect(rBranch.checked).toBe(true)
    expect(check(gBranch, rBranch.tree!)).toBe(true)

    // Satisfiable goal returns concrete counterexample witness
    const gSat: Goal = {
      name: 'sat',
      hyps: [atMost(n(1), x('x')), atMost(x('x'), n(5))],
    }
    const rSat = proveGoalFast(gSat)
    expect(rSat.proven).toBe(false)
    expect(rSat.checked).toBe(false)
    expect(rSat.stuck).toBe('sat')
    expect(rSat.witness).toBeDefined()
  })
})

describe('core/ts-fn-verify: Proof-Aware Ordinary TypeScript Functions', () => {
  test('Blood pagination bug: catches Math.floor(rows / 25) with counterexample and proves Math.floor((rows + 24) / 25)', () => {
    const code = `
      /**
       * @requires rows >= 0
       * @ensures result * 25 >= rows
       */
      export function pagesBuggy(rows: number): number {
        return Math.floor(rows / 25)
      }

      /**
       * @requires rows >= 0
       * @ensures result * 25 >= rows
       * @ensures result === 0 || (result - 1) * 25 < rows
       */
      export function pagesFixed(rows: number): number {
        return Math.floor((rows + 24) / 25)
      }
    `
    const rep = verifyTsSource(code)
    const buggy = rep.functions.find(f => f.fnName === 'pagesBuggy')!
    const fixed = rep.functions.find(f => f.fnName === 'pagesFixed')!

    expect(buggy.allProved).toBe(false)
    expect(buggy.obligations[0]!.proven).toBe(false)
    const cx = buggy.obligations[0]!.counterexample!
    expect(cx).toBeDefined()
    expect(cx.rows!).toBeGreaterThan(0)
    expect(Math.floor(cx.rows! / 25) * 25).toBeLessThan(cx.rows!)

    expect(fixed.allProved).toBe(true)
    expect(fixed.allChecked).toBe(true)
    expect(fixed.obligations).toHaveLength(2)
    for (const ob of fixed.obligations) {
      expect(ob.proven).toBe(true)
      expect(ob.checked).toBe(true)
      expect(check(ob.goal, ob.tree!)).toBe(true)
    }
  })

  test('verifies signed clamp (early return, ternary, Math.min/max) and modulo bounds', () => {
    const code = `
      /**
       * @requires lo <= hi
       * @ensures result >= lo && result <= hi
       */
      export function clampEarly(x: number, lo: number, hi: number): number {
        if (x < lo) return lo
        if (x > hi) return hi
        return x
      }

      /**
       * @requires lo <= hi
       * @ensures result >= lo && result <= hi
       */
      export function clampTernary(x: number, lo: number, hi: number): number {
        return x < lo ? lo : x > hi ? hi : x
      }

      /**
       * @requires lo <= hi
       * @ensures result >= lo && result <= hi
       */
      export function clampMinMax(x: number, lo: number, hi: number): number {
        return Math.min(hi, Math.max(lo, x))
      }

      /**
       * @requires n >= 0
       * @ensures result >= 0 && result < 4
       */
      export function bucket4(n: number): number {
        return n % 4
      }
    `
    const rep = verifyTsSource(code)
    expect(rep.allProved).toBe(true)
    expect(rep.allChecked).toBe(true)
    expect(rep.totalObligations).toBeGreaterThanOrEqual(6)
    for (const fn of rep.functions) {
      for (const ob of fn.obligations) {
        expect(check(ob.goal, ob.tree!)).toBe(true)
      }
    }
  })

  test('automatically checks implicit array bounds, div-by-zero, assert(), @unreachable, and safe-int overflow', () => {
    const safeCode = `
      declare function assert(cond: boolean): void

      export function safeGet(arr: number[], i: number): number {
        if (i >= 0 && i < arr.length) {
          return arr[i]!
        }
        return 0
      }

      export function shortCircuitGet(arr: number[], i: number): boolean {
        return i >= 0 && i < arr.length && arr[i]! > 0
      }

      export function safeDiv(a: number, d: number): number {
        if (d === 0) throw new Error('zero')
        assert(d !== 0)
        return Math.floor(a / d)
      }

      /** @requires x >= 0 */
      export function unreachableNeg(x: number): number {
        if (x < 0) {
          // @unreachable
          throw new Error('impossible')
        }
        return x
      }

      /**
       * @requires a >= 0 && a <= 1000000
       * @requires b >= 0 && b <= 1000000
       */
      export function safeAdd(a: number, b: number): number {
        return a + b
      }
    `
    const okRep = verifyTsSource(safeCode, {checkSafeInt: true})
    expect(okRep.allProved).toBe(true)
    expect(okRep.allChecked).toBe(true)

    const buggyCode = `
      export function oobGet(arr: number[], i: number): number {
        return arr[i]!
      }

      export function divZeroBug(a: number, d: number): number {
        return Math.floor(a / d)
      }

      /** @requires a >= 0 && b >= 0 */
      export function unsafeAdd(a: number, b: number): number {
        return a + b
      }
    `
    const badRep = verifyTsSource(buggyCode, {checkSafeInt: true})
    expect(badRep.allProved).toBe(false)
    expect(badRep.functions.find(f => f.fnName === 'oobGet')!.allProved).toBe(false)
    const divFn = badRep.functions.find(f => f.fnName === 'divZeroBug')!
    expect(divFn.allProved).toBe(false)
    expect(divFn.obligations.find(o => o.kind === 'div-zero')?.counterexample?.d).toBe(0)
    expect(badRep.functions.find(f => f.fnName === 'unsafeAdd')!.allProved).toBe(false)
  })

  test('verifies modular cross-function calls: checks callee @requires and assumes callee @ensures', () => {
    const files = {
      'clamp.ts': `
        /**
         * @requires lo <= hi
         * @ensures result >= lo && result <= hi
         */
        export function clamp(x: number, lo: number, hi: number): number {
          if (x < lo) return lo
          if (x > hi) return hi
          return x
        }
      `,
      'caller.ts': `
        import { clamp } from './clamp.ts'

        /**
         * @requires arr.length > 0
         * @ensures result >= 0 && result < arr.length
         */
        export function safeIndex(idx: number, arr: number[]): number {
          const i = clamp(idx, 0, arr.length - 1)
          return arr[i]! >= 0 ? i : i
        }

        export function unsafeCaller(idx: number, arr: number[]): number {
          return clamp(idx, 0, arr.length - 1)
        }
      `,
    }

    const rep = verifyTsFunctions(files)
    const safeIndex = rep.functions.find(f => f.fnName === 'safeIndex')!
    const unsafeCaller = rep.functions.find(f => f.fnName === 'unsafeCaller')!

    expect(safeIndex.allProved).toBe(true)
    expect(safeIndex.allChecked).toBe(true)
    expect(safeIndex.obligations.some(o => o.kind === 'call-requires' && o.proven)).toBe(true)
    expect(safeIndex.obligations.some(o => o.kind === 'bounds' && o.proven)).toBe(true)
    expect(safeIndex.obligations.some(o => o.kind === 'ensures' && o.proven)).toBe(true)

    expect(unsafeCaller.allProved).toBe(false)
    const reqFail = unsafeCaller.obligations.find(o => o.kind === 'call-requires')!
    expect(reqFail.proven).toBe(false)
    expect(reqFail.counterexample?.['arr.length']).toBe(0)
  })

  test('verifies inductive for/while loops (auto-inferred counting bounds + explicit @invariant + catches off-by-one)', () => {
    const code = `
      export function sumArray(arr: number[]): number {
        let total = 0
        for (let i = 0; i < arr.length; i++) {
          total += arr[i]!
        }
        return total
      }

      export function sumArrayOffByOne(arr: number[]): number {
        let total = 0
        for (let i = 0; i <= arr.length; i++) {
          total += arr[i]!
        }
        return total
      }

      /**
       * @requires n >= 0
       * @ensures result === n
       */
      export function countUp(n: number): number {
        let i = 0
        /** @invariant 0 <= i && i <= n */
        while (i < n) {
          i = i + 1
        }
        return i
      }
    `
    const rep = verifyTsSource(code)
    const sumOk = rep.functions.find(f => f.fnName === 'sumArray')!
    const sumBad = rep.functions.find(f => f.fnName === 'sumArrayOffByOne')!
    const countUp = rep.functions.find(f => f.fnName === 'countUp')!

    expect(sumOk.allProved).toBe(true)
    expect(sumOk.allChecked).toBe(true)
    expect(sumOk.obligations.some(o => o.kind === 'bounds')).toBe(true)
    expect(sumOk.obligations.some(o => o.kind === 'loop-init')).toBe(true)
    expect(sumOk.obligations.some(o => o.kind === 'loop-preserve')).toBe(true)

    expect(sumBad.allProved).toBe(false)
    expect(sumBad.obligations.some(o => o.kind === 'bounds' && !o.proven)).toBe(true)

    expect(countUp.allProved).toBe(true)
    expect(countUp.allChecked).toBe(true)
    expect(countUp.obligations.some(o => o.kind === 'ensures' && o.proven)).toBe(true)
  })

  test('verifies early return inside for loop and signed Math.trunc / Math.floor division', () => {
    const code = `
      /**
       * @ensures result >= -1 && result < arr.length
       */
      export function findPositive(arr: number[]): number {
        for (let i = 0; i < arr.length; i++) {
          if (arr[i]! > 0) return i
        }
        return -1
      }

      /**
       * @ensures result * 4 <= x && x <= result * 4 + 3
       */
      export function signedFloorDiv4(x: number): number {
        return Math.floor(x / 4)
      }

      /**
       * @requires x >= 0
       * @ensures result * 4 <= x && x <= result * 4 + 3
       */
      export function natTruncDiv4(x: number): number {
        return Math.trunc(x / 4)
      }
    `
    const rep = verifyTsSource(code)
    expect(rep.allProved).toBe(true)
    expect(rep.allChecked).toBe(true)
    for (const fn of rep.functions) {
      for (const ob of fn.obligations) {
        expect(check(ob.goal, ob.tree!)).toBe(true)
      }
    }
  })

  test('extractTsFnMetadata separates bodyHash from contractHash for incremental early cutoff', () => {
    const v1 = {
      'm.ts': `
        /**
         * @requires lo <= hi
         * @ensures result >= lo && result <= hi
         */
        export function clamp(x: number, lo: number, hi: number): number {
          if (x < lo) return lo
          if (x > hi) return hi
          return x
        }
      `,
    }
    const v2SameContract = {
      'm.ts': `
        /**
         * @requires lo <= hi
         * @ensures result >= lo && result <= hi
         */
        export function clamp(x: number, lo: number, hi: number): number {
          return Math.min(hi, Math.max(lo, x))
        }
      `,
    }
    const v3DiffContract = {
      'm.ts': `
        /**
         * @requires lo <= hi
         * @ensures result >= lo
         */
        export function clamp(x: number, lo: number, hi: number): number {
          return Math.min(hi, Math.max(lo, x))
        }
      `,
    }

    const m1 = extractTsFnMetadata(v1)[0]!
    const m2 = extractTsFnMetadata(v2SameContract)[0]!
    const m3 = extractTsFnMetadata(v3DiffContract)[0]!

    expect(m1.defId).toBe('m.ts::clamp')
    expect(m2.bodyHash).not.toBe(m1.bodyHash)
    expect(m2.contractHash).toBe(m1.contractHash)
    expect(m3.contractHash).not.toBe(m2.contractHash)
  })
})
