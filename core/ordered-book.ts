// Typed Ordered-Collection / Price-Time Priority Order-Book Primitive (`orderedBook`)
// backed by `lean-kernel/foundations/SortedArray.lean` (`askLe`, `bidLe`, FIFO `insertSorted`,
// `popBest`, `crossing_iff_best_crosses`).
//
// Targets the Trading / Matching Engine row of `research/ROADMAP.md` Section 4:
//   1. Reference pure-TS `SortedArray` primitives matching `SortedArray.lean` 1:1.
//   2. Configurable price-time priority matching engine builder compiled to a `gdp-wired` rule
//      with shared step flags, proving via `gdp-wired`'s trusted kernel:
//        - ask/bid price-time priority (sortedness + FIFO tie-breaking at equal price),
//        - no-crossed-book invariant after matching (lifted globally by `crossing_iff_best_crosses`),
//        - best-ask / best-bid monotonicity & FIFO head stability (StepLaws),
//        - execution limit-price protection (StepLaw),
//        - order-book & order-flow quantity conservation + resting/matched/cancelled notional conservation.
//   3. Automatic refutation of broken matching-engine variants (`lifo-bug`, `crossed-book-bug`,
//      `missing-price-check-bug`, `unsorted-insert-bug`, `quantity-leak-bug`) with concrete,
//      replay-verified, 1-minimal counterexample traces.
//   4. Optional Lean 4.37.1 export citing `GdpFoundations.SortedArray`.
import {findBoundedRun} from './bmc.ts'
import {
  type Cond,
  type Rule,
  type StepLaw,
  type Term,
  type Verdict,
  all,
  any,
  lit,
  nat,
  proveRule,
  proveSteps,
  rule,
  when,
  yes,
} from './dsl.ts'
import {type Law, type Machine, type Request, type State, evalC, interpret} from './machine.ts'
import {minimizeRun} from './minimize.ts'
import {allowed} from './watch.ts'

// --- 1. Reference `SortedArray.lean` Primitives (1:1 executable twin) -------------------------------

export type Order = {
  readonly id: number
  readonly price: number
  readonly seq: number
  readonly qty: number
}

/** Ask-side price-time priority: lower price first, then earlier sequence number (`SortedArray.askLeB`). */
export function askLe(a: Order, b: Order): boolean {
  return a.price < b.price || (a.price === b.price && a.seq <= b.seq)
}

/** Bid-side price-time priority: higher price first, then earlier sequence number (`SortedArray.bidLeB`). */
export function bidLe(a: Order, b: Order): boolean {
  return b.price < a.price || (a.price === b.price && a.seq <= b.seq)
}

/** FIFO-stable order-preserving insertion (`SortedArray.insertSorted`). */
export function insertSorted<T>(leB: (a: T, b: T) => boolean, x: T, list: readonly T[]): T[] {
  const out: T[] = []
  let inserted = false
  for (let i = 0; i < list.length; i++) {
    const y = list[i]!
    if (!inserted && !leB(y, x)) {
      out.push(x)
      inserted = true
    }
    out.push(y)
  }
  if (!inserted) out.push(x)
  return out
}

export function insertAsk(o: Order, asks: readonly Order[]): Order[] {
  return insertSorted(askLe, o, asks)
}

export function insertBid(o: Order, bids: readonly Order[]): Order[] {
  return insertSorted(bidLe, o, bids)
}

export function bestOrder(list: readonly Order[]): Order | undefined {
  return list[0]
}

export function popBest(list: readonly Order[]): [Order, Order[]] | undefined {
  if (list.length === 0) return undefined
  return [list[0]!, list.slice(1)]
}

export function removeFirst<T>(pred: (item: T) => boolean, list: readonly T[]): T[] {
  const idx = list.findIndex(pred)
  if (idx < 0) return list.slice()
  return [...list.slice(0, idx), ...list.slice(idx + 1)]
}

/** Computable adjacency sortedness check (`SortedArray.isSortedB`). */
export function isSorted<T>(leB: (a: T, b: T) => boolean, list: readonly T[]): boolean {
  for (let i = 0; i + 1 < list.length; i++) {
    if (!leB(list[i]!, list[i + 1]!)) return false
  }
  return true
}

/** Exact crossing check matching `SortedArray.crossing_iff_best_crosses`. */
export function booksCross(bids: readonly Order[], asks: readonly Order[]): boolean {
  const b0 = bestOrder(bids)
  const a0 = bestOrder(asks)
  return b0 !== undefined && a0 !== undefined && a0.price <= b0.price
}

// --- 2. Matching Engine Spec, Rule Construction & Verification --------------------------------------

export type OrderBookVariant =
  | 'valid'
  | 'lifo-bug'
  | 'crossed-book-bug'
  | 'missing-price-check-bug'
  | 'unsorted-insert-bug'
  | 'quantity-leak-bug'

export type OrderBookOpName = 'limitBid' | 'limitAsk' | 'cancelBestBid' | 'cancelBestAsk'

export const ORDER_BOOK_OP = {
  limitBid: 0,
  limitAsk: 1,
  cancelBestBid: 2,
  cancelBestAsk: 3,
} as const

export type OrderedBookSpec = {
  readonly name?: string
  /** Fixed book depth per side (`>= 2`, default `2`). */
  readonly capacity?: number
  /** Optional minimum price tick (`>= 1`, default `1`). */
  readonly tickSize?: number
  /** Include exact resting/executed/cancelled notional conservation laws (default `true`). */
  readonly trackNotional?: boolean
  /** Matching-engine implementation variant (default `'valid'`). */
  readonly variant?: OrderBookVariant
}

export type DecodedOrderBookStep = {
  readonly op: OrderBookOpName
  readonly price: number
  readonly qty: number
}

export type OrderBookCounterexample = {
  readonly violatedLaw: string
  readonly kind: 'invariant' | 'stepLaw'
  readonly steps: readonly DecodedOrderBookStep[]
  readonly rawTrace: readonly Record<string, number>[]
  readonly finalState: Record<string, number>
  readonly minimized: boolean
}

export type OrderedBookVerification = {
  readonly variant: OrderBookVariant
  readonly proven: boolean
  readonly checked: boolean
  readonly coreVerdict: Verdict
  readonly notionalVerdict?: Verdict
  readonly stepVerdict?: Verdict
  readonly counterexample?: OrderBookCounterexample
}

export type OrderedBookHandle = {
  readonly spec: Required<OrderedBookSpec>
  readonly rule: Rule<Record<string, Term>, Record<string, Term>, Record<string, Term>>
  readonly machine: Machine
  readonly coreLaws: readonly Law[]
  readonly notionalLaws: readonly Law[]
  readonly stepLaws: readonly StepLaw[]
  readonly lawByName: Readonly<Record<string, Law>>
  readonly stepLawByName: Readonly<Record<string, StepLaw>>
  verify(): OrderedBookVerification
  refute(opts?: {maxDepth?: number}): OrderBookCounterexample | null
  exportLean(snapshot?: {bids?: readonly Order[], asks?: readonly Order[], moduleName?: string}): string
}

function slotName(side: 'a' | 'b', field: 'P' | 'S' | 'Q', i: number): string {
  return `${side}${field}${i}`
}

function decodeOp(op: number): OrderBookOpName {
  if (op === 0) return 'limitBid'
  if (op === 1) return 'limitAsk'
  if (op === 2) return 'cancelBestBid'
  return 'cancelBestAsk'
}

/**
 * Builds a typed, kernel-verifiable price-time priority order-book matching engine backed by
 * `lean-kernel/foundations/SortedArray.lean`.
 */
export function orderedBook(inputSpec: OrderedBookSpec = {}): OrderedBookHandle {
  const capacity = inputSpec.capacity ?? 2
  if (!Number.isInteger(capacity) || capacity < 2 || capacity > 6) {
    throw new RangeError(`orderedBook: capacity must be an integer in 2..6 (got ${capacity})`)
  }
  const tickSize = inputSpec.tickSize ?? 1
  if (!Number.isInteger(tickSize) || tickSize < 1) {
    throw new RangeError(`orderedBook: tickSize must be a positive integer (got ${tickSize})`)
  }
  const spec: Required<OrderedBookSpec> = {
    name: inputSpec.name ?? `ordered-book-${inputSpec.variant ?? 'valid'}-cap${capacity}`,
    capacity,
    tickSize,
    trackNotional: inputSpec.trackNotional ?? true,
    variant: inputSpec.variant ?? 'valid',
  }

  const stateInit: Record<string, number> = {
    bCount: 0,
    aCount: 0,
    nextSeq: 0,
    bidSubQ: 0,
    bidFilledQ: 0,
    bidCancQ: 0,
    askSubQ: 0,
    askFilledQ: 0,
    askCancQ: 0,
    totalSubmittedQ: 0,
    totalMatchedQ: 0,
    totalCancelledQ: 0,
  }
  for (let i = 0; i < capacity; i++) {
    stateInit[slotName('b', 'P', i)] = 0
    stateInit[slotName('b', 'S', i)] = 0
    stateInit[slotName('b', 'Q', i)] = 0
    stateInit[slotName('a', 'P', i)] = 0
    stateInit[slotName('a', 'S', i)] = 0
    stateInit[slotName('a', 'Q', i)] = 0
  }
  if (spec.trackNotional) {
    stateInit.bidSubN = 0
    stateInit.bidFilledN = 0
    stateInit.bidCancN = 0
    stateInit.askSubN = 0
    stateInit.askFilledN = 0
    stateInit.askCancN = 0
  }

  const rBase = rule(spec.name)
    .inputs({op: nat, price: nat, qty: nat})
    .assume(({op, price, qty}) => {
      const base = all(op.atMost(3), price.atLeast(1), qty.atLeast(1))
      return tickSize > 1 ? base.and(price.onTick(tickSize)) : base
    })
    .state(stateInit)
    // Shared action flags (evaluated once per step by CDCL rather than duplicated across slot updates)
    .flags(env => {
      const e = env as Record<string, Term>
      const op = e.op!
      const price = e.price!
      const bCount = e.bCount!
      const aCount = e.aCount!
      const bP0 = e[slotName('b', 'P', 0)]!
      const aP0 = e[slotName('a', 'P', 0)]!

      const isBid = op.eq(ORDER_BOOK_OP.limitBid)
      const isAsk = op.eq(ORDER_BOOK_OP.limitAsk)
      const bidMatch: Cond =
        spec.variant === 'crossed-book-bug'
          ? lit(1).eq(0)
          : spec.variant === 'missing-price-check-bug'
            ? isBid.and(aCount.gt(0))
            : isBid.and(aCount.gt(0), price.atLeast(aP0))
      const askMatch: Cond =
        spec.variant === 'crossed-book-bug'
          ? lit(1).eq(0)
          : spec.variant === 'missing-price-check-bug'
            ? isAsk.and(bCount.gt(0))
            : isAsk.and(bCount.gt(0), price.atMost(bP0))
      const cancBid = op.eq(ORDER_BOOK_OP.cancelBestBid).and(bCount.gt(0))
      const cancAsk = op.eq(ORDER_BOOK_OP.cancelBestAsk).and(aCount.gt(0))

      const f: Record<string, Cond> = {
        isBid,
        isAsk,
        bidMatch,
        askMatch,
        cancBid,
        cancAsk,
      }
      for (let i = 0; i < capacity; i++) {
        const bPi = e[slotName('b', 'P', i)]!
        const aPi = e[slotName('a', 'P', i)]!
        f[`bPre${i}`] =
          spec.variant === 'lifo-bug'
            ? price.atLeast(bPi)
            : spec.variant === 'unsorted-insert-bug'
              ? lit(1).eq(0)
              : price.gt(bPi)
        f[`aPre${i}`] =
          spec.variant === 'lifo-bug'
            ? price.atMost(aPi)
            : spec.variant === 'unsorted-insert-bug'
              ? lit(1).eq(0)
              : price.lt(aPi)
      }
      return f
    })
    .flags(env => {
      const e = env as Record<string, unknown>
      const t = (n: string) => e[n] as Term
      const fl = (n: string) => e[n] as Cond
      const qty = t('qty')
      const bCount = t('bCount')
      const aCount = t('aCount')
      const bQ0 = t(slotName('b', 'Q', 0))
      const aQ0 = t(slotName('a', 'Q', 0))

      const bidIns = fl('isBid').and(fl('bidMatch').not(), bCount.lt(capacity))
      const bidRej = fl('isBid').and(fl('bidMatch').not(), bCount.atLeast(capacity))
      const askIns = fl('isAsk').and(fl('askMatch').not(), aCount.lt(capacity))
      const askRej = fl('isAsk').and(fl('askMatch').not(), aCount.atLeast(capacity))
      const fullAsk = qty.atLeast(aQ0)
      const fullBid = qty.atLeast(bQ0)
      const popAsk = fl('cancAsk').or(fl('bidMatch').and(fullAsk))
      const partAsk = fl('bidMatch').and(fullAsk.not())
      const popBid = fl('cancBid').or(fl('askMatch').and(fullBid))
      const partBid = fl('askMatch').and(fullBid.not())

      const f: Record<string, Cond> = {
        bidIns,
        bidRej,
        askIns,
        askRej,
        popAsk,
        partAsk,
        popBid,
        partBid,
      }
      const bidNotEarlier = (i: number): Cond => {
        if (i === 0) return yes
        const parts: Cond[] = []
        for (let j = 0; j < i; j++) parts.push(bCount.gt(j).and(fl(`bPre${j}`).not()))
        return all(...parts)
      }
      const askNotEarlier = (i: number): Cond => {
        if (i === 0) return yes
        const parts: Cond[] = []
        for (let j = 0; j < i; j++) parts.push(aCount.gt(j).and(fl(`aPre${j}`).not()))
        return all(...parts)
      }
      for (let i = 0; i < capacity; i++) {
        f[`bLand${i}`] = bidNotEarlier(i).and(bCount.eq(i).or(bCount.gt(i).and(fl(`bPre${i}`))))
        f[`aLand${i}`] = askNotEarlier(i).and(aCount.eq(i).or(aCount.gt(i).and(fl(`aPre${i}`))))
        if (i > 0) {
          f[`bShift${i}`] = bidNotEarlier(i).not().and(bCount.atLeast(i))
          f[`aShift${i}`] = askNotEarlier(i).not().and(aCount.atLeast(i))
        }
      }
      return f
    })
    .step(env => {
      const e = env as Record<string, unknown>
      const t = (n: string) => e[n] as Term
      const fl = (n: string) => e[n] as Cond

      const price = t('price')
      const qty = t('qty')
      const bCount = t('bCount')
      const aCount = t('aCount')
      const nextSeq = t('nextSeq')

      const bP = (i: number) => t(slotName('b', 'P', i))
      const bS = (i: number) => t(slotName('b', 'S', i))
      const bQ = (i: number) => t(slotName('b', 'Q', i))
      const aP = (i: number) => t(slotName('a', 'P', i))
      const aS = (i: number) => t(slotName('a', 'S', i))
      const aQ = (i: number) => t(slotName('a', 'Q', i))

      const isBid = fl('isBid')
      const isAsk = fl('isAsk')
      const bidMatch = fl('bidMatch')
      const askMatch = fl('askMatch')
      const cancBid = fl('cancBid')
      const cancAsk = fl('cancAsk')
      const bidIns = fl('bidIns')
      const bidRej = fl('bidRej')
      const askIns = fl('askIns')
      const askRej = fl('askRej')
      const popAsk = fl('popAsk')
      const partAsk = fl('partAsk')
      const popBid = fl('popBid')
      const partBid = fl('partBid')

      const fillAgainstAsk = when(partAsk, qty, aQ(0))
      const fillAgainstBid = when(partBid, qty, bQ(0))

      const updates: Record<string, Term> = {
        bCount: when(bidIns, bCount.plus(1), when(popBid, bCount.minus(1), bCount)),
        aCount: when(askIns, aCount.plus(1), when(popAsk, aCount.minus(1), aCount)),
        nextSeq: when(bidIns.or(askIns), nextSeq.plus(1), nextSeq),
        bidSubQ: when(bidIns, t('bidSubQ').plus(qty), t('bidSubQ')),
        bidFilledQ: when(askMatch, t('bidFilledQ').plus(fillAgainstBid), t('bidFilledQ')),
        bidCancQ: when(cancBid, t('bidCancQ').plus(bQ(0)), t('bidCancQ')),
        askSubQ: when(askIns, t('askSubQ').plus(qty), t('askSubQ')),
        askFilledQ: when(bidMatch, t('askFilledQ').plus(fillAgainstAsk), t('askFilledQ')),
        askCancQ: when(cancAsk, t('askCancQ').plus(aQ(0)), t('askCancQ')),
        totalSubmittedQ: when(isBid.or(isAsk), t('totalSubmittedQ').plus(qty), t('totalSubmittedQ')),
        totalMatchedQ:
          spec.variant === 'quantity-leak-bug'
            ? t('totalMatchedQ')
            : when(
                bidMatch,
                t('totalMatchedQ').plus(fillAgainstAsk),
                when(askMatch, t('totalMatchedQ').plus(fillAgainstBid), t('totalMatchedQ')),
              ),
        totalCancelledQ: when(
          cancBid,
          t('totalCancelledQ').plus(bQ(0)),
          when(
            cancAsk,
            t('totalCancelledQ').plus(aQ(0)),
            when(
              bidMatch.and(partAsk.not()),
              t('totalCancelledQ').plus(qty.minus(aQ(0))),
              when(
                askMatch.and(partBid.not()),
                t('totalCancelledQ').plus(qty.minus(bQ(0))),
                when(
                  bidRej.or(askRej),
                  t('totalCancelledQ').plus(qty),
                  t('totalCancelledQ'),
                ),
              ),
            ),
          ),
        ),
      }

      for (let i = 0; i < capacity; i++) {
        const lands = fl(`bLand${i}`)
        const popP = i + 1 < capacity ? when(bCount.gt(i + 1), bP(i + 1), 0) : lit(0)
        const popS = i + 1 < capacity ? when(bCount.gt(i + 1), bS(i + 1), 0) : lit(0)
        const popQ = i + 1 < capacity ? when(bCount.gt(i + 1), bQ(i + 1), 0) : lit(0)

        const insP = when(lands, price, i > 0 ? when(fl(`bShift${i}`), bP(i - 1), bP(i)) : bP(i))
        const insS = when(lands, nextSeq, i > 0 ? when(fl(`bShift${i}`), bS(i - 1), bS(i)) : bS(i))
        const insQ = when(lands, qty, i > 0 ? when(fl(`bShift${i}`), bQ(i - 1), bQ(i)) : bQ(i))

        updates[slotName('b', 'P', i)] = when(bidIns, insP, when(popBid, popP, bP(i)))
        updates[slotName('b', 'S', i)] = when(bidIns, insS, when(popBid, popS, bS(i)))
        updates[slotName('b', 'Q', i)] = when(
          bidIns,
          insQ,
          when(
            popBid,
            popQ,
            i === 0 ? when(partBid, bQ(0).minus(qty), bQ(0)) : bQ(i),
          ),
        )
      }

      for (let i = 0; i < capacity; i++) {
        const lands = fl(`aLand${i}`)
        const popP = i + 1 < capacity ? when(aCount.gt(i + 1), aP(i + 1), 0) : lit(0)
        const popS = i + 1 < capacity ? when(aCount.gt(i + 1), aS(i + 1), 0) : lit(0)
        const popQ = i + 1 < capacity ? when(aCount.gt(i + 1), aQ(i + 1), 0) : lit(0)

        const insP = when(lands, price, i > 0 ? when(fl(`aShift${i}`), aP(i - 1), aP(i)) : aP(i))
        const insS = when(lands, nextSeq, i > 0 ? when(fl(`aShift${i}`), aS(i - 1), aS(i)) : aS(i))
        const insQ = when(lands, qty, i > 0 ? when(fl(`aShift${i}`), aQ(i - 1), aQ(i)) : aQ(i))

        updates[slotName('a', 'P', i)] = when(askIns, insP, when(popAsk, popP, aP(i)))
        updates[slotName('a', 'S', i)] = when(askIns, insS, when(popAsk, popS, aS(i)))
        updates[slotName('a', 'Q', i)] = when(
          askIns,
          insQ,
          when(
            popAsk,
            popQ,
            i === 0 ? when(partAsk, aQ(0).minus(qty), aQ(0)) : aQ(i),
          ),
        )
      }

      if (spec.trackNotional) {
        updates.bidSubN = when(bidIns, t('bidSubN').plus(price.mul(qty)), t('bidSubN'))
        updates.bidFilledN = when(
          partBid,
          t('bidFilledN').plus(bP(0).mul(qty)),
          when(askMatch, t('bidFilledN').plus(bP(0).mul(bQ(0))), t('bidFilledN')),
        )
        updates.bidCancN = when(cancBid, t('bidCancN').plus(bP(0).mul(bQ(0))), t('bidCancN'))
        updates.askSubN = when(askIns, t('askSubN').plus(price.mul(qty)), t('askSubN'))
        updates.askFilledN = when(
          partAsk,
          t('askFilledN').plus(aP(0).mul(qty)),
          when(bidMatch, t('askFilledN').plus(aP(0).mul(aQ(0))), t('askFilledN')),
        )
        updates.askCancN = when(cancAsk, t('askCancN').plus(aP(0).mul(aQ(0))), t('askCancN'))
      }

      return updates
    })

  const typedRule = rBase as unknown as Rule<
    Record<string, Term>,
    Record<string, Term>,
    Record<string, Term>
  >

  const sumTerms = (ts: readonly Term[]): Term => {
    let acc = ts[0]!
    for (let i = 1; i < ts.length; i++) acc = acc.plus(ts[i]!)
    return acc
  }

  // --- Core state invariants (pure linear -> fast kernel proofs!) ---
  const coreLaws: Law[] = []

  coreLaws.push(
    typedRule.law('book-capacity-bounds', e =>
      all(e.bCount!.atMost(capacity), e.aCount!.atMost(capacity)),
    ),
  )

  coreLaws.push(
    typedRule.law('bid-left-packed', e => {
      const cs: Cond[] = []
      for (let i = 0; i < capacity; i++) {
        const active = e.bCount!.gt(i)
        cs.push(
          active.implies(
            all(
              e[slotName('b', 'P', i)]!.atLeast(1),
              e[slotName('b', 'Q', i)]!.atLeast(1),
              e[slotName('b', 'S', i)]!.lt(e.nextSeq!),
            ),
          ),
        )
        cs.push(
          active.not().implies(
            all(
              e[slotName('b', 'P', i)]!.eq(0),
              e[slotName('b', 'S', i)]!.eq(0),
              e[slotName('b', 'Q', i)]!.eq(0),
            ),
          ),
        )
      }
      return all(...cs)
    }),
  )

  coreLaws.push(
    typedRule.law('ask-left-packed', e => {
      const cs: Cond[] = []
      for (let i = 0; i < capacity; i++) {
        const active = e.aCount!.gt(i)
        cs.push(
          active.implies(
            all(
              e[slotName('a', 'P', i)]!.atLeast(1),
              e[slotName('a', 'Q', i)]!.atLeast(1),
              e[slotName('a', 'S', i)]!.lt(e.nextSeq!),
            ),
          ),
        )
        cs.push(
          active.not().implies(
            all(
              e[slotName('a', 'P', i)]!.eq(0),
              e[slotName('a', 'S', i)]!.eq(0),
              e[slotName('a', 'Q', i)]!.eq(0),
            ),
          ),
        )
      }
      return all(...cs)
    }),
  )

  coreLaws.push(
    typedRule.law('ask-price-time-priority', e => {
      const cs: Cond[] = []
      for (let i = 0; i + 1 < capacity; i++) {
        const pi = e[slotName('a', 'P', i)]!
        const pj = e[slotName('a', 'P', i + 1)]!
        const si = e[slotName('a', 'S', i)]!
        const sj = e[slotName('a', 'S', i + 1)]!
        cs.push(e.aCount!.gt(i + 1).implies(any(pi.lt(pj), pi.eq(pj).and(si.lt(sj)))))
      }
      return all(...cs)
    }),
  )

  coreLaws.push(
    typedRule.law('bid-price-time-priority', e => {
      const cs: Cond[] = []
      for (let i = 0; i + 1 < capacity; i++) {
        const pi = e[slotName('b', 'P', i)]!
        const pj = e[slotName('b', 'P', i + 1)]!
        const si = e[slotName('b', 'S', i)]!
        const sj = e[slotName('b', 'S', i + 1)]!
        cs.push(e.bCount!.gt(i + 1).implies(any(pj.lt(pi), pi.eq(pj).and(si.lt(sj)))))
      }
      return all(...cs)
    }),
  )

  coreLaws.push(
    typedRule.law('no-crossed-book', e =>
      e.bCount!.gt(0).and(e.aCount!.gt(0)).implies(e[slotName('b', 'P', 0)]!.lt(e[slotName('a', 'P', 0)]!)),
    ),
  )

  coreLaws.push(
    typedRule.law('bid-quantity-conservation', e => {
      const resting = sumTerms(
        Array.from({length: capacity}, (_, i) => when(e.bCount!.gt(i), e[slotName('b', 'Q', i)]!, 0)),
      )
      return e.bidSubQ!.eq(resting.plus(e.bidFilledQ!).plus(e.bidCancQ!))
    }),
  )

  coreLaws.push(
    typedRule.law('ask-quantity-conservation', e => {
      const resting = sumTerms(
        Array.from({length: capacity}, (_, i) => when(e.aCount!.gt(i), e[slotName('a', 'Q', i)]!, 0)),
      )
      return e.askSubQ!.eq(resting.plus(e.askFilledQ!).plus(e.askCancQ!))
    }),
  )

  coreLaws.push(
    typedRule.law('total-quantity-conservation', e => {
      const bidResting = sumTerms(
        Array.from({length: capacity}, (_, i) => when(e.bCount!.gt(i), e[slotName('b', 'Q', i)]!, 0)),
      )
      const askResting = sumTerms(
        Array.from({length: capacity}, (_, i) => when(e.aCount!.gt(i), e[slotName('a', 'Q', i)]!, 0)),
      )
      return e.totalSubmittedQ!.eq(
        bidResting.plus(askResting).plus(e.totalMatchedQ!.times(2)).plus(e.totalCancelledQ!),
      )
    }),
  )

  // --- Notional conservation laws (uses `E.prod` guarded by slot count) ---
  const notionalLaws: Law[] = []
  if (spec.trackNotional) {
    notionalLaws.push(
      typedRule.law('bid-notional-conservation', e => {
        const restingN = sumTerms(
          Array.from({length: capacity}, (_, i) =>
            when(e.bCount!.gt(i), e[slotName('b', 'P', i)]!.mul(e[slotName('b', 'Q', i)]!), 0),
          ),
        )
        return e.bidSubN!.eq(restingN.plus(e.bidFilledN!).plus(e.bidCancN!))
      }),
    )
    notionalLaws.push(
      typedRule.law('ask-notional-conservation', e => {
        const restingN = sumTerms(
          Array.from({length: capacity}, (_, i) =>
            when(e.aCount!.gt(i), e[slotName('a', 'P', i)]!.mul(e[slotName('a', 'Q', i)]!), 0),
          ),
        )
        return e.askSubN!.eq(restingN.plus(e.askFilledN!).plus(e.askCancN!))
      }),
    )
  }

  // --- StepLaws (best ask/bid monotonicity, FIFO head stability, execution limit-price protection) ---
  const stepLaws: StepLaw[] = [
    typedRule.stepLaw(
      'best-ask-insert-monotonic-fifo',
      (before, after) => {
        const p0 = before[slotName('a', 'P', 0)]!
        const s0 = before[slotName('a', 'S', 0)]!
        const p0After = after[slotName('a', 'P', 0)]!
        const s0After = after[slotName('a', 'S', 0)]!
        return p0After.atMost(p0).and(p0After.eq(p0).implies(s0After.eq(s0)))
      },
      before =>
        all(
          before.op!.eq(ORDER_BOOK_OP.limitAsk),
          before.aCount!.gt(0),
          before.aCount!.lt(capacity),
          before.bCount!.eq(0).or(before.price!.gt(before[slotName('b', 'P', 0)]!)),
        ),
    ),
    typedRule.stepLaw(
      'best-bid-insert-monotonic-fifo',
      (before, after) => {
        const p0 = before[slotName('b', 'P', 0)]!
        const s0 = before[slotName('b', 'S', 0)]!
        const p0After = after[slotName('b', 'P', 0)]!
        const s0After = after[slotName('b', 'S', 0)]!
        return p0After.atLeast(p0).and(p0After.eq(p0).implies(s0After.eq(s0)))
      },
      before =>
        all(
          before.op!.eq(ORDER_BOOK_OP.limitBid),
          before.bCount!.gt(0),
          before.bCount!.lt(capacity),
          before.aCount!.eq(0).or(before.price!.lt(before[slotName('a', 'P', 0)]!)),
        ),
    ),
    typedRule.stepLaw(
      'best-ask-pop-monotonic',
      (before, after) => {
        const p0 = before[slotName('a', 'P', 0)]!
        const s0 = before[slotName('a', 'S', 0)]!
        const p0After = after[slotName('a', 'P', 0)]!
        const s0After = after[slotName('a', 'S', 0)]!
        return any(p0.lt(p0After), p0.eq(p0After).and(s0.lt(s0After)))
      },
      before =>
        before.aCount!.atLeast(2).and(
          before.op!.eq(ORDER_BOOK_OP.cancelBestAsk).or(
            all(
              before.op!.eq(ORDER_BOOK_OP.limitBid),
              before.price!.atLeast(before[slotName('a', 'P', 0)]!),
              before.qty!.atLeast(before[slotName('a', 'Q', 0)]!),
            ),
          ),
        ),
    ),
    typedRule.stepLaw(
      'best-bid-pop-monotonic',
      (before, after) => {
        const p0 = before[slotName('b', 'P', 0)]!
        const s0 = before[slotName('b', 'S', 0)]!
        const p0After = after[slotName('b', 'P', 0)]!
        const s0After = after[slotName('b', 'S', 0)]!
        return any(p0After.lt(p0), p0.eq(p0After).and(s0.lt(s0After)))
      },
      before =>
        before.bCount!.atLeast(2).and(
          before.op!.eq(ORDER_BOOK_OP.cancelBestBid).or(
            all(
              before.op!.eq(ORDER_BOOK_OP.limitAsk),
              before.price!.atMost(before[slotName('b', 'P', 0)]!),
              before.qty!.atLeast(before[slotName('b', 'Q', 0)]!),
            ),
          ),
        ),
    ),
    typedRule.stepLaw('execution-limit-price-protection', (before, after) => {
      const executed = after.totalMatchedQ!.gt(before.totalMatchedQ!)
      const bidOk = before.op!.eq(ORDER_BOOK_OP.limitBid).implies(before[slotName('a', 'P', 0)]!.atMost(before.price!))
      const askOk = before.op!.eq(ORDER_BOOK_OP.limitAsk).implies(before.price!.atMost(before[slotName('b', 'P', 0)]!))
      return executed.implies(bidOk.and(askOk))
    }),
  ]

  const machine = typedRule.machine
  const lawByName: Record<string, Law> = Object.create(null)
  for (const l of [...coreLaws, ...notionalLaws]) lawByName[l.name] = l
  const stepLawByName: Record<string, StepLaw> = Object.create(null)
  for (const sl of stepLaws) stepLawByName[sl.name] = sl

  const toStepList = (trace: readonly Record<string, number>[]): DecodedOrderBookStep[] =>
    trace.map(req => ({
      op: decodeOp(req.op ?? 0),
      price: req.price ?? 0,
      qty: req.qty ?? 0,
    }))

  const canonicalActions = (): Record<string, number>[] => {
    const p1 = tickSize
    const p2 = tickSize * 2
    return [
      {op: 0, price: p1, qty: 1},
      {op: 0, price: p2, qty: 1},
      {op: 1, price: p1, qty: 1},
      {op: 1, price: p2, qty: 1},
      {op: 2, price: p1, qty: 1},
      {op: 3, price: p1, qty: 1},
    ]
  }

  const findInvariantBfsCounterexample = (law: Law, maxDepth: number): OrderBookCounterexample | null => {
    const it = interpret(machine)
    const actions = canonicalActions()
    type QueueNode = {state: State, trace: Record<string, number>[]}
    const queue: QueueNode[] = [{state: it.init({}), trace: []}]
    const visited = new Set<string>()
    let head = 0
    while (head < queue.length) {
      const node = queue[head++]!
      if (!evalC(law.holds, {}, node.state, machine)) {
        const minRes = minimizeRun(typedRule as never, law, {params: {}, trace: node.trace}, {ms: 1500})
        const rawTrace = minRes.trace.map(r => ({
          op: Number(r.op ?? 0),
          price: Number(r.price ?? 0),
          qty: Number(r.qty ?? 0),
        }))
        let st = it.init({})
        for (const req of rawTrace) st = it.step({}, st, req as Request)
        return {
          violatedLaw: law.name,
          kind: 'invariant',
          steps: toStepList(rawTrace),
          rawTrace,
          finalState: {...st.scalars},
          minimized: true,
        }
      }
      if (node.trace.length >= maxDepth) continue
      for (const act of actions) {
        const req = act as Request
        if (!allowed(machine, it, {}, node.state, req)) continue
        const nextSt = it.step({}, node.state, req)
        const nextTrace = [...node.trace, act]
        if (!evalC(law.holds, {}, nextSt, machine)) {
          const minRes = minimizeRun(typedRule as never, law, {params: {}, trace: nextTrace}, {ms: 1500})
          const rawTrace = minRes.trace.map(r => ({
            op: Number(r.op ?? 0),
            price: Number(r.price ?? 0),
            qty: Number(r.qty ?? 0),
          }))
          let st = it.init({})
          for (const r of rawTrace) st = it.step({}, st, r as Request)
          return {
            violatedLaw: law.name,
            kind: 'invariant',
            steps: toStepList(rawTrace),
            rawTrace,
            finalState: {...st.scalars},
            minimized: true,
          }
        }
        const key = `${nextSt.scalars.bCount}|${nextSt.scalars.aCount}|${nextSt.scalars.bP0}|${nextSt.scalars.bS0}|${nextSt.scalars.aP0}|${nextSt.scalars.aS0}|${nextSt.scalars.totalMatchedQ}`
        if (!visited.has(key) && visited.size < 2000) {
          visited.add(key)
          queue.push({state: nextSt, trace: nextTrace})
        }
      }
    }
    return null
  }

  const breaksStepLaw = (sl: StepLaw, trace: readonly Record<string, number>[]): State | null => {
    const it = interpret(machine)
    let st = it.init({})
    for (let i = 0; i < trace.length; i++) {
      const req = trace[i]! as Request
      if (!allowed(machine, it, {}, st, req)) return null
      const next = it.step({}, st, req)
      const combined: State = {
        scalars: {
          ...st.scalars,
          ...(req as Record<string, number>),
          ...Object.fromEntries(Object.entries(next.scalars).map(([k, v]) => [`${k}'`, v])),
        },
        maps: st.maps,
      }
      const whenHolds = !sl.when || (!Array.isArray(sl.when) && evalC(sl.when, {}, combined, machine))
      if (whenHolds && !evalC(sl.then, {}, combined, machine)) {
        return next
      }
      st = next
    }
    return null
  }

  const shrinkStepLawTrace = (
    sl: StepLaw,
    initial: readonly Record<string, number>[],
  ): {trace: Record<string, number>[], finalState: State} => {
    let cur = initial.map(r => ({...r}))
    let changed = true
    while (changed) {
      changed = false
      for (let i = cur.length - 1; i >= 0; i--) {
        const cand = [...cur.slice(0, i), ...cur.slice(i + 1)]
        if (cand.length > 0 && breaksStepLaw(sl, cand)) {
          cur = cand
          changed = true
          break
        }
      }
    }
    const minPrice = tickSize
    for (let i = 0; i < cur.length; i++) {
      for (const field of ['price', 'qty'] as const) {
        const orig = cur[i]![field]!
        const floor = field === 'price' ? minPrice : 1
        const cands = field === 'price'
          ? [minPrice, minPrice * 2, minPrice * 3].filter(v => v < orig)
          : [1, 2].filter(v => v < orig)
        for (const v of cands) {
          if (v < floor) continue
          const trial = cur.map((r, idx) => (idx === i ? {...r, [field]: v} : r))
          if (breaksStepLaw(sl, trial)) {
            cur = trial
            break
          }
        }
      }
    }
    const finalState = breaksStepLaw(sl, cur)!
    return {trace: cur, finalState}
  }

  const findStepLawCounterexample = (sl: StepLaw, maxDepth: number): OrderBookCounterexample | null => {
    const actions = canonicalActions()
    const it = interpret(machine)
    type QueueNode = {state: State, trace: Record<string, number>[]}
    const queue: QueueNode[] = [{state: it.init({}), trace: []}]
    const visited = new Set<string>()
    let head = 0
    while (head < queue.length) {
      const node = queue[head++]!
      if (node.trace.length >= maxDepth) continue
      for (const act of actions) {
        const nextTrace = [...node.trace, act]
        if (breaksStepLaw(sl, nextTrace)) {
          const shrunk = shrinkStepLawTrace(sl, nextTrace)
          return {
            violatedLaw: sl.name,
            kind: 'stepLaw',
            steps: toStepList(shrunk.trace),
            rawTrace: shrunk.trace,
            finalState: {...shrunk.finalState.scalars},
            minimized: true,
          }
        }
        const req = act as Request
        if (!allowed(machine, it, {}, node.state, req)) continue
        const nextSt = it.step({}, node.state, req)
        const key = `${nextSt.scalars.bCount}|${nextSt.scalars.aCount}|${nextSt.scalars.bP0}|${nextSt.scalars.bS0}|${nextSt.scalars.aP0}|${nextSt.scalars.aS0}|${nextSt.scalars.totalMatchedQ}`
        if (!visited.has(key) && visited.size < 2000) {
          visited.add(key)
          queue.push({state: nextSt, trace: nextTrace})
        }
      }
    }
    return null
  }

  const refute = (opts?: {maxDepth?: number}): OrderBookCounterexample | null => {
    const maxDepth = opts?.maxDepth ?? 6
    const allStateLaws = [...coreLaws, ...notionalLaws]
    // 1. Symbolic BMC (`findBoundedRun`) across all state laws at once + 1-minimal shrinking (`minimizeRun`).
    const bmc = findBoundedRun(machine, allStateLaws, {depth: maxDepth, ms: 1500})
    if (bmc) {
      const violated = lawByName[bmc.law] ?? allStateLaws[0]!
      const minRes = minimizeRun(
        typedRule as never,
        violated,
        {params: bmc.params, trace: bmc.trace as unknown as Record<string, number>[]},
        {ms: 1500},
      )
      const rawTrace = minRes.trace.map(r => ({
        op: Number(r.op ?? 0),
        price: Number(r.price ?? 0),
        qty: Number(r.qty ?? 0),
      }))
      const it = interpret(machine)
      let st = it.init({})
      for (const req of rawTrace) st = it.step({}, st, req as Request)
      return {
        violatedLaw: violated.name,
        kind: 'invariant',
        steps: toStepList(rawTrace),
        rawTrace,
        finalState: {...st.scalars},
        minimized: true,
      }
    }
    // Fallback when machine includes `E.prod` (outside linear `bmcFits`): concrete shortest-trace BFS + `minimizeRun`.
    for (const law of allStateLaws) {
      const bfsCe = findInvariantBfsCounterexample(law, maxDepth)
      if (bfsCe) return bfsCe
    }
    // 2. Concrete shortest-trace BFS + 1-minimal shrinking for StepLaw violations.
    for (const sl of stepLaws) {
      const ce = findStepLawCounterexample(sl, maxDepth)
      if (ce) return ce
    }
    return null
  }

  const verify = (): OrderedBookVerification => {
    // `proveSteps` proves and kernel-checks both `coreLaws` and `stepLaws` in a single pass.
    const stepVerdict = proveSteps(typedRule as never, coreLaws, stepLaws, {search: false})
    if (!(stepVerdict.proven && stepVerdict.checked)) {
      const ce = refute() ?? undefined
      return {
        variant: spec.variant,
        proven: false,
        checked: false,
        coreVerdict: stepVerdict,
        stepVerdict,
        counterexample: ce,
      }
    }

    let notionalVerdict: Verdict | undefined
    if (notionalLaws.length > 0) {
      const packAndNotional = [coreLaws[0]!, coreLaws[1]!, coreLaws[2]!, ...notionalLaws]
      notionalVerdict = proveRule(typedRule as never, packAndNotional, {search: false})
      if (!(notionalVerdict.proven && notionalVerdict.checked)) {
        const ce = refute() ?? undefined
        return {
          variant: spec.variant,
          proven: false,
          checked: false,
          coreVerdict: stepVerdict,
          notionalVerdict,
          stepVerdict,
          counterexample: ce,
        }
      }
    }

    return {
      variant: spec.variant,
      proven: true,
      checked: true,
      coreVerdict: stepVerdict,
      notionalVerdict,
      stepVerdict,
    }
  }

  const exportLean = (snapshot?: {
    bids?: readonly Order[]
    asks?: readonly Order[]
    moduleName?: string
  }): string =>
    exportOrderedBookLean({
      moduleName: snapshot?.moduleName ?? 'OrderedBookExport',
      bids: snapshot?.bids ?? [
        {id: 10, price: 99, seq: 1, qty: 40},
        {id: 11, price: 99, seq: 3, qty: 20},
        {id: 12, price: 98, seq: 2, qty: 15},
      ],
      asks: snapshot?.asks ?? [
        {id: 20, price: 100, seq: 1, qty: 50},
        {id: 21, price: 100, seq: 4, qty: 25},
        {id: 22, price: 101, seq: 2, qty: 10},
      ],
    })

  return {
    spec,
    rule: typedRule,
    machine,
    coreLaws,
    notionalLaws,
    stepLaws,
    lawByName,
    stepLawByName,
    verify,
    refute,
    exportLean,
  }
}

// --- 3. Lean 4.37.1 Export Citing `lean-kernel/foundations/SortedArray.lean` ------------------------

function formatLeanOrder(o: Order): string {
  return `⟨${o.id}, ${o.price}, ${o.seq}, ${o.qty}⟩`
}

/**
 * Generates a self-contained Lean 4.37.1 module importing `foundations.SortedArray` that
 * proves sortedness, FIFO insert/pop preservation, and global no-crossed-book lifting
 * (via `GdpFoundations.SortedArray.crossing_iff_best_crosses` and `decide +kernel`).
 */
export function exportOrderedBookLean(opts: {
  moduleName?: string
  bids: readonly Order[]
  asks: readonly Order[]
}): string {
  const ns = opts.moduleName ?? 'OrderedBookExport'
  if (!isSorted(bidLe, opts.bids)) {
    throw new Error('exportOrderedBookLean: bids snapshot is not sorted under bidLe')
  }
  if (!isSorted(askLe, opts.asks)) {
    throw new Error('exportOrderedBookLean: asks snapshot is not sorted under askLe')
  }
  if (booksCross(opts.bids, opts.asks)) {
    throw new Error('exportOrderedBookLean: bids and asks snapshots cross')
  }

  const bidsLit = `[${opts.bids.map(formatLeanOrder).join(', ')}]`
  const asksLit = `[${opts.asks.map(formatLeanOrder).join(', ')}]`
  const hasBoth = opts.bids.length > 0 && opts.asks.length > 0
  const bestBidLit = hasBoth ? formatLeanOrder(opts.bids[0]!) : ''
  const bestAskLit = hasBoth ? formatLeanOrder(opts.asks[0]!) : ''

  const lines: string[] = [
    `import foundations.SortedArray`,
    ``,
    `/-!`,
    `# ${ns}: Exported Price-Time Priority Order-Book Proof`,
    `Backed by \`GdpFoundations.SortedArray\` (Lean 4.37.1 Core only, complete kernel proof, standard axioms).`,
    `-/`,
    ``,
    `namespace ${ns}`,
    `open GdpFoundations.SortedArray`,
    ``,
    `def exportedBids : List Order := ${bidsLit}`,
    `def exportedAsks : List Order := ${asksLit}`,
    ``,
    `theorem exportedBids_sorted : Sorted bidLe exportedBids :=`,
    `  isSortedB_sound bidLeB_iff bidLe_trans (by decide +kernel)`,
    ``,
    `theorem exportedAsks_sorted : Sorted askLe exportedAsks :=`,
    `  isSortedB_sound askLeB_iff askLe_trans (by decide +kernel)`,
    ``,
    `theorem insertBid_keeps_priority (o : Order) : Sorted bidLe (insertBid o exportedBids) :=`,
    `  insertBid_preserves_priority o exportedBids_sorted`,
    ``,
    `theorem insertAsk_keeps_priority (o : Order) : Sorted askLe (insertAsk o exportedAsks) :=`,
    `  insertAsk_preserves_priority o exportedAsks_sorted`,
    ``,
    `theorem popBest_ask_keeps_priority :`,
    `    ∀ a t, popBest exportedAsks = some (a, t) → Sorted askLe t ∧ ∀ y ∈ t, askLe a y :=`,
    `  fun _ _ h => popBest_preserves_sorted exportedAsks_sorted h`,
    ``,
    `theorem global_no_crossing_of_top_uncrossed`,
    `    {bids asks : List Order} {b0 a0 : Order}`,
    `    (hbids : Sorted bidLe bids) (hasks : Sorted askLe asks)`,
    `    (hb0 : best? bids = some b0) (ha0 : best? asks = some a0)`,
    `    (htop : b0.price < a0.price) :`,
    `    ∀ b ∈ bids, ∀ a ∈ asks, b.price < a.price := by`,
    `  intro b hb a ha`,
    `  have hnc : ¬ (∃ b' ∈ bids, ∃ a' ∈ asks, a'.price ≤ b'.price) := by`,
    `    intro hex`,
    `    have hle := (crossing_iff_best_crosses hbids hasks hb0 ha0).mp hex`,
    `    omega`,
    `  by_cases hlt : b.price < a.price`,
    `  · exact hlt`,
    `  · exact absurd ⟨b, hb, a, ha, by omega⟩ hnc`,
  ]

  if (hasBoth) {
    lines.push(
      ``,
      `theorem exportedBook_no_crossing :`,
      `    ∀ b ∈ exportedBids, ∀ a ∈ exportedAsks, b.price < a.price :=`,
      `  global_no_crossing_of_top_uncrossed exportedBids_sorted exportedAsks_sorted`,
      `    (show best? exportedBids = some ${bestBidLit} from rfl)`,
      `    (show best? exportedAsks = some ${bestAskLit} from rfl)`,
      `    (by decide +kernel)`,
    )
  }

  lines.push(
    ``,
    `end ${ns}`,
    ``,
    `#print axioms ${ns}.exportedBids_sorted`,
    `#print axioms ${ns}.exportedAsks_sorted`,
    `#print axioms ${ns}.insertBid_keeps_priority`,
    `#print axioms ${ns}.insertAsk_keeps_priority`,
    `#print axioms ${ns}.popBest_ask_keeps_priority`,
    `#print axioms ${ns}.global_no_crossing_of_top_uncrossed`,
  )
  if (hasBoth) {
    lines.push(`#print axioms ${ns}.exportedBook_no_crossing`)
  }
  lines.push(``)
  return lines.join('\n')
}
