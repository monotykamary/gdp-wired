import {describe, expect, test} from 'bun:test'
import {
  type Order,
  ORDER_BOOK_OP,
  askLe,
  bestOrder,
  bidLe,
  booksCross,
  exportOrderedBookLean,
  insertAsk,
  insertBid,
  isSorted,
  orderedBook,
  popBest,
  removeFirst,
} from './ordered-book.ts'
import {type Request, evalC, interpret} from './machine.ts'

describe('SortedArray.lean reference primitives', () => {
  test('insertAsk / insertBid preserve price-time FIFO ordering and popBest/removeFirst keep sortedness', () => {
    let asks: Order[] = []
    asks = insertAsk({id: 1, price: 101, seq: 1, qty: 10}, asks)
    asks = insertAsk({id: 2, price: 100, seq: 2, qty: 20}, asks)
    asks = insertAsk({id: 3, price: 100, seq: 5, qty: 15}, asks)
    expect(isSorted(askLe, asks)).toBe(true)
    expect(asks.map(o => o.id)).toEqual([2, 3, 1]) // FIFO tie-break at price 100

    const popped = popBest(asks)
    expect(popped).toBeDefined()
    expect(popped![0].id).toBe(2)
    expect(isSorted(askLe, popped![1])).toBe(true)

    const removed = removeFirst(o => o.id === 3, asks)
    expect(isSorted(askLe, removed)).toBe(true)
    expect(removed.map(o => o.id)).toEqual([2, 1])

    let bids: Order[] = []
    bids = insertBid({id: 10, price: 98, seq: 1, qty: 5}, bids)
    bids = insertBid({id: 11, price: 99, seq: 2, qty: 8}, bids)
    bids = insertBid({id: 12, price: 99, seq: 4, qty: 6}, bids)
    expect(isSorted(bidLe, bids)).toBe(true)
    expect(bids.map(o => o.id)).toEqual([11, 12, 10]) // higher price first, FIFO at price 99
    expect(bestOrder(bids)?.id).toBe(11)
  })

  test('booksCross agrees with pairwise crossing predicate (crossing_iff_best_crosses)', () => {
    const cases: {bids: Order[], asks: Order[]}[] = [
      {
        bids: [
          {id: 1, price: 99, seq: 1, qty: 10},
          {id: 2, price: 98, seq: 2, qty: 10},
        ],
        asks: [
          {id: 3, price: 100, seq: 1, qty: 10},
          {id: 4, price: 102, seq: 2, qty: 10},
        ],
      },
      {
        bids: [
          {id: 1, price: 100, seq: 1, qty: 10},
          {id: 2, price: 95, seq: 2, qty: 10},
        ],
        asks: [
          {id: 3, price: 100, seq: 1, qty: 10},
          {id: 4, price: 101, seq: 2, qty: 10},
        ],
      },
      {
        bids: [{id: 1, price: 105, seq: 1, qty: 10}],
        asks: [{id: 2, price: 101, seq: 1, qty: 10}],
      },
      {bids: [], asks: [{id: 2, price: 101, seq: 1, qty: 10}]},
    ]
    for (const c of cases) {
      expect(isSorted(bidLe, c.bids)).toBe(true)
      expect(isSorted(askLe, c.asks)).toBe(true)
      const pairwise = c.bids.some(b => c.asks.some(a => a.price <= b.price))
      expect(booksCross(c.bids, c.asks)).toBe(pairwise)
    }
  })
})

describe('orderedBook kernel-checked matching-engine proofs', () => {
  test('proves all price-time priority, no-crossed-book, conservation, notional, and step-law invariants (cap 2)', () => {
    const book = orderedBook({variant: 'valid', capacity: 2, trackNotional: true})
    const res = book.verify()
    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
    expect(res.coreVerdict.proven).toBe(true)
    expect(res.coreVerdict.checked).toBe(true)
    expect(res.notionalVerdict?.proven).toBe(true)
    expect(res.notionalVerdict?.checked).toBe(true)
    expect(res.stepVerdict?.proven).toBe(true)
    expect(res.stepVerdict?.checked).toBe(true)
    expect(res.counterexample).toBeUndefined()
  }, 60_000)

  test('proves deeper book (capacity 3)', () => {
    const deep = orderedBook({variant: 'valid', capacity: 3, trackNotional: true})
    const rDeep = deep.verify()
    expect(rDeep.proven).toBe(true)
    expect(rDeep.checked).toBe(true)
  }, 60_000)

  test('proves tick-constrained book (tickSize 5)', () => {
    const ticked = orderedBook({variant: 'valid', capacity: 2, tickSize: 5, trackNotional: true})
    const rTick = ticked.verify()
    expect(rTick.proven).toBe(true)
    expect(rTick.checked).toBe(true)
  }, 60_000)

  test('differential conformance: machine interpreter matches SortedArray reference step-by-step', () => {
    const book = orderedBook({variant: 'valid', capacity: 3, trackNotional: true})
    const it = interpret(book.machine)
    let st = it.init({})
    let refBids: Order[] = []
    let refAsks: Order[] = []
    let nextSeq = 0

    const trace: {op: number, price: number, qty: number}[] = [
      {op: ORDER_BOOK_OP.limitAsk, price: 102, qty: 10},
      {op: ORDER_BOOK_OP.limitAsk, price: 100, qty: 20},
      {op: ORDER_BOOK_OP.limitAsk, price: 100, qty: 15}, // FIFO tie at 100
      {op: ORDER_BOOK_OP.limitBid, price: 99, qty: 8},
      {op: ORDER_BOOK_OP.limitBid, price: 100, qty: 5},  // partial fill against best ask (100, seq 1)
      {op: ORDER_BOOK_OP.limitBid, price: 101, qty: 20}, // full fill best ask (15 remaining), IOC 5
      {op: ORDER_BOOK_OP.cancelBestAsk, price: 1, qty: 1}, // cancel ask (100, seq 2)
      {op: ORDER_BOOK_OP.cancelBestBid, price: 1, qty: 1}, // cancel bid (99, seq 3)
    ]

    for (const req of trace) {
      st = it.step({}, st, req as Request)
      // Mirror on reference SortedArray
      if (req.op === ORDER_BOOK_OP.limitBid) {
        const bestA = bestOrder(refAsks)
        if (bestA && req.price >= bestA.price) {
          if (req.qty >= bestA.qty) refAsks = popBest(refAsks)![1]
          else refAsks = [{...bestA, qty: bestA.qty - req.qty}, ...refAsks.slice(1)]
        } else if (refBids.length < 3) {
          refBids = insertBid({id: nextSeq, price: req.price, seq: nextSeq, qty: req.qty}, refBids)
          nextSeq++
        }
      } else if (req.op === ORDER_BOOK_OP.limitAsk) {
        const bestB = bestOrder(refBids)
        if (bestB && req.price <= bestB.price) {
          if (req.qty >= bestB.qty) refBids = popBest(refBids)![1]
          else refBids = [{...bestB, qty: bestB.qty - req.qty}, ...refBids.slice(1)]
        } else if (refAsks.length < 3) {
          refAsks = insertAsk({id: nextSeq, price: req.price, seq: nextSeq, qty: req.qty}, refAsks)
          nextSeq++
        }
      } else if (req.op === ORDER_BOOK_OP.cancelBestBid && refBids.length > 0) {
        refBids = popBest(refBids)![1]
      } else if (req.op === ORDER_BOOK_OP.cancelBestAsk && refAsks.length > 0) {
        refAsks = popBest(refAsks)![1]
      }

      expect(st.scalars.bCount).toBe(refBids.length)
      expect(st.scalars.aCount).toBe(refAsks.length)
      expect(isSorted(bidLe, refBids)).toBe(true)
      expect(isSorted(askLe, refAsks)).toBe(true)
      expect(booksCross(refBids, refAsks)).toBe(false)
      for (let i = 0; i < refBids.length; i++) {
        expect(st.scalars[`bP${i}`]).toBe(refBids[i]!.price)
        expect(st.scalars[`bS${i}`]).toBe(refBids[i]!.seq)
        expect(st.scalars[`bQ${i}`]).toBe(refBids[i]!.qty)
      }
      for (let i = 0; i < refAsks.length; i++) {
        expect(st.scalars[`aP${i}`]).toBe(refAsks[i]!.price)
        expect(st.scalars[`aS${i}`]).toBe(refAsks[i]!.seq)
        expect(st.scalars[`aQ${i}`]).toBe(refAsks[i]!.qty)
      }
    }
  })
})

describe('broken matching-engine variants refuted with minimized counterexample traces', () => {
  test('refutes LIFO tie-breaking bug with minimized 2-step counterexample', () => {
    const book = orderedBook({variant: 'lifo-bug', capacity: 2, trackNotional: false})
    const res = book.verify()
    expect(res.proven).toBe(false)
    expect(res.checked).toBe(false)
    expect(res.counterexample).toBeDefined()
    const ce = res.counterexample!
    expect(ce.minimized).toBe(true)
    expect(ce.violatedLaw).toMatch(/price-time-priority/)
    expect(ce.steps.length).toBe(2)

    // Replay confirms the counterexample actually breaks the violated law on the real machine
    const law = book.lawByName[ce.violatedLaw]!
    const it = interpret(book.machine)
    let st = it.init({})
    for (const req of ce.rawTrace) st = it.step({}, st, req as Request)
    expect(evalC(law.holds, {}, st, book.machine)).toBe(false)
  }, 20_000)

  test('refutes crossed-book bug with minimized 2-step counterexample', () => {
    const book = orderedBook({variant: 'crossed-book-bug', capacity: 2, trackNotional: false})
    const res = book.verify()
    expect(res.proven).toBe(false)
    expect(res.counterexample).toBeDefined()
    const ce = res.counterexample!
    expect(ce.violatedLaw).toBe('no-crossed-book')
    expect(ce.minimized).toBe(true)
    expect(ce.steps.length).toBe(2)

    const law = book.lawByName['no-crossed-book']!
    const it = interpret(book.machine)
    let st = it.init({})
    for (const req of ce.rawTrace) st = it.step({}, st, req as Request)
    expect(evalC(law.holds, {}, st, book.machine)).toBe(false)
  }, 20_000)

  test('refutes missing-price-check bug with minimized 2-step step-law counterexample', () => {
    const book = orderedBook({variant: 'missing-price-check-bug', capacity: 2, trackNotional: false})
    const res = book.verify()
    expect(res.proven).toBe(false)
    expect(res.counterexample).toBeDefined()
    const ce = res.counterexample!
    expect(ce.violatedLaw).toBe('execution-limit-price-protection')
    expect(ce.kind).toBe('stepLaw')
    expect(ce.minimized).toBe(true)
    expect(ce.steps.length).toBe(2)
  }, 30_000)

  test('refutes unsorted-insert bug with minimized 2-step counterexample', () => {
    const book = orderedBook({variant: 'unsorted-insert-bug', capacity: 2, trackNotional: false})
    const res = book.verify()
    expect(res.proven).toBe(false)
    expect(res.counterexample).toBeDefined()
    const ce = res.counterexample!
    expect(ce.violatedLaw).toMatch(/price-time-priority/)
    expect(ce.minimized).toBe(true)
    expect(ce.steps.length).toBe(2)
  }, 20_000)

  test('refutes quantity-leak bug with minimized 2-step counterexample', () => {
    const book = orderedBook({variant: 'quantity-leak-bug', capacity: 2, trackNotional: false})
    const res = book.verify()
    expect(res.proven).toBe(false)
    expect(res.counterexample).toBeDefined()
    const ce = res.counterexample!
    expect(ce.violatedLaw).toBe('total-quantity-conservation')
    expect(ce.minimized).toBe(true)
    expect(ce.steps.length).toBe(2)
  }, 20_000)
})

describe('Lean 4.37.1 export citing SortedArray.lean', () => {
  test('emits sorry-free Lean proof referencing SortedArray theorems and rejects invalid snapshots', () => {
    const book = orderedBook({variant: 'valid', capacity: 2})
    const lean = book.exportLean({moduleName: 'TradingBookExport'})
    expect(lean).toContain('import foundations.SortedArray')
    expect(lean).toContain('open GdpFoundations.SortedArray')
    expect(lean).toContain('crossing_iff_best_crosses')
    expect(lean).toContain('insertAsk_preserves_priority')
    expect(lean).toContain('insertBid_preserves_priority')
    expect(lean).toContain('popBest_preserves_sorted')
    expect(lean).toContain('decide +kernel')
    expect(lean).toContain('#print axioms TradingBookExport.exportedBook_no_crossing')
    expect(lean).not.toContain('sorry')

    // Rejects unsorted or crossed snapshots fail-closed
    expect(() =>
      exportOrderedBookLean({
        bids: [
          {id: 1, price: 98, seq: 1, qty: 10},
          {id: 2, price: 99, seq: 2, qty: 10},
        ],
        asks: [],
      }),
    ).toThrow(/not sorted/)

    expect(() =>
      exportOrderedBookLean({
        bids: [{id: 1, price: 100, seq: 1, qty: 10}],
        asks: [{id: 2, price: 100, seq: 2, qty: 10}],
      }),
    ).toThrow(/cross/)
  })
})
