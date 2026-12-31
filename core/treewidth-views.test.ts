import {describe, expect, test} from 'bun:test'
import {bitIntersection, bitIntersects} from './bitsets.ts'
import {canonicalizeCube} from './symmetry-canon.ts'
import {
  type FactoredLiteral,
  type ViewPlaceInfo,
  buildIncidenceGraph,
  computeTreeDecomposition,
  enumerateFactoredCubes,
  planFactoredSubViews,
  verifyTreeDecomposition,
} from './treewidth-views.ts'

describe('core/treewidth-views: incidence graph, tree decompositions, and factored cube search', () => {
  test('computes exact treewidth 1 and cut-vertices on chain and star views', () => {
    // 5-key chain: 0 - 1 - 2 - 3 - 4 (treewidth = 1, cut vertices = 1, 2, 3)
    const chainEdges = [
      {id: 0, reads: [0, 1]},
      {id: 1, reads: [1, 2]},
      {id: 2, reads: [2, 3]},
      {id: 3, reads: [3, 4]},
    ]
    const gChain = buildIncidenceGraph(5, chainEdges)
    expect(gChain.cutVertices).toEqual([1, 2, 3])
    expect(gChain.components).toEqual([[0, 1, 2, 3, 4]])

    const tdChain = computeTreeDecomposition(5, chainEdges)
    expect(tdChain.treewidth).toBe(1)
    expect(tdChain.bags.length).toBe(4)
    expect(verifyTreeDecomposition(tdChain, chainEdges)).toBe(true)

    // 5-key star centered at cut-vertex 0 (e.g. Owner[k, n1], Table[k, n2], Transfer[k, n3], Locked[k, n4]):
    const starEdges = [
      {id: 0, reads: [0, 1]},
      {id: 1, reads: [0, 2]},
      {id: 2, reads: [0, 3]},
      {id: 3, reads: [0, 4]},
    ]
    const tdStar = computeTreeDecomposition(5, starEdges)
    expect(tdStar.treewidth).toBe(1)
    expect(tdStar.cutVertices).toEqual([0])
    expect(verifyTreeDecomposition(tdStar, starEdges)).toBe(true)
    // Every leaf key 1..4 is private to its own bag!
    expect(tdStar.bagPrivateKeys.filter(pk => pk.length > 0).length).toBe(4)
  })

  test('computes exact treewidth 2 on a 5-cycle and series-parallel graphs', () => {
    const cycle5 = [
      {id: 0, reads: [0, 1]},
      {id: 1, reads: [1, 2]},
      {id: 2, reads: [2, 3]},
      {id: 3, reads: [3, 4]},
      {id: 4, reads: [4, 0]},
    ]
    const td = computeTreeDecomposition(5, cycle5)
    expect(td.treewidth).toBe(2)
    expect(td.cutVertices).toEqual([])
    expect(verifyTreeDecomposition(td, cycle5)).toBe(true)
  })

  test('handles high-arity 3-ary/4-ary relation hyperedges with valid running intersection', () => {
    // 5 keys: Pend(p=0, sw0=1, sw1=2), T(src=1, x=2, y=3), Dom(src=1, z=4)
    const hyper = [
      {id: 0, reads: [0, 1, 2]},
      {id: 1, reads: [1, 2, 3]},
      {id: 2, reads: [1, 4]},
    ]
    const td = computeTreeDecomposition(5, hyper)
    expect(td.treewidth).toBe(2) // max bag size 3!
    expect(td.cutVertices).toEqual([1])
    expect(verifyTreeDecomposition(td, hyper)).toBe(true)
  })

  test('planFactoredSubViews decomposes wide >96-literal views preserving cut-vertex bridges', () => {
    // Wide 5-key view with 4 relations totaling 140 literals (> 96 cap), joined at cut-vertex 0 (key k).
    const places: ViewPlaceInfo[] = [
      {id: 0, map: 'Owner', reads: [0, 1], litEstimate: 30},
      {id: 1, map: 'Table', reads: [0, 2], litEstimate: 40},
      {id: 2, map: 'Transfer', reads: [0, 3], litEstimate: 35},
      {id: 3, map: 'Epoch', reads: [0, 4], litEstimate: 35},
    ]
    const plans = planFactoredSubViews(5, places, 96)
    expect(plans.length).toBeGreaterThan(0)
    // Every bag and every cut-vertex separator bridge fits cleanly within 96 literals!
    expect(plans.every(p => p.litEstimate <= 96)).toBe(true)
    // Must include cross-relation pairs sharing cut-vertex 0 (e.g. Owner + Transfer)!
    const hasOwnerTransfer = plans.some(p => p.maps.includes('Owner') && p.maps.includes('Transfer'))
    expect(hasOwnerTransfer).toBe(true)
  })

  test('enumerateFactoredCubes matches brute-force minimal cube enumeration 100% exactly while pruning heavily', () => {
    // Synthetic 4-key star/chain view: 24 literals, 64 rows, with known minimal cubes covering all 4 keys.
    const numKeys = 4
    const keySorts = ['Node', 'Node', 'Node', 'Epoch']
    const numRows = 64
    const W = Math.ceil(numRows / 32)

    // Deterministic synthetic literal bitsets.
    const mkBits = (pred: (r: number) => boolean): Uint32Array => {
      const b = new Uint32Array(W)
      for (let r = 0; r < numRows; r++) if (pred(r)) b[r >> 5]! |= 1 << (r & 31)
      return b
    }

    const specs: {id: string, tag: string, reads: number[], state: boolean, pred: (r: number) => boolean}[] = [
      {id: 'a0', tag: 'R0=1', reads: [0, 3], state: true, pred: r => (r & 1) === 1},
      {id: 'a1', tag: 'R0=0', reads: [0, 3], state: true, pred: r => (r & 1) === 0},
      {id: 'b0', tag: 'R1=1', reads: [1, 3], state: true, pred: r => (r & 2) === 2},
      {id: 'b1', tag: 'R1=0', reads: [1, 3], state: true, pred: r => (r & 2) === 0},
      {id: 'c0', tag: 'R2=1', reads: [2, 3], state: true, pred: r => (r & 4) === 4},
      {id: 'c1', tag: 'R2=0', reads: [2, 3], state: true, pred: r => (r & 4) === 0},
      // Forbidden triple: (r&1)==1 && (r&2)==2 && (r&4)==4 -> make it impossible on a subset!
      {id: 'd0', tag: 'Held=1', reads: [0], state: true, pred: r => (r & 3) !== 3},
      {id: 'd1', tag: 'Held=1', reads: [1], state: true, pred: r => (r & 6) !== 6},
      {id: 'd2', tag: 'Held=1', reads: [2], state: true, pred: r => (r & 5) !== 5},
      {id: 'e0', tag: 'Tag=1', reads: [0, 3], state: true, pred: r => (r & 7) !== 7},
      {id: 'e1', tag: 'Tag=1', reads: [1, 3], state: true, pred: r => (r & 7) !== 6},
      {id: 'e2', tag: 'Tag=1', reads: [2, 3], state: true, pred: r => (r & 7) !== 5},
      {id: 'f0', tag: 'Extra=1', reads: [3], state: true, pred: r => r < 32},
      {id: 'f1', tag: 'Extra=0', reads: [3], state: true, pred: r => r >= 32},
    ]

    const lits: FactoredLiteral[] = specs.map(s => ({
      id: s.id,
      reads: s.reads,
      bits: mkBits(s.pred),
      state: s.state,
    }))
    const canon = (ls: readonly number[]) => canonicalizeCube(keySorts, ls.map(i => ({tag: specs[i]!.tag, args: specs[i]!.reads})))

    // Brute-force reference DFS (same logic as core/infer.ts).
    const bfSeen = new Set<string>()
    const bfCubes: number[][] = []
    const none = (ls: number[]) => !bitIntersects(ls.map(i => lits[i]!.bits))
    const bfDfs = (from: number, chosen: number[], size: number, bits?: Uint32Array) => {
      for (let j = from; j < lits.length; j++) {
        if (chosen.some(c => lits[c]!.id === lits[j]!.id)) continue
        const now = [...chosen, j], next = lits[j]!.bits
        if (now.length < size) {
          const b = bits ? bitIntersection(bits, next) : next
          if (bitIntersects([b])) bfDfs(j + 1, now, size, b)
          continue
        }
        if (bitIntersects(bits ? [bits, next] : [next])) continue
        if (now.some((_, k) => now.length > 1 && none(now.filter((__, q) => q !== k)))) continue
        if (!now.some(i => lits[i]!.state)) continue
        const read = new Set(now.flatMap(i => lits[i]!.reads))
        if (read.size !== numKeys) continue
        const ck = canon(now)
        if (!bfSeen.has(ck)) { bfSeen.add(ck); bfCubes.push(now) }
      }
    }
    for (const sz of [2, 3, 4]) bfDfs(0, [], sz)

    // Treewidth-factored search MUST find the exact same set of canonical cubes!
    const res = enumerateFactoredCubes({
      numKeys,
      lits,
      sizes: [2, 3, 4],
      maxCubes: 1000,
      canonicalKey: canon,
      isValidCube: () => true,
    })

    const bfCanonSet = new Set(bfCubes.map(canon))
    const twCanonSet = new Set(res.cubes.map(canon))
    expect(twCanonSet).toEqual(bfCanonSet)
    expect(res.stats.treewidth).toBe(1)
    expect(res.stats.cutVertexCount).toBe(1) // Epoch key 3 is the star center!
    expect(res.stats.prunedByCoverage + res.stats.prunedByBag).toBeGreaterThan(0)
  })
})
