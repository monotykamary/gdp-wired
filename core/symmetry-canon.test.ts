import {describe, expect, test} from 'bun:test'
import {cpair, type State} from './machine.ts'
import {
  type CubeLiteralSpec,
  type HyperEdge,
  type MapSymLayout,
  type SortSpec,
  canonicalStateKey,
  canonicalizeCube,
  canonicalizeRelationalGraph,
  renameStateByLayouts,
} from './symmetry-canon.ts'

// Generate all permutations of [0..n-1] for exhaustive exactness oracle tests (small n).
function allPerms(n: number): number[][] {
  if (n <= 1) return [[0].slice(0, n)]
  const out: number[][] = []
  for (const sub of allPerms(n - 1)) {
    for (let i = 0; i <= sub.length; i++) {
      out.push([...sub.slice(0, i), n - 1, ...sub.slice(i)])
    }
  }
  return out
}

function bruteForceCubeCanon(keySorts: string[], lits: CubeLiteralSpec[]): string {
  const perms = keySorts.reduce<number[][]>(
    (acc, s) => acc.flatMap(p => keySorts.flatMap((t, j) => (t === s && !p.includes(j) ? [[...p, j]] : []))),
    [[]],
  )
  return perms
    .map(ren => lits.map(l => `${l.tag}(${l.args.map(a => ren[a]!).join(',')})`).sort().join('&'))
    .sort()[0]!
}

describe('core/symmetry-canon: orbit-canonical 1-WL/2-WL + backtracking labeling', () => {
  test('collapses entire k! orbit of a multi-sorted relational graph to 1 canonical key', () => {
    const sorts: SortSpec[] = [{name: 'Node', size: 5, ordered: false}]
    const baseEdges: HyperEdge[] = [
      {rel: 0, args: [0, 1]},
      {rel: 0, args: [1, 2]},
      {rel: 1, args: [2, 3]},
      {rel: 2, args: [4]},
    ]
    const baseKey = canonicalizeRelationalGraph(sorts, baseEdges).key

    // Check every one of all 5! = 120 permutations yields the EXACT same canonical key!
    for (const p of allPerms(5)) {
      const permuted = baseEdges.map(e => ({rel: e.rel, args: e.args.map(v => p[v]!)}))
      const res = canonicalizeRelationalGraph(sorts, permuted)
      expect(res.key).toBe(baseKey)
    }

    // Non-isomorphic graph (flip edge direction 1->0 instead of 0->1) MUST have a distinct key!
    const nonIso: HyperEdge[] = [
      {rel: 0, args: [1, 0]},
      {rel: 0, args: [1, 2]},
      {rel: 1, args: [2, 3]},
      {rel: 2, args: [4]},
    ]
    expect(canonicalizeRelationalGraph(sorts, nonIso).key).not.toBe(baseKey)
  })

  test('2-WL distinguishes non-isomorphic regular graphs (2x3-cycle vs 6-cycle) that 1-WL ties', () => {
    const sorts: SortSpec[] = [{name: 'Node', size: 6, ordered: false}]
    const sixCycle: HyperEdge[] = [
      {rel: 0, args: [0, 1]}, {rel: 0, args: [1, 2]}, {rel: 0, args: [2, 3]},
      {rel: 0, args: [3, 4]}, {rel: 0, args: [4, 5]}, {rel: 0, args: [5, 0]},
    ]
    const twoTriangles: HyperEdge[] = [
      {rel: 0, args: [0, 1]}, {rel: 0, args: [1, 2]}, {rel: 0, args: [2, 0]},
      {rel: 0, args: [3, 4]}, {rel: 0, args: [4, 5]}, {rel: 0, args: [5, 3]},
    ]
    const rCycle = canonicalizeRelationalGraph(sorts, sixCycle)
    const rTris = canonicalizeRelationalGraph(sorts, twoTriangles)
    expect(rCycle.used2WL).toBe(true)
    expect(rTris.used2WL).toBe(true)
    expect(rCycle.key).not.toBe(rTris.key)

    // Automorphism pruning keeps search tree tiny even on a 6-cycle (6! = 720 perms)!
    expect(rCycle.nodesVisited).toBeLessThan(25)
    expect(rTris.nodesVisited).toBeLessThan(25)
  })

  test('respects pinned elements (fixed params) and total-order sorts strictly', () => {
    // Sort Node of size 4 with node 1 pinned (like `first` in distributed_lock).
    const sorts: SortSpec[] = [
      {name: 'Node', size: 4, ordered: false, pinned: new Set([1])},
      {name: 'Epoch', size: 3, ordered: true},
    ]
    // Vertex 0..3 = Node 0..3, vertex 4..6 = Epoch 0..2.
    const e1: HyperEdge[] = [{rel: 0, args: [0, 4]}, {rel: 0, args: [1, 5]}]
    // Swap unpinned nodes 0 <-> 2 (keeps pinned 1 fixed): MUST be isomorphic!
    const eIso: HyperEdge[] = [{rel: 0, args: [2, 4]}, {rel: 0, args: [1, 5]}]
    // Swap pinned node 1 with unpinned 0: MUST NOT be isomorphic!
    const eBadPin: HyperEdge[] = [{rel: 0, args: [1, 4]}, {rel: 0, args: [0, 5]}]
    // Swap ordered epochs 4 <-> 5 (epoch 0 <-> epoch 1): MUST NOT be isomorphic!
    const eBadOrd: HyperEdge[] = [{rel: 0, args: [0, 5]}, {rel: 0, args: [1, 4]}]

    const k1 = canonicalizeRelationalGraph(sorts, e1).key
    expect(canonicalizeRelationalGraph(sorts, eIso).key).toBe(k1)
    expect(canonicalizeRelationalGraph(sorts, eBadPin).key).not.toBe(k1)
    expect(canonicalizeRelationalGraph(sorts, eBadOrd).key).not.toBe(k1)
  })

  test('twin pruning collapses 10 isolated nodes without 10! blowup', () => {
    const sorts: SortSpec[] = [{name: 'Node', size: 10, ordered: false}]
    const edges: HyperEdge[] = [{rel: 0, args: [0, 1]}]
    const res = canonicalizeRelationalGraph(sorts, edges)
    // 8 isolated vertices are collapsed via exact twin transpositions, NOT 8! = 40,320!
    expect(res.nodesVisited).toBeLessThan(30)
  })

  test('canonicalStateKey collapses value-carrying maps and tuple relations (learning_switch_i4 shape)', () => {
    // Shape of learning_switch_i4: Packet (size 3) + Node (size 4, default 0 pinned for offset-0 Src/Link).
    const layouts: MapSymLayout[] = [
      {map: 'Src', keySorts: ['Packet'], tupled: false, valueSort: 'Node', valueOffset: 0},
      {map: 'Link', keySorts: ['Node'], tupled: false, valueSort: 'Node', valueOffset: 0},
      {map: 'Pend', keySorts: ['Packet', 'Node', 'Node'], tupled: true},
    ]
    const config = {
      symmetricSorts: ['Packet', 'Node'],
      staticPins: new Map([['Node', new Set([0])]]),
      paramPins: [],
      mapLayouts: layouts,
      active: true,
    }
    const defaults = {Src: 0, Link: 0, Pend: 0}
    const sortSizes = new Map([['Packet', 3], ['Node', 4]])
    const params = {size: 4, packets: 3}

    const st: State = {
      scalars: {started: 1},
      maps: {
        Src: new Map([[0, 2], [1, 3]]),
        Link: new Map([[1, 2], [2, 1], [3, 0]]),
        Pend: new Map([[cpair(0, cpair(2, 3)), 1], [cpair(1, cpair(3, 1)), 1]]),
      },
    }
    const baseKey = canonicalStateKey(params, st, defaults, config, sortSizes)

    // Permute Packets freely (3! = 6) and Nodes fixing 0 (3! = 6) => 36 isomorphic states collapse to 1 key!
    for (const pPack of allPerms(3)) {
      for (const subNode of allPerms(3)) {
        const pNode = [0, ...subNode.map(x => x + 1)]
        const ren = new Map<string, number[]>([['Packet', pPack], ['Node', pNode]])
        const st2 = renameStateByLayouts(st, defaults, layouts, ren)
        expect(canonicalStateKey(params, st2, defaults, config, sortSizes)).toBe(baseKey)
      }
    }

    // Swapping pinned node 0 with node 2 MUST produce a different key!
    const stMovedPin = renameStateByLayouts(st, defaults, layouts, new Map([['Node', [2, 1, 0, 3]]]))
    expect(canonicalStateKey(params, stMovedPin, defaults, config, sortSizes)).not.toBe(baseKey)
  })

  test('canonicalizeCube matches brute-force k! canonicalizer 100% exactly on 4- and 5-key multi-sorted cubes', () => {
    // 5 keys: 3 Nodes + 2 Epochs (3! * 2! = 12 perms) and 4 Nodes (4! = 24 perms).
    const testCases: {sorts: string[], cubes: CubeLiteralSpec[][]}[] = [
      {
        sorts: ['Node', 'Node', 'Node', 'Epoch', 'Epoch'],
        cubes: [
          [{tag: 'Locked=1', args: [0, 3]}, {tag: 'Locked=1', args: [1, 4]}, {tag: 'lt', args: [3, 4]}],
          [{tag: 'Locked=1', args: [2, 4]}, {tag: 'Locked=1', args: [0, 3]}, {tag: 'lt', args: [4, 3]}],
          [{tag: 'Locked=1', args: [2, 4]}, {tag: 'Locked=1', args: [0, 3]}, {tag: 'lt', args: [3, 4]}],
          [{tag: 'Transfer=1', args: [3, 0]}, {tag: 'Ep<', args: [1, 4]}, {tag: 'Held=1', args: [2]}],
          [{tag: 'Transfer=1', args: [4, 2]}, {tag: 'Ep<', args: [0, 3]}, {tag: 'Held=1', args: [1]}],
        ],
      },
      {
        sorts: ['Node', 'Node', 'Node', 'Node'],
        cubes: [
          [{tag: 'lt', args: [0, 1]}, {tag: 'lt', args: [1, 2]}, {tag: 'Pending=1', args: [3, 0]}],
          [{tag: 'lt', args: [2, 3]}, {tag: 'lt', args: [3, 1]}, {tag: 'Pending=1', args: [0, 2]}],
          [{tag: 'lt', args: [2, 3]}, {tag: 'lt', args: [3, 1]}, {tag: 'Pending=1', args: [0, 1]}],
          [{tag: 'T=1', args: [0, 1, 2]}, {tag: 'T=1', args: [1, 2, 3]}],
          [{tag: 'T=1', args: [3, 0, 1]}, {tag: 'T=1', args: [0, 1, 2]}],
        ],
      },
    ]

    for (const tc of testCases) {
      const bfKeys = tc.cubes.map(c => bruteForceCubeCanon(tc.sorts, c))
      const wlKeys = tc.cubes.map(c => canonicalizeCube(tc.sorts, c))
      for (let i = 0; i < tc.cubes.length; i++) {
        for (let j = i + 1; j < tc.cubes.length; j++) {
          expect(wlKeys[i] === wlKeys[j]).toBe(bfKeys[i] === bfKeys[j])
        }
      }
    }
  })

  test('canonicalizeCube scales cleanly to 5-key single-sort cubes (5! = 120 perms collapsed in 1 pass)', () => {
    const sorts = ['Node', 'Node', 'Node', 'Node', 'Node']
    const c1: CubeLiteralSpec[] = [
      {tag: 'lt', args: [0, 1]},
      {tag: 'lt', args: [1, 2]},
      {tag: 'Pending=1', args: [3, 4]},
      {tag: 'Leader=1', args: [2]},
    ]
    const k1 = canonicalizeCube(sorts, c1)
    for (const p of allPerms(5)) {
      const c2 = c1.map(l => ({tag: l.tag, args: l.args.map(a => p[a]!)}))
      expect(canonicalizeCube(sorts, c2)).toBe(k1)
    }
  })
})
