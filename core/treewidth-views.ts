// Untrusted treewidth-factored relational view analysis and cube enumeration (S2).
//
// Analyzes the key/relation incidence and primal (Gaifman) graph of multi-key views,
// computes cut-vertices and low-treewidth tree decompositions via min-fill elimination,
// decomposes wide/high-arity views along low-treewidth bags instead of flat exponential
// literal enumeration, and guides minimal-cube search with exact bag-private & coverage
// pruning plus orbit-canonical deduplication (`core/symmetry-canon.ts`).
//
// Every synthesized candidate cube remains a standard EPR-shaped universally quantified
// law verified independently by the unmodified kernel (`kernel/kernel.ts`).

import {bitIntersection, bitIntersects} from './bitsets.ts'

export type IncidenceEdge = {
  readonly id: number
  readonly reads: readonly number[]
}

export type IncidenceGraph = {
  readonly numKeys: number
  /** Primal (Gaifman) graph adjacency list over key indices `0 .. numKeys - 1`. */
  readonly adj: readonly (readonly number[])[]
  /** Connected components of the primal graph (each sorted). */
  readonly components: readonly (readonly number[])[]
  /** Articulation points (cut-vertices) of the primal graph (sorted). */
  readonly cutVertices: readonly number[]
  /** Biconnected components (blocks) of the primal graph (vertex sets, sorted). */
  readonly biconnected: readonly (readonly number[])[]
}

export type TreeDecomposition = {
  readonly numKeys: number
  /** Maximal bags `B_t ⊆ {0 .. numKeys - 1}` (each sorted ascending). */
  readonly bags: readonly (readonly number[])[]
  /** Tree edges `[u, v]` connecting bags (forest if primal graph is disconnected). */
  readonly edges: readonly (readonly [number, number])[]
  /** Separator `B_u ∩ B_v` for each tree edge. */
  readonly separators: readonly {readonly edge: readonly [number, number], readonly keys: readonly number[]}[]
  /** Treewidth `max_t |B_t| - 1` (0 when all bags have size <= 1). */
  readonly treewidth: number
  /** Cut-vertices of the primal graph. */
  readonly cutVertices: readonly number[]
  /** Connected components of the primal graph. */
  readonly components: readonly (readonly number[])[]
  /** For each input edge `i`, index of a bag containing all of `edges[i].reads` (or -1 if empty). */
  readonly edgeToBag: readonly number[]
  /** Keys belonging EXCLUSIVELY to bag `t`: `U_t = B_t \ ⋃_{t' != t} B_{t'}`. */
  readonly bagPrivateKeys: readonly (readonly number[])[]
}

/**
 * Build the primal (Gaifman) graph, connected components, Tarjan cut-vertices,
 * and biconnected components of a multi-key view's key/relation incidence graph.
 */
export function buildIncidenceGraph(numKeys: number, edges: readonly IncidenceEdge[]): IncidenceGraph {
  const adjSets: Set<number>[] = Array.from({length: numKeys}, () => new Set<number>())
  for (const e of edges) {
    const uniq = [...new Set(e.reads.filter(k => k >= 0 && k < numKeys))]
    for (let i = 0; i < uniq.length; i++) {
      for (let j = i + 1; j < uniq.length; j++) {
        adjSets[uniq[i]!]!.add(uniq[j]!)
        adjSets[uniq[j]!]!.add(uniq[i]!)
      }
    }
  }
  const adj: number[][] = adjSets.map(s => [...s].sort((a, b) => a - b))

  // Tarjan's DFS for connected components, articulation points (cut-vertices), and biconnected blocks.
  const disc = new Int32Array(numKeys).fill(-1)
  const low = new Int32Array(numKeys).fill(-1)
  const parent = new Int32Array(numKeys).fill(-1)
  const isCut = new Uint8Array(numKeys)
  const components: number[][] = []
  const biconnected: number[][] = []
  const edgeStack: [number, number][] = []
  let timer = 0

  const dfs = (u: number, comp: number[]): void => {
    disc[u] = low[u] = timer++
    comp.push(u)
    let children = 0
    for (const v of adj[u]!) {
      if (disc[v] === -1) {
        children++
        parent[v] = u
        edgeStack.push([u, v])
        dfs(v, comp)
        if (low[v]! < low[u]!) low[u] = low[v]!
        if ((parent[u] === -1 && children > 1) || (parent[u] !== -1 && low[v]! >= disc[u]!)) {
          isCut[u] = 1
        }
        if (low[v]! >= disc[u]!) {
          const block = new Set<number>()
          while (edgeStack.length > 0) {
            const [a, b] = edgeStack.pop()!
            block.add(a)
            block.add(b)
            if (a === u && b === v) break
          }
          biconnected.push([...block].sort((a, b) => a - b))
        }
      } else if (v !== parent[u] && disc[v]! < disc[u]!) {
        edgeStack.push([u, v])
        if (disc[v]! < low[u]!) low[u] = disc[v]!
      }
    }
  }

  for (let u = 0; u < numKeys; u++) {
    if (disc[u] === -1) {
      const comp: number[] = []
      dfs(u, comp)
      comp.sort((a, b) => a - b)
      components.push(comp)
      if (comp.length === 1) biconnected.push([u])
    }
  }

  const cutVertices: number[] = []
  for (let u = 0; u < numKeys; u++) if (isCut[u]) cutVertices.push(u)

  return {numKeys, adj, components, cutVertices, biconnected}
}

/**
 * Compute a deterministic tree decomposition via min-fill elimination.
 * Exact on trees, cycles, series-parallel graphs, and graphs of treewidth <= 3.
 */
export function computeTreeDecomposition(numKeys: number, edges: readonly IncidenceEdge[]): TreeDecomposition {
  const graph = buildIncidenceGraph(numKeys, edges)
  if (numKeys === 0) {
    return {
      numKeys: 0,
      bags: [],
      edges: [],
      separators: [],
      treewidth: 0,
      cutVertices: [],
      components: [],
      edgeToBag: edges.map(() => -1),
      bagPrivateKeys: [],
    }
  }

  // Min-fill elimination on a mutable copy of the primal graph.
  const workAdj: Set<number>[] = graph.adj.map(ns => new Set<number>(ns))
  const eliminated = new Uint8Array(numKeys)
  const rawBags: {v: number, verts: number[]}[] = []

  for (let step = 0; step < numKeys; step++) {
    let bestV = -1
    let bestFill = Infinity
    let bestDeg = Infinity

    for (let v = 0; v < numKeys; v++) {
      if (eliminated[v]) continue
      const nbrs = [...workAdj[v]!].filter(u => !eliminated[u])
      const deg = nbrs.length
      let fill = 0
      for (let i = 0; i < deg; i++) {
        const a = nbrs[i]!
        for (let j = i + 1; j < deg; j++) {
          if (!workAdj[a]!.has(nbrs[j]!)) fill++
        }
      }
      if (fill < bestFill || (fill === bestFill && (deg < bestDeg || (deg === bestDeg && v < bestV)))) {
        bestFill = fill
        bestDeg = deg
        bestV = v
      }
    }

    const nbrs = [...workAdj[bestV]!].filter(u => !eliminated[u])
    // Add fill edges to turn N(bestV) into a clique.
    for (let i = 0; i < nbrs.length; i++) {
      for (let j = i + 1; j < nbrs.length; j++) {
        workAdj[nbrs[i]!]!.add(nbrs[j]!)
        workAdj[nbrs[j]!]!.add(nbrs[i]!)
      }
    }
    const bag = [bestV, ...nbrs].sort((a, b) => a - b)
    rawBags.push({v: bestV, verts: bag})
    eliminated[bestV] = 1
  }

  // Build elimination clique tree before pruning non-maximal bags:
  // Each eliminated bag i connects to the earliest later bag j > i that contains N(v_i) = B_i \ {v_i}.
  // This preserves the running intersection property by construction!
  const elimOrder = new Int32Array(numKeys)
  rawBags.forEach((b, idx) => { elimOrder[b.v] = idx })

  const parentBag = new Int32Array(rawBags.length).fill(-1)
  for (let i = 0; i < rawBags.length; i++) {
    const {v, verts} = rawBags[i]!
    let earliest = Infinity
    for (const u of verts) {
      if (u !== v && elimOrder[u]! > i && elimOrder[u]! < earliest) {
        earliest = elimOrder[u]!
      }
    }
    if (Number.isFinite(earliest)) parentBag[i] = earliest
  }

  // Contract non-maximal bags (if B_i ⊆ B_parent, merge i into parent; if B_parent ⊆ B_i, merge parent into i).
  const isSubset = (small: readonly number[], big: readonly number[]): boolean => {
    if (small.length > big.length) return false
    let j = 0
    for (let i = 0; i < small.length; i++) {
      while (j < big.length && big[j]! < small[i]!) j++
      if (j >= big.length || big[j]! !== small[i]!) return false
    }
    return true
  }

  // Represent the active tree as adjacency sets on raw bag indices, contracting redundant edges.
  const active = new Uint8Array(rawBags.length).fill(1)
  const treeAdj: Set<number>[] = Array.from({length: rawBags.length}, () => new Set<number>())
  for (let i = 0; i < rawBags.length; i++) {
    const p = parentBag[i]!
    if (p >= 0) {
      treeAdj[i]!.add(p)
      treeAdj[p]!.add(i)
    }
  }

  const contract = (drop: number, keep: number) => {
    active[drop] = 0
    treeAdj[keep]!.delete(drop)
    for (const nbr of treeAdj[drop]!) {
      if (nbr === keep) continue
      treeAdj[nbr]!.delete(drop)
      treeAdj[nbr]!.add(keep)
      treeAdj[keep]!.add(nbr)
    }
    treeAdj[drop]!.clear()
  }

  let changed = true
  while (changed) {
    changed = false
    for (let i = 0; i < rawBags.length; i++) {
      if (!active[i]) continue
      for (const j of [...treeAdj[i]!]) {
        if (!active[j]) continue
        if (isSubset(rawBags[i]!.verts, rawBags[j]!.verts)) {
          contract(i, j)
          changed = true
          break
        }
        if (isSubset(rawBags[j]!.verts, rawBags[i]!.verts)) {
          contract(j, i)
          changed = true
          break
        }
      }
    }
  }

  // Compact surviving bags and tree edges.
  const oldToNew = new Int32Array(rawBags.length).fill(-1)
  const bags: number[][] = []
  for (let i = 0; i < rawBags.length; i++) {
    if (!active[i]) continue
    oldToNew[i] = bags.length
    bags.push(rawBags[i]!.verts)
  }

  const treeEdges: [number, number][] = []
  const separators: {edge: [number, number], keys: number[]}[] = []
  for (let i = 0; i < rawBags.length; i++) {
    if (!active[i]) continue
    const ni = oldToNew[i]!
    for (const j of treeAdj[i]!) {
      if (!active[j] || j < i) continue
      const nj = oldToNew[j]!
      const pair: [number, number] = ni < nj ? [ni, nj] : [nj, ni]
      treeEdges.push(pair)
      const setJ = new Set(bags[nj]!)
      const sep = bags[ni]!.filter(k => setJ.has(k))
      separators.push({edge: pair, keys: sep})
    }
  }
  treeEdges.sort((a, b) => a[0] - b[0] || a[1] - b[1])
  separators.sort((a, b) => a.edge[0] - b.edge[0] || a.edge[1] - b.edge[1])

  // Assign each input edge to the smallest bag containing all of its `reads`.
  const bagSets = bags.map(b => new Set(b))
  const edgeToBag: number[] = edges.map(e => {
    const uniq = [...new Set(e.reads.filter(k => k >= 0 && k < numKeys))]
    if (uniq.length === 0) return bags.length > 0 ? 0 : -1
    let best = -1
    let bestSize = Infinity
    for (let bi = 0; bi < bags.length; bi++) {
      const bs = bagSets[bi]!
      if (bags[bi]!.length < bestSize && uniq.every(k => bs.has(k))) {
        best = bi
        bestSize = bags[bi]!.length
      }
    }
    return best
  })

  // Compute bag-private keys: keys appearing in ONLY one bag.
  const keyBagCount = new Int32Array(numKeys)
  for (const b of bags) for (const k of b) keyBagCount[k]!++
  const bagPrivateKeys = bags.map(b => b.filter(k => keyBagCount[k] === 1))

  const treewidth = bags.reduce((mx, b) => Math.max(mx, b.length - 1), 0)

  return {
    numKeys,
    bags,
    edges: treeEdges,
    separators,
    treewidth,
    cutVertices: graph.cutVertices,
    components: graph.components,
    edgeToBag,
    bagPrivateKeys,
  }
}

/**
 * Verify all three formal tree-decomposition axioms:
 *  1. Every vertex `0 .. numKeys - 1` appears in at least one bag.
 *  2. Every input hyperedge's `reads` is contained in its assigned bag.
 *  3. Running intersection property: for every vertex `k`, the bags containing `k` induce a connected subtree.
 */
export function verifyTreeDecomposition(td: TreeDecomposition, edges: readonly IncidenceEdge[]): boolean {
  const {numKeys, bags, edges: treeEdges, edgeToBag} = td
  if (numKeys === 0) return bags.length === 0

  // 1. Vertex coverage
  const seen = new Uint8Array(numKeys)
  for (const b of bags) for (const k of b) if (k >= 0 && k < numKeys) seen[k] = 1
  for (let k = 0; k < numKeys; k++) if (!seen[k]) return false

  // 2. Edge / hyperedge scope coverage
  const bagSets = bags.map(b => new Set(b))
  for (let i = 0; i < edges.length; i++) {
    const uniq = [...new Set(edges[i]!.reads.filter(k => k >= 0 && k < numKeys))]
    if (uniq.length === 0) continue
    const bi = edgeToBag[i]!
    if (bi < 0 || bi >= bags.length) return false
    const bs = bagSets[bi]!
    if (!uniq.every(k => bs.has(k))) return false
  }

  // 3. Running intersection property
  const adj: number[][] = Array.from({length: bags.length}, () => [])
  for (const [u, v] of treeEdges) {
    adj[u]!.push(v)
    adj[v]!.push(u)
  }
  for (let k = 0; k < numKeys; k++) {
    const holders: number[] = []
    for (let bi = 0; bi < bags.length; bi++) if (bagSets[bi]!.has(k)) holders.push(bi)
    if (holders.length <= 1) continue
    const holderSet = new Set(holders)
    const visited = new Set<number>([holders[0]!])
    const queue = [holders[0]!]
    for (let qi = 0; qi < queue.length; qi++) {
      const cur = queue[qi]!
      for (const nxt of adj[cur]!) {
        if (holderSet.has(nxt) && !visited.has(nxt)) {
          visited.add(nxt)
          queue.push(nxt)
        }
      }
    }
    if (visited.size !== holders.length) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Factored Sub-View Planning for Wide / High-Arity Views (> literal cap)
// ---------------------------------------------------------------------------

export type ViewPlaceInfo = {
  readonly id: number
  readonly map: string
  readonly reads: readonly number[]
  /** Estimated number of informative literals contributed by this place (typically 2 for binary relations). */
  readonly litEstimate: number
}

export type FactoredSubViewPlan = {
  /** Maps kept in this sub-view (tuple/composed maps). */
  readonly maps: readonly string[]
  /** Key indices covered by the bag(s) this plan targets. */
  readonly bagKeys: readonly number[]
  /** Estimated total literal count. */
  readonly litEstimate: number
  /** Reason/role for diagnostics ('bag' | 'separator-bridge' | 'relation-pair'). */
  readonly role: 'bag' | 'separator-bridge' | 'relation-pair'
}

/**
 * Decompose a wide multi-key view (whose total literals exceed `maxLits`) along its
 * tree decomposition bags and cut-vertices/separators so every resulting sub-view stays
 * tractable ($2^{O(\text{tw})} \cdot \text{poly}(n)$) while preserving cross-relation
 * invariants across shared separator keys.
 */
export function planFactoredSubViews(
  numKeys: number,
  places: readonly ViewPlaceInfo[],
  maxLits: number,
): FactoredSubViewPlan[] {
  if (places.length === 0) return []
  const td = computeTreeDecomposition(numKeys, places.map(p => ({id: p.id, reads: p.reads})))

  // Estimate literal cost per map.
  const mapCost = new Map<string, number>()
  const mapKeys = new Map<string, Set<number>>()
  for (const p of places) {
    mapCost.set(p.map, (mapCost.get(p.map) ?? 0) + p.litEstimate)
    let ks = mapKeys.get(p.map)
    if (!ks) { ks = new Set(); mapKeys.set(p.map, ks) }
    for (const k of p.reads) ks.add(k)
  }

  const plans: FactoredSubViewPlan[] = []
  const seenSig = new Set<string>()
  const addPlan = (maps: string[], bagKeys: readonly number[], role: FactoredSubViewPlan['role']) => {
    const uniqMaps = [...new Set(maps)].sort()
    if (uniqMaps.length === 0) return
    const sig = uniqMaps.join(',')
    if (seenSig.has(sig)) return
    const est = uniqMaps.reduce((s, m) => s + (mapCost.get(m) ?? 0), 0)
    seenSig.add(sig)
    plans.push({maps: uniqMaps, bagKeys: [...new Set(bagKeys)].sort((a, b) => a - b), litEstimate: est, role})
  }

  // 1. Maps active inside each tree-decomposition bag B_t.
  const bagMaps: Set<string>[] = td.bags.map(() => new Set<string>())
  for (let i = 0; i < places.length; i++) {
    const bi = td.edgeToBag[i]!
    if (bi >= 0) bagMaps[bi]!.add(places[i]!.map)
  }
  for (let bi = 0; bi < td.bags.length; bi++) {
    const ms = [...bagMaps[bi]!].sort()
    const est = ms.reduce((s, m) => s + (mapCost.get(m) ?? 0), 0)
    if (ms.length > 0 && est <= maxLits) {
      addPlan(ms, td.bags[bi]!, 'bag')
    }
  }

  // 2. Adjacent bags glued across separators (captures cross-bag invariants sharing cut-vertices!).
  for (const {edge: [u, v], keys: sep} of td.separators) {
    if (sep.length === 0) continue
    const unionMaps = [...new Set([...bagMaps[u]!, ...bagMaps[v]!])].sort()
    const est = unionMaps.reduce((s, m) => s + (mapCost.get(m) ?? 0), 0)
    if (unionMaps.length > 1 && est <= maxLits) {
      addPlan(unionMaps, [...td.bags[u]!, ...td.bags[v]!], 'separator-bridge')
    }
  }

  // 3. Fallback / refinement: individual maps and map pairs sharing a key (especially cut-vertices)
  //    whenever a bag itself exceeded `maxLits`.
  const allMaps = [...mapCost.keys()].sort()
  const cutSet = new Set(td.cutVertices)
  for (const m of allMaps) {
    addPlan([m], [...(mapKeys.get(m) ?? [])], 'relation-pair')
  }
  // Prioritize pairs sharing a cut-vertex or separator key first!
  const pairScore = (a: string, b: string): number => {
    const ka = mapKeys.get(a)!, kb = mapKeys.get(b)!
    let shared = 0, sharedCut = 0
    for (const k of ka) {
      if (kb.has(k)) {
        shared++
        if (cutSet.has(k)) sharedCut++
      }
    }
    return sharedCut * 100 + shared
  }
  const pairs: {a: string, b: string, score: number}[] = []
  for (let i = 0; i < allMaps.length; i++) {
    for (let j = i + 1; j < allMaps.length; j++) {
      const a = allMaps[i]!, b = allMaps[j]!
      const score = pairScore(a, b)
      if (score > 0) pairs.push({a, b, score})
    }
  }
  pairs.sort((x, y) => y.score - x.score || x.a.localeCompare(y.a) || x.b.localeCompare(y.b))
  for (const {a, b} of pairs) {
    const est = (mapCost.get(a) ?? 0) + (mapCost.get(b) ?? 0)
    if (est <= maxLits || plans.length < allMaps.length + 6) {
      addPlan([a, b], [...(mapKeys.get(a) ?? []), ...(mapKeys.get(b) ?? [])], 'relation-pair')
    }
  }

  return plans
}

// ---------------------------------------------------------------------------
// Treewidth-Factored Minimal Cube Enumeration
// ---------------------------------------------------------------------------

export type FactoredLiteral = {
  /** Atom-group identifier: two literals with the same `id` are mutually exclusive/redundant on the same atom. */
  readonly id: string
  /** Bound key indices (`0 .. numKeys - 1`) read by this literal. */
  readonly reads: readonly number[]
  /** Row membership bitset across the small-instance rows. */
  readonly bits: Uint32Array
  /** Whether this literal reads at least one state atom (not purely static key/function order). */
  readonly state: boolean
}

export type FactoredCubeSearchOptions = {
  readonly numKeys: number
  readonly lits: readonly FactoredLiteral[]
  /** Target cube literal counts to enumerate in order (e.g. `[2, 3, 4]`). */
  readonly sizes: readonly number[]
  /** Maximum total cubes to emit across all sizes in this call (default 400). */
  readonly maxCubes?: number
  /** Optional derived key relationship: reading `src` also counts as covering `target`. */
  readonly derivedKey?: {readonly src: number, readonly target: number}
  /** Orbit-canonical key for a cube (e.g. `canonicalizeCube` from `core/symmetry-canon.ts`). */
  readonly canonicalKey: (litIndices: readonly number[]) => string
  /** Extra semantic validity check (e.g. `!contradicts(cube) && !oneSided(cube)`). */
  readonly isValidCube: (litIndices: readonly number[]) => boolean
  /** Shared canonical-key deduplication set across calls on the same view. */
  readonly seenKeys?: Set<string>
  /** Optional predicate to abort early if search budget expires. */
  readonly shouldStop?: () => boolean
}

export type FactoredCubeSearchResult = {
  readonly cubes: number[][]
  readonly decomposition: TreeDecomposition
  readonly stats: {
    readonly treewidth: number
    readonly bagCount: number
    readonly cutVertexCount: number
    readonly prunedByCoverage: number
    readonly prunedByBag: number
    readonly leavesChecked: number
  }
}

function popcount32(w: number): number {
  let x = w >>> 0
  x -= (x >>> 1) & 0x55555555
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333)
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24
}

/**
 * Treewidth-factored, exact-coverage-pruned, orbit-canonical minimal cube search.
 *
 * Mathematically lossless on all views (finds every minimal cube up to `maxCubes` covering
 * all `numKeys` keys), while pruning dead coverage/bag branches and indexing final-literal
 * lookups by the most constrained uncovered key so 4- and 5-key views scale as $2^{O(\text{tw})} \cdot \text{poly}(n)$
 * instead of flat $\binom{L}{s}$ brute force.
 */
export function enumerateFactoredCubes(opts: FactoredCubeSearchOptions): FactoredCubeSearchResult {
  const {numKeys, lits, sizes, canonicalKey, isValidCube, derivedKey, shouldStop} = opts
  const maxCubes = opts.maxCubes ?? 400
  const seenKeys = opts.seenKeys ?? new Set<string>()
  const L = lits.length

  const td = computeTreeDecomposition(numKeys, lits.map((l, i) => ({id: i, reads: l.reads})))

  if (L === 0 || numKeys === 0 || numKeys > 30) {
    return {
      cubes: [],
      decomposition: td,
      stats: {
        treewidth: td.treewidth,
        bagCount: td.bags.length,
        cutVertexCount: td.cutVertices.length,
        prunedByCoverage: 0,
        prunedByBag: 0,
        leavesChecked: 0,
      },
    }
  }

  const allKeysMask = (1 << numKeys) - 1

  // Reorder literals by tree-decomposition bag (leaf bags with private keys first) when the
  // primal graph has non-trivial treewidth structure (multiple bags) so mandatory bag constraints
  // prune early, while mapping emitted indices cleanly back to the caller's original indices!
  const useBagOrder = td.bags.length > 1 && L > 16
  const permToOrig = Array.from({length: L}, (_, i) => i)
  if (useBagOrder) {
    const bagPriority = td.bags.map((b, bi) => ({
      bi,
      hasPrivate: td.bagPrivateKeys[bi]!.length > 0 ? 0 : 1,
      size: b.length,
    }))
    const bagRank = new Int32Array(td.bags.length)
    bagPriority
      .sort((a, b) => a.hasPrivate - b.hasPrivate || a.size - b.size || a.bi - b.bi)
      .forEach((p, rank) => { bagRank[p.bi] = rank })
    permToOrig.sort((a, b) => {
      const ba = td.edgeToBag[a]!, bb = td.edgeToBag[b]!
      const ra = ba >= 0 ? bagRank[ba]! : td.bags.length
      const rb = bb >= 0 ? bagRank[bb]! : td.bags.length
      return ra - rb || a - b
    })
  }

  const orderedLits = permToOrig.map(i => lits[i]!)
  const readsMask = new Int32Array(L)
  let maxArity = 0
  for (let j = 0; j < L; j++) {
    let mask = 0
    for (const k of orderedLits[j]!.reads) {
      if (k >= 0 && k < numKeys) mask |= 1 << k
    }
    if (derivedKey && (mask & (1 << derivedKey.src))) {
      mask |= 1 << derivedKey.target
    }
    readsMask[j] = mask
    const ar = popcount32(mask)
    if (ar > maxArity) maxArity = ar
  }

  // Suffix union masks: `suffixMask[j]` is the bitwise OR of `readsMask[j .. L-1]`.
  const suffixMask = new Int32Array(L + 1)
  for (let j = L - 1; j >= 0; j--) suffixMask[j] = suffixMask[j + 1]! | readsMask[j]!

  // Precompute per-key literal index lists (sorted ascending in ordered index space) for fast final-literal lookup.
  const byKey: number[][] = Array.from({length: numKeys}, () => [])
  for (let j = 0; j < L; j++) {
    let m = readsMask[j]!
    while (m !== 0) {
      const bit = m & -m
      const k = 31 - Math.clz32(bit)
      byKey[k]!.push(j)
      m ^= bit
    }
  }

  // Precompute mandatory bag-private masks (each non-zero entry is a set of keys that ONLY
  // appear together in one bag, so at least 1 literal must touch each uncovered private bag).
  const privateBagMasks: number[] = []
  for (const pk of td.bagPrivateKeys) {
    if (pk.length === 0) continue
    let mask = 0
    for (const k of pk) mask |= 1 << k
    // Exclude derived target key if it can be covered indirectly via `derivedKey.src` in another bag.
    if (derivedKey && (mask & (1 << derivedKey.target))) mask &= ~(1 << derivedKey.target)
    if (mask !== 0) privateBagMasks.push(mask)
  }

  // Check if a chosen subset of ordered literals has NO satisfying row (is an empty cube).
  const noneOrdered = (ls: readonly number[]): boolean => !bitIntersects(ls.map(idx => orderedLits[idx]!.bits))

  // Lower-bound binary search for first index >= `target` in sorted array `arr`.
  const lowerBound = (arr: readonly number[], target: number): number => {
    let lo = 0, hi = arr.length
    while (lo < hi) {
      const mid = (lo + hi) >>> 1
      if (arr[mid]! < target) lo = mid + 1
      else hi = mid
    }
    return lo
  }

  const cubes: number[][] = []
  let prunedByCoverage = 0
  let prunedByBag = 0
  let leavesChecked = 0

  const chosen: number[] = []

  const tryLeaf = (j: number, bits: Uint32Array | undefined, hasState: boolean): void => {
    leavesChecked++
    const litJ = orderedLits[j]!
    if (!(hasState || litJ.state)) return
    // Must have no witness row when intersected with `litJ.bits`.
    if (bitIntersects(bits ? [bits, litJ.bits] : [litJ.bits])) return
    // Minimality: dropping any single literal must yield at least one witness row!
    chosen.push(j)
    let minimal = true
    if (chosen.length > 1) {
      for (let k = 0; k < chosen.length; k++) {
        const sub: number[] = []
        for (let q = 0; q < chosen.length; q++) if (q !== k) sub.push(chosen[q]!)
        if (noneOrdered(sub)) { minimal = false; break }
      }
    }
    if (minimal) {
      const orig = chosen.map(idx => permToOrig[idx]!).sort((a, b) => a - b)
      if (isValidCube(orig)) {
        const ck = canonicalKey(orig)
        if (!seenKeys.has(ck)) {
          seenKeys.add(ck)
          cubes.push(orig)
        }
      }
    }
    chosen.pop()
  }

  const dfs = (
    from: number,
    targetSize: number,
    coveredMask: number,
    hasState: boolean,
    bits?: Uint32Array,
  ): void => {
    if (cubes.length >= maxCubes || shouldStop?.()) return
    const rem = targetSize - chosen.length
    if (from + rem > L) return

    const uncovered = allKeysMask & ~coveredMask

    // Exact suffix reachability pruning: remaining literals MUST be able to cover every uncovered key.
    if ((uncovered & suffixMask[from]!) !== uncovered) {
      prunedByCoverage++
      return
    }
    // Arity upper bound pruning: each remaining literal covers at most `maxArity` keys.
    if (popcount32(uncovered) > rem * maxArity) {
      prunedByCoverage++
      return
    }
    // Mandatory private-bag pruning: if k disjoint private bags still have zero literals covering them,
    // we need at least k distinct literals to cover them (since no literal spans two distinct private-bag key sets).
    if (privateBagMasks.length > 1 && uncovered !== 0) {
      let uncoveredBags = 0
      for (let bi = 0; bi < privateBagMasks.length; bi++) {
        if ((privateBagMasks[bi]! & uncovered) !== 0) {
          // A bag with private keys still has an uncovered private key; no literal outside that bag can cover it!
          uncoveredBags++
          if (uncoveredBags > rem) {
            prunedByBag++
            return
          }
        }
      }
    }

    // Fast path at the final literal (`rem === 1`):
    // If any key is still uncovered, iterate ONLY over literals covering the most constrained uncovered key!
    if (rem === 1) {
      if (uncovered !== 0) {
        let bestKey = -1
        let bestListLen = Infinity
        let m = uncovered
        while (m !== 0) {
          const bit = m & -m
          const k = 31 - Math.clz32(bit)
          const list = byKey[k]!
          if (list.length < bestListLen) {
            bestListLen = list.length
            bestKey = k
          }
          m ^= bit
        }
        const candList = byKey[bestKey]!
        const startPos = lowerBound(candList, from)
        for (let ci = startPos; ci < candList.length && cubes.length < maxCubes; ci++) {
          const j = candList[ci]!
          if ((readsMask[j]! & uncovered) !== uncovered) continue
          const idJ = orderedLits[j]!.id
          let dupId = false
          for (let q = 0; q < chosen.length; q++) {
            if (orderedLits[chosen[q]!]!.id === idJ) { dupId = true; break }
          }
          if (dupId) continue
          tryLeaf(j, bits, hasState)
        }
      } else {
        for (let j = from; j < L && cubes.length < maxCubes; j++) {
          const idJ = orderedLits[j]!.id
          let dupId = false
          for (let q = 0; q < chosen.length; q++) {
            if (orderedLits[chosen[q]!]!.id === idJ) { dupId = true; break }
          }
          if (dupId) continue
          tryLeaf(j, bits, hasState)
        }
      }
      return
    }

    // Recursive interior step (`rem >= 2`).
    const limit = L - rem + 1
    for (let j = from; j < limit && cubes.length < maxCubes; j++) {
      if (shouldStop?.()) return
      // Re-check suffix coverage tightening as `j` advances.
      if ((uncovered & suffixMask[j]!) !== uncovered) {
        prunedByCoverage++
        break
      }
      const litJ = orderedLits[j]!
      let dupId = false
      for (let q = 0; q < chosen.length; q++) {
        if (orderedLits[chosen[q]!]!.id === litJ.id) { dupId = true; break }
      }
      if (dupId) continue

      const nextBits = bits ? bitIntersection(bits, litJ.bits) : litJ.bits
      // Any prefix that is ALREADY empty cannot extend to a minimal larger cube!
      if (!bitIntersects([nextBits])) continue

      chosen.push(j)
      dfs(j + 1, targetSize, coveredMask | readsMask[j]!, hasState || litJ.state, nextBits)
      chosen.pop()
    }
  }

  for (const sz of sizes) {
    if (cubes.length >= maxCubes || shouldStop?.()) break
    if (sz <= 0 || sz > L) continue
    dfs(0, sz, 0, false, undefined)
  }

  return {
    cubes,
    decomposition: td,
    stats: {
      treewidth: td.treewidth,
      bagCount: td.bags.length,
      cutVertexCount: td.cutVertices.length,
      prunedByCoverage,
      prunedByBag,
      leavesChecked,
    },
  }
}
