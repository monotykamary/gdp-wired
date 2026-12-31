// Untrusted orbit-canonical symmetry quotienting for multi-sorted relational states and cubes.
//
// Uses deterministic 1-WL + 2-WL color refinement followed by individualization-refinement
// backtracking with exact twin-transposition and stabilizer-automorphism orbit pruning
// (nauty/bliss-style). Collapses k!-sized orbits of interchangeable sorts into a single
// exact canonical representative without enumerating k! permutations, while strictly
// respecting fixed params, explicit constants, value-carrying map defaults, and total-order sorts.
//
// Nothing here is trusted: every synthesized candidate law is verified independently by
// the unmodified kernel (`kernel/kernel.ts`).

import {type C, type E, type Machine, type State, cpair, partsOf as tupleOf, walk} from './machine.ts'
import {sampleStateText} from './sample-cache.ts'

export type SortSpec = {
  readonly name: string
  readonly size: number
  /** Totally ordered sorts fix every element to its order rank (0 < 1 < ... < size - 1). */
  readonly ordered?: boolean
  /** Specific elements fixed by params, constants, or offset-0 value-map defaults. */
  readonly pinned?: ReadonlySet<number>
}

export type HyperEdge = {
  /** Invariant integer relation/predicate/value tag. */
  readonly rel: number
  /** Dense vertex indices (0 .. numVertices - 1) in argument slot order. */
  readonly args: readonly number[]
}

export type CanonicalGraphResult = {
  /** Exact canonical string key: equal iff two multi-sorted colored hypergraphs are isomorphic. */
  readonly key: string
  /** Canonical relabeling permutation (maps old dense vertex index -> canonical dense vertex index). */
  readonly perm: Int32Array
  /** Diagnostics for profiling/tests. */
  readonly nodesVisited: number
  readonly automorphismsFound: number
  readonly used2WL: boolean
}

// Deterministic lexicographic comparator on number arrays.
function cmpNumArr(a: readonly number[], b: readonly number[]): number {
  const n = Math.min(a.length, b.length)
  for (let i = 0; i < n; i++) {
    const d = a[i]! - b[i]!
    if (d !== 0) return d
  }
  return a.length - b.length
}

// Compare two canonicalized edge arrays (already sorted lexicographically).
function cmpEdgeLists(a: readonly (readonly number[])[], b: readonly (readonly number[])[]): number {
  const n = Math.min(a.length, b.length)
  for (let i = 0; i < n; i++) {
    const d = cmpNumArr(a[i]!, b[i]!)
    if (d !== 0) return d
  }
  return a.length - b.length
}

// Serialize a sorted list of integer-encoded edges into a compact canonical string key.
function serializeEdges(edges: readonly (readonly number[])[]): string {
  let out = ''
  for (let i = 0; i < edges.length; i++) {
    if (i > 0) out += ';'
    const e = edges[i]!
    for (let j = 0; j < e.length; j++) {
      if (j > 0) out += ','
      out += String(e[j]!)
    }
  }
  return out
}

type IncidentEntry = {
  readonly edgeIdx: number
  readonly pos: number
}

/**
 * Exact 1-WL + 2-WL color refinement and individualization-refinement canonical labeling
 * for a multi-sorted colored relational hypergraph.
 *
 * Vertices are laid out densely by sort: sort `s` occupies `[sortOffsets[s], sortOffsets[s] + sorts[s].size)`.
 * Every returned permutation preserves sorts, fixes ordered sorts identically, and fixes every pinned element.
 */
export function canonicalizeRelationalGraph(
  sorts: readonly SortSpec[],
  edges: readonly HyperEdge[],
  opts: {enable2WL?: boolean} = {},
): CanonicalGraphResult {
  const enable2WL = opts.enable2WL !== false
  const sortOffsets: number[] = []
  let numV = 0
  for (const s of sorts) {
    sortOffsets.push(numV)
    numV += s.size
  }

  if (numV === 0) {
    return {key: '', perm: new Int32Array(0), nodesVisited: 1, automorphismsFound: 0, used2WL: false}
  }

  // Initial vertex coloring & pinned flags.
  const initColor = new Int32Array(numV)
  const isPinned = new Uint8Array(numV)
  const vertexSort = new Int32Array(numV)
  const freeSlotsBySort: number[][] = []
  let nextColor = 0

  for (let si = 0; si < sorts.length; si++) {
    const s = sorts[si]!
    const off = sortOffsets[si]!
    const freeSlots: number[] = []
    const freeColor = nextColor++
    for (let e = 0; e < s.size; e++) {
      const v = off + e
      vertexSort[v] = si
      if (s.ordered || s.pinned?.has(e)) {
        isPinned[v] = 1
        initColor[v] = nextColor++
      } else {
        initColor[v] = freeColor
        freeSlots.push(v)
      }
    }
    freeSlotsBySort.push(freeSlots)
  }

  // Compress initial colors densely to 0 .. k-1 in deterministic order.
  const compressColors = (raw: Int32Array): {colors: Int32Array, count: number} => {
    const map = new Map<number, number>()
    const uniq = [...new Set(raw)].sort((a, b) => a - b)
    uniq.forEach((c, idx) => map.set(c, idx))
    const out = new Int32Array(raw.length)
    for (let i = 0; i < raw.length; i++) out[i] = map.get(raw[i]!)!
    return {colors: out, count: uniq.length}
  }

  const base = compressColors(initColor)

  // Fast path: if all vertices are already pinned/ordered, identity is the unique valid permutation!
  if (base.count === numV) {
    const idPerm = new Int32Array(numV)
    for (let i = 0; i < numV; i++) idPerm[i] = i
    const relabeled = edges.map(e => [e.rel, ...e.args]).sort(cmpNumArr)
    return {
      key: serializeEdges(relabeled),
      perm: idPerm,
      nodesVisited: 1,
      automorphismsFound: 0,
      used2WL: false,
    }
  }

  // Precompute vertex-to-incident-edge adjacency lists.
  const incident: IncidentEntry[][] = Array.from({length: numV}, () => [])
  for (let ei = 0; ei < edges.length; ei++) {
    const args = edges[ei]!.args
    for (let p = 0; p < args.length; p++) {
      const v = args[p]!
      if (v >= 0 && v < numV) incident[v]!.push({edgeIdx: ei, pos: p})
    }
  }

  // Fast exact 1-WL color refinement.
  const refine1WL = (startColors: Int32Array, startCount: number): {colors: Int32Array, count: number} => {
    let colors = new Int32Array(startColors)
    let count = startCount
    if (count === numV || edges.length === 0) return {colors, count}

    const order = Array.from({length: numV}, (_, i) => i)
    for (let iter = 0; iter < numV; iter++) {
      // Build exact signature for each vertex: [curColor, sorted list of (rel, pos, color(args...))].
      const sigs: number[][] = new Array(numV)
      for (let v = 0; v < numV; v++) {
        const inc = incident[v]!
        if (inc.length === 0) {
          sigs[v] = [colors[v]!]
          continue
        }
        const tokens: number[][] = new Array(inc.length)
        for (let k = 0; k < inc.length; k++) {
          const {edgeIdx, pos} = inc[k]!
          const e = edges[edgeIdx]!
          const tok = new Array<number>(e.args.length + 2)
          tok[0] = e.rel
          tok[1] = pos
          for (let a = 0; a < e.args.length; a++) tok[a + 2] = colors[e.args[a]!]!
          tokens[k] = tok
        }
        tokens.sort(cmpNumArr)
        // Flatten [curColor, tokenCount, ...tokens with length sentinel -1] into a single exact signature.
        const flat: number[] = [colors[v]!, tokens.length]
        for (let k = 0; k < tokens.length; k++) {
          const tok = tokens[k]!
          flat.push(tok.length)
          for (let a = 0; a < tok.length; a++) flat.push(tok[a]!)
        }
        sigs[v] = flat
      }

      order.sort((u, v) => cmpNumArr(sigs[u]!, sigs[v]!))
      const next = new Int32Array(numV)
      let nextCount = 0
      for (let i = 0; i < numV; i++) {
        if (i > 0 && cmpNumArr(sigs[order[i - 1]!]!, sigs[order[i]!]!) !== 0) nextCount++
        next[order[i]!] = nextCount
      }
      nextCount++
      colors = next
      if (nextCount <= count || nextCount === numV) {
        count = nextCount
        break
      }
      count = nextCount
    }
    return {colors, count}
  }

  // Exact 2-WL pair color refinement (only invoked when 1-WL leaves ties and numV <= 16).
  let used2WL = false
  const refine2WL = (startColors: Int32Array, startCount: number): {colors: Int32Array, count: number} => {
    if (!enable2WL || startCount === numV || numV > 16 || edges.length === 0) {
      return {colors: startColors, count: startCount}
    }
    used2WL = true
    const pairCount = numV * numV

    // Precompute edges containing each ordered pair (u, v).
    const pairSigs: number[][] = new Array(pairCount)
    for (let u = 0; u < numV; u++) {
      for (let v = 0; v < numV; v++) {
        const toks: number[][] = []
        const incU = incident[u]!
        for (let k = 0; k < incU.length; k++) {
          const {edgeIdx, pos: posU} = incU[k]!
          const e = edges[edgeIdx]!
          for (let posV = 0; posV < e.args.length; posV++) {
            if (e.args[posV] !== v) continue
            const tok = new Array<number>(e.args.length + 3)
            tok[0] = e.rel
            tok[1] = posU
            tok[2] = posV
            for (let a = 0; a < e.args.length; a++) tok[a + 3] = startColors[e.args[a]!]!
            toks.push(tok)
          }
        }
        toks.sort(cmpNumArr)
        const flat: number[] = [u === v ? 1 : 0, startColors[u]!, startColors[v]!, toks.length]
        for (let k = 0; k < toks.length; k++) {
          const tok = toks[k]!
          flat.push(tok.length)
          for (let a = 0; a < tok.length; a++) flat.push(tok[a]!)
        }
        pairSigs[u * numV + v] = flat
      }
    }

    const pairOrder = Array.from({length: pairCount}, (_, i) => i)
    const assignRanks = (sigs: number[][]): {ranks: Int32Array, count: number} => {
      pairOrder.sort((a, b) => cmpNumArr(sigs[a]!, sigs[b]!))
      const ranks = new Int32Array(pairCount)
      let c = 0
      for (let i = 0; i < pairCount; i++) {
        if (i > 0 && cmpNumArr(sigs[pairOrder[i - 1]!]!, sigs[pairOrder[i]!]!) !== 0) c++
        ranks[pairOrder[i]!] = c
      }
      return {ranks, count: c + 1}
    }

    let {ranks: pairColors, count: pCount} = assignRanks(pairSigs)
    const maxRounds = Math.min(4, numV)
    for (let r = 0; r < maxRounds; r++) {
      const nextSigs: number[][] = new Array(pairCount)
      for (let u = 0; u < numV; u++) {
        const uOff = u * numV
        for (let v = 0; v < numV; v++) {
          // Encode multiset of (pairColors[u,w], pairColors[w,v]) as packed integers.
          const mult = new Array<number>(numV)
          for (let w = 0; w < numV; w++) {
            mult[w] = pairColors[uOff + w]! * pCount + pairColors[w * numV + v]!
          }
          mult.sort((a, b) => a - b)
          const sig = new Array<number>(numV + 1)
          sig[0] = pairColors[uOff + v]!
          for (let w = 0; w < numV; w++) sig[w + 1] = mult[w]!
          nextSigs[uOff + v] = sig
        }
      }
      const next = assignRanks(nextSigs)
      pairColors = next.ranks
      if (next.count <= pCount) break
      pCount = next.count
    }

    // Project pair colors back to vertex colors.
    const vSigs: number[][] = new Array(numV)
    for (let u = 0; u < numV; u++) {
      const row = new Array<number>(numV)
      const uOff = u * numV
      for (let v = 0; v < numV; v++) row[v] = pairColors[uOff + v]!
      row.sort((a, b) => a - b)
      vSigs[u] = [startColors[u]!, pairColors[uOff + u]!, ...row]
    }
    const vOrder = Array.from({length: numV}, (_, i) => i)
    vOrder.sort((a, b) => cmpNumArr(vSigs[a]!, vSigs[b]!))
    const out = new Int32Array(numV)
    let outCount = 0
    for (let i = 0; i < numV; i++) {
      if (i > 0 && cmpNumArr(vSigs[vOrder[i - 1]!]!, vSigs[vOrder[i]!]!) !== 0) outCount++
      out[vOrder[i]!] = outCount
    }
    outCount++
    return outCount > startCount ? refine1WL(out, outCount) : {colors: startColors, count: startCount}
  }

  const refine = (colors: Int32Array, count: number): {colors: Int32Array, count: number} => {
    const r1 = refine1WL(colors, count)
    if (r1.count === numV) return r1
    return refine2WL(r1.colors, r1.count)
  }

  // Convert a discrete coloring (count === numV) to a valid sort- and pin-preserving permutation
  // where `perm[oldV] = newV` (pinned elements stay at `oldV`, free elements of each sort are
  // assigned to the sort's free slots in ascending color order).
  const permFromDiscrete = (colors: Int32Array): Int32Array => {
    const perm = new Int32Array(numV)
    for (let si = 0; si < sorts.length; si++) {
      const s = sorts[si]!
      const off = sortOffsets[si]!
      const freeSlots = freeSlotsBySort[si]!
      for (let e = 0; e < s.size; e++) {
        const v = off + e
        if (isPinned[v]) perm[v] = v
      }
      if (freeSlots.length > 0) {
        const orderedFree = [...freeSlots].sort((a, b) => colors[a]! - colors[b]!)
        for (let i = 0; i < orderedFree.length; i++) {
          perm[orderedFree[i]!] = freeSlots[i]!
        }
      }
    }
    return perm
  }

  const relabelEdges = (perm: Int32Array): number[][] => {
    const out: number[][] = new Array(edges.length)
    for (let i = 0; i < edges.length; i++) {
      const e = edges[i]!
      const row = new Array<number>(e.args.length + 1)
      row[0] = e.rel
      for (let j = 0; j < e.args.length; j++) row[j + 1] = perm[e.args[j]!]!
      out[i] = row
    }
    out.sort(cmpNumArr)
    return out
  }

  // Check if swapping two vertices u and v (fixing all others) is an exact automorphism of the hypergraph.
  const isSwapAutomorphism = (u: number, v: number): boolean => {
    const incU = incident[u]!, incV = incident[v]!
    if (incU.length !== incV.length) return false
    if (incU.length === 0) return true
    const touched = new Set<number>()
    for (const x of incU) touched.add(x.edgeIdx)
    for (const x of incV) touched.add(x.edgeIdx)
    const orig: number[][] = []
    const swapped: number[][] = []
    for (const ei of touched) {
      const e = edges[ei]!
      const r1 = new Array<number>(e.args.length + 1)
      const r2 = new Array<number>(e.args.length + 1)
      r1[0] = e.rel
      r2[0] = e.rel
      for (let j = 0; j < e.args.length; j++) {
        const a = e.args[j]!
        r1[j + 1] = a
        r2[j + 1] = a === u ? v : a === v ? u : a
      }
      orig.push(r1)
      swapped.push(r2)
    }
    orig.sort(cmpNumArr)
    swapped.sort(cmpNumArr)
    return cmpEdgeLists(orig, swapped) === 0
  }

  const autos: Int32Array[] = []
  let bestForm: number[][] | undefined
  let bestPerm: Int32Array | undefined
  let nodesVisited = 0

  // Individualize vertex `v` in coloring `colors`, keeping all other colors intact.
  const individualize = (colors: Int32Array, v: number): {colors: Int32Array, count: number} => {
    const next = new Int32Array(numV)
    const target = colors[v]!
    let maxC = 0
    for (let i = 0; i < numV; i++) {
      const c = colors[i]!
      if (c > maxC) maxC = c
      if (i === v) next[i] = target
      else if (c >= target) next[i] = c + 1
      else next[i] = c
    }
    return {colors: next, count: maxC + 2}
  }

  // Pick the canonical target cell: smallest non-singleton color class (tie-break by lowest color id).
  const pickTargetCell = (colors: Int32Array, count: number): number[] => {
    const buckets: number[][] = Array.from({length: count}, () => [])
    for (let v = 0; v < numV; v++) buckets[colors[v]!]!.push(v)
    let best: number[] | undefined
    for (let c = 0; c < count; c++) {
      const b = buckets[c]!
      if (b.length > 1 && (!best || b.length < best.length)) best = b
    }
    return best!
  }

  // Search tree with exact automorphism + twin orbit pruning.
  const search = (colors: Int32Array, count: number, prefix: number[]): void => {
    nodesVisited++
    if (count === numV) {
      const perm = permFromDiscrete(colors)
      const form = relabelEdges(perm)
      if (!bestForm) {
        bestForm = form
        bestPerm = perm
      } else {
        const cmp = cmpEdgeLists(form, bestForm)
        if (cmp < 0) {
          bestForm = form
          bestPerm = perm
        } else if (cmp === 0 && bestPerm) {
          // perm(H) === bestPerm(H) => gamma = inv(perm) o bestPerm is an exact automorphism!
          const inv = new Int32Array(numV)
          for (let v = 0; v < numV; v++) inv[perm[v]!] = v
          const gamma = new Int32Array(numV)
          let nonTrivial = false
          for (let v = 0; v < numV; v++) {
            const img = inv[bestPerm[v]!]!
            gamma[v] = img
            if (img !== v) nonTrivial = true
          }
          if (nonTrivial) autos.push(gamma)
        }
      }
      return
    }

    const cell = pickTargetCell(colors, count)
    // Detect exact twin transpositions inside `cell` (collapses isolated/identical vertices in O(deg)).
    const pruned = new Uint8Array(numV)
    const markStabilizerOrbit = (seed: number) => {
      if (pruned[seed]) return
      const queue = [seed]
      pruned[seed] = 1
      for (let qi = 0; qi < queue.length; qi++) {
        const cur = queue[qi]!
        for (let ai = 0; ai < autos.length; ai++) {
          const g = autos[ai]!
          // Only apply automorphisms that fix the individualized prefix.
          let fixes = true
          for (let pi = 0; pi < prefix.length; pi++) {
            if (g[prefix[pi]!] !== prefix[pi]!) { fixes = false; break }
          }
          if (!fixes) continue
          const img = g[cur]!
          if (!pruned[img]) {
            pruned[img] = 1
            queue.push(img)
          }
        }
      }
    }

    for (let i = 0; i < cell.length; i++) {
      const v = cell[i]!
      if (pruned[v]) continue
      // Check exact twin transpositions against remaining unpruned siblings in `cell`.
      for (let j = i + 1; j < cell.length; j++) {
        const u = cell[j]!
        if (!pruned[u] && isSwapAutomorphism(v, u)) {
          const swap = new Int32Array(numV)
          for (let k = 0; k < numV; k++) swap[k] = k
          swap[v] = u
          swap[u] = v
          autos.push(swap)
          pruned[u] = 1
        }
      }
      const ind = individualize(colors, v)
      const ref = refine(ind.colors, ind.count)
      prefix.push(v)
      search(ref.colors, ref.count, prefix)
      prefix.pop()
      markStabilizerOrbit(v)
    }
  }

  const root = refine(base.colors, base.count)
  search(root.colors, root.count, [])

  return {
    key: serializeEdges(bestForm ?? []),
    perm: bestPerm ?? new Int32Array(numV),
    nodesVisited,
    automorphismsFound: autos.length,
    used2WL,
  }
}

// ---------------------------------------------------------------------------
// 1. Multi-Sorted Relational State Canonicalizer (for small-instance BFS)
// ---------------------------------------------------------------------------

export type MapSymLayout = {
  readonly map: string
  /** Key slot sort names (length 1 for plain maps, >= 2 for radix/tuple maps). */
  readonly keySorts: readonly string[]
  readonly tupled: boolean
  readonly radixN?: number
  readonly radixC?: number
  /** If the map's values are elements of a symmetric sort, its sort name and encoding offset (e.g. +1 when 0=nil). */
  readonly valueSort?: string
  readonly valueOffset?: number
}

export type MachineSymmetryConfig = {
  /** Sort specs (without per-instance param pins yet). */
  readonly symmetricSorts: readonly string[]
  /** Static element pins per sort (from explicit constants or offset-0 default values). */
  readonly staticPins: ReadonlyMap<string, ReadonlySet<number>>
  /** Params that name an element of a symmetric sort (pinned per instance to `params[p]`). */
  readonly paramPins: readonly {readonly param: string, readonly sort: string}[]
  /** Map layouts for decoding keys and value-carrying maps. */
  readonly mapLayouts: readonly MapSymLayout[]
  /** Whether symmetry quotienting is active (at least one symmetric sort). */
  readonly active: boolean
}

export type KeySortsView = {
  readonly find: (s: string) => string
  readonly plainRead: readonly string[]
  readonly composedMaps: readonly string[]
  readonly arity: ReadonlyMap<string, number>
  readonly tupled: ReadonlySet<string>
}

export type AnalyzeSymmetryInput = {
  readonly machine: Machine
  readonly sorts: readonly string[]
  readonly keySorts: KeySortsView
  readonly pairing?: {readonly n: number, readonly c: number}
  readonly ordered: (sort: string) => boolean
  readonly valueSort: (map: string) => string | undefined
  readonly elementOf: ReadonlyMap<string, string>
  readonly bounding: ReadonlyMap<string, ReadonlySet<string>>
  readonly paramSortEq: (param: string, sort: string) => boolean
}

/**
 * Soundly determine which sorts of `machine` admit BFS orbit-canonical symmetry quotienting,
 * including sorts with pinned element params (e.g. `first` in `distributed_lock`) and
 * value-carrying maps (e.g. `Src`/`Dst`/`Link` in `learning_switch_i4`).
 */
export function analyzeMachineSymmetry(input: AnalyzeSymmetryInput): MachineSymmetryConfig {
  const {machine: m, sorts, keySorts: ks, pairing, ordered, valueSort, elementOf, bounding, paramSortEq} = input
  const empty: MachineSymmetryConfig = {
    symmetricSorts: [],
    staticPins: new Map(),
    paramPins: [],
    mapLayouts: [],
    active: false,
  }
  // Ordered collections (`leasts`) and histories break arbitrary element permutations.
  if (m.leasts && Object.keys(m.leasts).length > 0) return empty
  if (m.history) return empty

  const mapNames = Object.keys(m.maps ?? {})
  if (mapNames.length === 0) return empty

  // Build key layouts for every map; if any map has an unknown key layout, conservatively disable symmetry.
  const mapLayouts: MapSymLayout[] = []
  for (const mp of mapNames) {
    const ar = ks.arity.get(mp)
    let keyLayout: string[] | undefined
    let tupled = false
    if (ks.plainRead.includes(mp)) keyLayout = [ks.find(`M:${mp}`)]
    else if (ks.composedMaps.includes(mp) && pairing?.n) keyLayout = [ks.find('hi'), ks.find('lo')]
    else if (ar && (pairing?.n || ks.tupled.has(mp))) {
      keyLayout = Array.from({length: ar}, (_, i) => ks.find(`${mp}:${i}`))
      tupled = ks.tupled.has(mp)
    }
    if (!keyLayout) return empty
    mapLayouts.push({
      map: mp,
      keySorts: keyLayout,
      tupled,
      ...(pairing?.n && !tupled && keyLayout.length >= 2 ? {radixN: pairing.n, radixC: pairing.c} : {}),
    })
  }

  // Detect sorts stored in state scalars (conservatively disqualified).
  const storedInScalar = new Set<string>()
  const stateJson = JSON.stringify(m.step.state ?? {})
  for (const inp of m.inputs) {
    if (stateJson.includes(`"name":"${inp}"`)) storedInScalar.add(ks.find(inp))
  }

  // Detect sorts used in arithmetic (+, -, *, prod, min, max) outside pure key composition or pure map-value offsets.
  const arithmeticSorts = new Set<string>()
  const inputSet = new Set(m.inputs)
  const checkArith = (e: E, inKeyPos: boolean): void => {
    if (e.op === 'add' || e.op === 'sub' || e.op === 'min' || e.op === 'max') {
      if (!inKeyPos) {
        const checkSide = (side: E, other: E) => {
          if (side.op === 'var' && inputSet.has(side.name)) {
            // Allow `v + c` ONLY when directly written to a map value (handled separately below);
            // here any arithmetic in flags/assume/state disqualifies the sort.
            if (!(e.op === 'add' && other.op === 'const')) arithmeticSorts.add(ks.find(side.name))
          }
        }
        checkSide(e.a, e.b)
        checkSide(e.b, e.a)
        // Even `v + c` inside flags or assume (like ring's `n + 1 == size`) breaks unordered symmetry!
        walk(e, o => {
          if (o.op === 'var' && inputSet.has(o.name as string)) arithmeticSorts.add(ks.find(o.name as string))
        })
      }
      return
    }
    if (e.op === 'mul' || e.op === 'prod') {
      if (!inKeyPos) {
        walk(e, o => {
          if (o.op === 'var' && inputSet.has(o.name as string)) arithmeticSorts.add(ks.find(o.name as string))
        })
      }
      return
    }
    if (e.op === 'get') {
      checkArith(e.key, true)
      return
    }
    if (e.op === 'if') {
      checkArithC(e.c)
      checkArith(e.then, inKeyPos)
      checkArith(e.else, inKeyPos)
    }
  }
  const checkArithC = (c: C): void => {
    if (c.op === 'and' || c.op === 'or') c.xs.forEach(checkArithC)
    else if (c.op === 'not') checkArithC(c.x)
    else if (c.op === 'all') checkArithC(c.c)
    else if (c.op === '<' || c.op === '<=' || c.op === '=') {
      checkArith(c.a, false)
      checkArith(c.b, false)
    }
  }
  for (const c of Object.values(m.step.flags ?? {})) checkArithC(c)
  if (m.assume) checkArithC(m.assume)
  if (m.pre) checkArithC(m.pre)
  for (const e of Object.values(m.step.state ?? {})) checkArith(e, false)
  // Also check conditions inside map updates (e.g. `if k = n + 1`) for arithmetic on inputs.
  const checkMapConds = (e: E): void => {
    if (e.op === 'if') { checkArithC(e.c); checkMapConds(e.then); checkMapConds(e.else) }
  }
  for (const upd of Object.values(m.step.maps ?? {})) checkMapConds(upd.value)

  // Check counts: a count body that compares its bound key against constants or uses arithmetic breaks symmetry.
  const countBadSorts = new Set<string>()
  for (const decl of Object.values(m.counts ?? {})) {
    const boundVars = new Set([decl.j, decl.key, ...(decl.lo ? [decl.lo] : [])])
    walk(decl.body, o => {
      if (o.op === '<' || o.op === '<=' || o.op === 'add' || o.op === 'sub' || o.op === 'mul') {
        const a = o.a as E | undefined, b = o.b as E | undefined
        const mentionsBound = (t?: E) => t?.op === 'var' && boundVars.has(t.name)
        if (mentionsBound(a) || mentionsBound(b)) {
          // Conservatively disallow symmetry on any sort referenced by a non-equality count body.
          for (const s of sorts) countBadSorts.add(s)
        }
      }
    })
  }

  // Analyze value-carrying maps: for each map `mp` whose value sort is a key sort `vs`,
  // determine whether every written leaf is either:
  //   - the map's own value `mp[k]`,
  //   - `0` (nil / default),
  //   - an input `v` of sort `vs` (offset 0), OR `v + c` (offset c > 0).
  const valueBadSorts = new Set<string>()
  const enrichedLayouts: MapSymLayout[] = []
  const staticPins = new Map<string, Set<number>>()
  const addStaticPin = (sort: string, val: number) => {
    let set = staticPins.get(sort)
    if (!set) { set = new Set(); staticPins.set(sort, set) }
    set.add(val)
  }

  const leavesOf = (e: E): E[] => (e.op === 'if' ? [...leavesOf(e.then), ...leavesOf(e.else)] : [e])
  for (const lay of mapLayouts) {
    const mp = lay.map
    const vs = valueSort(mp)
    if (!vs || !sorts.includes(vs)) {
      enrichedLayouts.push(lay)
      continue
    }
    const upd = m.step.maps?.[mp]
    if (!upd) {
      valueBadSorts.add(vs)
      enrichedLayouts.push(lay)
      continue
    }
    const offsets = new Set<number>()
    let ok = true
    for (const lf of leavesOf(upd.value)) {
      if (lf.op === 'get' && lf.map === mp) continue
      if (lf.op === 'const' && lf.value === (m.maps?.[mp] ?? 0)) continue
      if (lf.op === 'var' && inputSet.has(lf.name) && ks.find(lf.name) === vs) {
        offsets.add(0)
        continue
      }
      if (
        lf.op === 'add' &&
        lf.a.op === 'var' &&
        inputSet.has(lf.a.name) &&
        ks.find(lf.a.name) === vs &&
        lf.b.op === 'const' &&
        lf.b.value > 0
      ) {
        offsets.add(lf.b.value)
        continue
      }
      ok = false
      break
    }
    if (!ok || offsets.size !== 1) {
      valueBadSorts.add(vs)
      enrichedLayouts.push(lay)
      continue
    }
    const offset = [...offsets][0]!
    const defVal = m.maps?.[mp] ?? 0
    // If offset === 0, the map's default value coincides with an element of `vs`; pin it so
    // default cells remain invariant under every permutation of `vs`!
    if (offset === 0) addStaticPin(vs, defVal)
    else if (defVal >= offset) addStaticPin(vs, defVal - offset)
    enrichedLayouts.push({...lay, valueSort: vs, valueOffset: offset})
  }

  // Pin any explicit integer constant directly compared with an input/key of a sort (e.g., `k = 0`).
  walk([m.step, m.assume], o => {
    if (o.op === '=') {
      const a = o.a as E, b = o.b as E
      if (a.op === 'var' && inputSet.has(a.name) && b.op === 'const') addStaticPin(ks.find(a.name), b.value)
      if (b.op === 'var' && inputSet.has(b.name) && a.op === 'const') addStaticPin(ks.find(b.name), a.value)
    }
  })

  // Collect params that name an element of a sort vs params that bound its size.
  const paramPins: {param: string, sort: string}[] = []
  const paramBadSorts = new Set<string>()
  for (const p of m.params) {
    const elSort = elementOf.get(p)
    if (elSort && sorts.includes(elSort)) {
      paramPins.push({param: p, sort: elSort})
      continue
    }
    const boundedSorts = bounding.get(p)
    for (const s of sorts) {
      if (boundedSorts?.has(s)) continue // `k < size` is a symmetric domain size bound!
      if (paramSortEq(p, s)) {
        // Param compared with sort `s` (e.g. `k = first` or `e >= e1`): pin `params[p]` in `s`!
        paramPins.push({param: p, sort: s})
      }
    }
  }

  // Function-argument or function-output sorts cannot be freely permuted in BFS.
  const fnSorts = new Set<string>()
  for (const f of Object.keys(m.fns ?? {})) fnSorts.add(ks.find(`F:${f}`))

  const symmetricSorts = sorts.filter(
    q =>
      !ordered(q) &&
      !storedInScalar.has(q) &&
      !arithmeticSorts.has(q) &&
      !countBadSorts.has(q) &&
      !valueBadSorts.has(q) &&
      !paramBadSorts.has(q) &&
      !fnSorts.has(q),
  )

  return {
    symmetricSorts,
    staticPins,
    paramPins,
    mapLayouts: enrichedLayouts,
    active: symmetricSorts.length > 0,
  }
}

/**
 * Decode a map's integer key into its component digits according to `lay`.
 */
function decodeMapKey(k: number, lay: MapSymLayout): number[] {
  const ar = lay.keySorts.length
  if (ar === 1) return [k]
  if (lay.tupled) return tupleOf(k, ar)
  const n = lay.radixN ?? 1
  const c = lay.radixC ?? 0
  if (k < c) return [k]
  const digits = new Array<number>(ar)
  let r = k - c
  for (let i = ar - 1; i >= 0; i--) {
    digits[i] = i === 0 ? r : r % n
    r = Math.floor(r / n)
  }
  return digits
}

/**
 * Compute an exact orbit-canonical state key for small-instance BFS deduplication.
 *
 * When `config.active` is false, falls back immediately to `sampleStateText` with zero overhead.
 */
export function canonicalStateKey(
  params: Record<string, number>,
  st: State,
  defaults: Record<string, number>,
  config: MachineSymmetryConfig,
  sortSizes: ReadonlyMap<string, number>,
): string {
  if (!config.active) return sampleStateText(params, st, defaults)

  // Determine active domain sizes and per-instance pins for each symmetric sort.
  const symIndex = new Map<string, number>()
  const sortSpecs: SortSpec[] = []
  const sortOffsets: number[] = []
  let totalV = 0

  for (const s of config.symmetricSorts) {
    const domSize = sortSizes.get(s) ?? 0
    if (domSize <= 1) continue
    const pins = new Set<number>(config.staticPins.get(s) ?? [])
    for (const pp of config.paramPins) {
      if (pp.sort === s) {
        const pv = params[pp.param]
        if (pv !== undefined && pv >= 0 && pv < domSize) pins.add(pv)
      }
    }
    // Also pin any active map default for offset-0 value-carrying maps if bulk writes changed `st.defaults`.
    for (const lay of config.mapLayouts) {
      if (lay.valueSort === s && (lay.valueOffset ?? 0) === 0) {
        const d = st.defaults?.[lay.map] ?? defaults[lay.map] ?? 0
        if (d >= 0 && d < domSize) pins.add(d)
      }
    }
    // If <= 1 element remains unpinned, this sort contributes no non-trivial symmetry.
    if (domSize - pins.size <= 1) continue
    symIndex.set(s, sortSpecs.length)
    sortOffsets.push(totalV)
    sortSpecs.push({name: s, size: domSize, ordered: false, pinned: pins})
    totalV += domSize
  }

  if (sortSpecs.length === 0) return sampleStateText(params, st, defaults)

  // Encode all non-default map cells into colored hyperedges over the symmetric vertices.
  // Non-symmetric key coordinates and cell values are folded into exact integer relation tags.
  const relIds = new Map<string, number>()
  const relIdOf = (tag: string): number => {
    const old = relIds.get(tag)
    if (old !== undefined) return old
    const id = relIds.size
    relIds.set(tag, id)
    return id
  }

  const edges: HyperEdge[] = []
  const fixedCells: string[] = []

  for (let mi = 0; mi < config.mapLayouts.length; mi++) {
    const lay = config.mapLayouts[mi]!
    const cells = st.maps[lay.map]
    if (!cells || cells.size === 0) continue
    const defVal = st.defaults?.[lay.map] ?? defaults[lay.map] ?? 0
    const valSymIdx = lay.valueSort ? symIndex.get(lay.valueSort) : undefined
    const valOff = lay.valueOffset ?? 0

    for (const [k, v] of cells) {
      if (v === defVal) continue
      const parts = decodeMapKey(k, lay)
      const args: number[] = []
      let tag = `${mi}:`

      if (parts.length !== lay.keySorts.length) {
        // Key outside radix offset `c` — fixed verbatim.
        fixedCells.push(`${mi}@${k}=${v}`)
        continue
      }

      for (let pi = 0; pi < parts.length; pi++) {
        const d = parts[pi]!
        const si = symIndex.get(lay.keySorts[pi]!)
        if (si !== undefined) {
          if (d >= 0 && d < sortSpecs[si]!.size) {
            args.push(sortOffsets[si]! + d)
            tag += '*,'
          } else {
            tag += `${d},`
          }
        } else {
          tag += `${d},`
        }
      }

      if (valSymIdx !== undefined && v >= valOff && v - valOff < sortSpecs[valSymIdx]!.size) {
        args.push(sortOffsets[valSymIdx]! + (v - valOff))
        tag += '=*'
      } else {
        tag += `=${v}`
      }

      if (args.length === 0) {
        fixedCells.push(`${mi}@${k}=${v}`)
      } else {
        edges.push({rel: relIdOf(tag), args})
      }
    }
  }

  // Remap relation IDs deterministically by sorted tag string so canonical keys do NOT depend
  // on Map insertion order across equivalent states!
  const sortedTags = [...relIds.keys()].sort()
  const tagToCanonId = new Int32Array(sortedTags.length)
  for (let i = 0; i < sortedTags.length; i++) {
    tagToCanonId[relIds.get(sortedTags[i]!)!] = i
  }
  const canonEdges: HyperEdge[] = edges.map(e => ({rel: tagToCanonId[e.rel]!, args: e.args}))

  const res = canonicalizeRelationalGraph(sortSpecs, canonEdges)
  fixedCells.sort()

  // Include sorted relation tag vocabulary + canonical edge encoding + params/scalars/defaults.
  return `S|${JSON.stringify(params)}|${JSON.stringify(st.scalars)}|${JSON.stringify(st.defaults ?? null)}|${sortedTags.join('|')}|${fixedCells.join(';')}|${res.key}`
}

// ---------------------------------------------------------------------------
// 2. Multi-Sorted Relational Cube Canonicalizer (for minimal-cube search)
// ---------------------------------------------------------------------------

export type CubeLiteralSpec = {
  /** Invariant tag identifying relation/op/constant/value (independent of variable names). */
  readonly tag: string
  /** Ordered bound key indices (0 .. numKeys - 1) referenced by this literal. */
  readonly args: readonly number[]
}

/**
 * Compute an exact orbit-canonical key for a cube over multi-sorted universally quantified keys.
 *
 * Unlike BFS states, in a universally quantified cube ALL bound variables of the same sort are
 * interchangeable (even for an ordered sort, because order comparisons `x < y` are explicit
 * directed hyperedges in `cubeLits`!).
 */
export function canonicalizeCube(
  keySorts: readonly string[],
  cubeLits: readonly CubeLiteralSpec[],
): string {
  const numKeys = keySorts.length
  if (numKeys === 0 || cubeLits.length === 0) {
    return cubeLits.map(l => l.tag).sort().join('&')
  }

  // Group key indices by sort name (deterministic sort order).
  const uniqueSorts = [...new Set(keySorts)].sort()
  const sortKeyLists = new Map<string, number[]>(uniqueSorts.map(s => [s, []]))
  for (let i = 0; i < numKeys; i++) sortKeyLists.get(keySorts[i]!)!.push(i)

  const sortSpecs: SortSpec[] = []
  const oldToDense = new Int32Array(numKeys)
  let offset = 0
  for (const s of uniqueSorts) {
    const members = sortKeyLists.get(s)!
    sortSpecs.push({name: s, size: members.length, ordered: false})
    for (let i = 0; i < members.length; i++) oldToDense[members[i]!] = offset + i
    offset += members.length
  }

  // Assign deterministic integer IDs to literal tags by lexicographic tag order.
  const uniqueTags = [...new Set(cubeLits.map(l => l.tag))].sort()
  const tagToId = new Map<string, number>(uniqueTags.map((t, i) => [t, i]))

  const edges: HyperEdge[] = []
  const zeroArgTags: string[] = []
  for (const l of cubeLits) {
    if (l.args.length === 0) {
      zeroArgTags.push(l.tag)
    } else {
      const denseArgs = new Array<number>(l.args.length)
      for (let i = 0; i < l.args.length; i++) denseArgs[i] = oldToDense[l.args[i]!]!
      edges.push({rel: tagToId.get(l.tag)!, args: denseArgs})
    }
  }
  zeroArgTags.sort()

  const res = canonicalizeRelationalGraph(sortSpecs, edges)
  return `C|${uniqueSorts.join(',')}|${uniqueTags.join('|')}|${zeroArgTags.join(',')}|${res.key}`
}

/**
 * Helper: apply a sort-preserving element renaming to a State (useful for orbit-invariance
 * verification and tests).
 */
export function renameStateByLayouts(
  st: State,
  defaults: Record<string, number>,
  mapLayouts: readonly MapSymLayout[],
  renamings: ReadonlyMap<string, readonly number[]>,
): State {
  const newMaps: Record<string, Map<number, number>> = {}
  const renElem = (sort: string, val: number): number => {
    const pm = renamings.get(sort)
    return pm && val >= 0 && val < pm.length ? pm[val]! : val
  }
  for (const lay of mapLayouts) {
    const cells = st.maps[lay.map]
    if (!cells) continue
    const defVal = st.defaults?.[lay.map] ?? defaults[lay.map] ?? 0
    const next = new Map<number, number>()
    for (const [k, v] of cells) {
      if (v === defVal) continue
      const parts = decodeMapKey(k, lay)
      let newKey = k
      if (parts.length === lay.keySorts.length) {
        const mapped = parts.map((d, i) => renElem(lay.keySorts[i]!, d))
        if (lay.keySorts.length === 1) newKey = mapped[0]!
        else if (lay.tupled) newKey = mapped.slice(0, -1).reduceRight((b, a) => cpair(a, b), mapped.at(-1)!)
        else newKey = (lay.radixC ?? 0) + mapped.reduce((acc, d) => acc * (lay.radixN ?? 1) + d, 0)
      }
      let newVal = v
      if (lay.valueSort) {
        const off = lay.valueOffset ?? 0
        if (v >= off) newVal = renElem(lay.valueSort, v - off) + off
      }
      next.set(newKey, newVal)
    }
    newMaps[lay.map] = next
  }
  return {
    scalars: {...st.scalars},
    maps: newMaps,
    ...(st.defaults ? {defaults: {...st.defaults}} : {}),
  }
}
