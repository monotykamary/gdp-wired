// Modular assume-guarantee compositional contracts (`contract`, `proveContract`, `proveWithContracts`).
//
// Each provider rule proves a small interface contract (invariants + step guarantees over exported scalars/maps)
// once in isolation. Downstream consumer rules prove their own laws against a contract-abstracted machine where
// provider internals are erased and provider steps are replaced by arbitrary environment transitions constrained
// solely by the proven contract. Every check is discharged by the existing trusted kernel (`proveSteps` /
// `proveStepLaws`) with zero new trusted code.
import {type C, type E, type Law, type Machine, type MapUpdate, all, n, same, walk, x} from './machine.ts'
import {type MapRef, type ProveOptions, type Rule, type StepLaw, type Term, type Verdict, proveSteps} from './dsl.ts'
import {proveStepLaws} from '../kernel/prove.ts'
import {substC} from '../kernel/kernel.ts'
import {sha256Hex} from './sha256.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>

// Read-only view of an exported contract map (exposes reads & predicates, omits `.set`/`.bump`/`.each`).
export type ReadonlyMapRef = Pick<
  MapRef,
  'name' | 'init' | 'at' | 'has' | 'subsetOf' | 'disjointFrom' | 'sameAs' | 'within' | 'sizeBelow' | 'sum'
>

// Typed read-only environment added to a consumer rule via `rule.assumesContract(spec)`.
export type ContractReadEnv<Scalars extends string = never, Maps extends string = never> =
  {[K in Scalars]: Term} & {[K in Maps]: ReadonlyMapRef}

export type ContractSpec<Scalars extends string = string, Maps extends string = string> = {
  readonly name: string
  readonly params: readonly string[]
  readonly exports: {
    readonly scalars: readonly Scalars[]
    readonly maps: readonly Maps[]
  }
  readonly invariants: readonly Law[]
  readonly stepGuarantees: readonly StepLaw[]
  readonly digest: string
}

export type ContractInput<Scalars extends string = string, Maps extends string = string> = {
  params?: readonly string[]
  exports: {
    scalars?: readonly Scalars[]
    maps?: readonly Maps[]
  }
  invariants?: readonly Law[]
  stepGuarantees?: readonly StepLaw[]
}

export type MapWriteShape = 'none' | 'point' | 'each'

export type ContractCertificate<Scalars extends string = string, Maps extends string = string> = {
  readonly verified: boolean
  readonly proven: boolean
  readonly checked: boolean
  readonly provider: string
  readonly contract: ContractSpec<Scalars, Maps>
  readonly digest: string
  readonly initialScalars: Record<string, E>
  readonly initialMaps: Record<string, number>
  readonly mapWriteShapes: Record<string, MapWriteShape>
  readonly pre?: C
  readonly verdict: Verdict
}

function collectFreeNames(node: unknown, bound: ReadonlySet<string> = new Set()): {vars: Set<string>, maps: Set<string>} {
  const vars = new Set<string>()
  const maps = new Set<string>()
  const visit = (cur: unknown, b: ReadonlySet<string>) => {
    if (!cur || typeof cur !== 'object') return
    if (Array.isArray(cur)) { for (const item of cur) visit(item, b); return }
    const o = cur as Record<string, unknown>
    if (o.op === 'all') {
      const next = new Set(b)
      if (typeof o.key === 'string') next.add(o.key)
      if (Array.isArray(o.keys)) for (const k0 of o.keys) if (typeof k0 === 'string') next.add(k0)
      visit(o.c, next)
      return
    }
    if (o.op === 'var' && typeof o.name === 'string') {
      const raw = o.name.endsWith("'") ? o.name.slice(0, -1) : o.name
      if (!b.has(raw)) vars.add(raw)
    }
    if (o.op === 'get' && typeof o.map === 'string') {
      const raw = o.map.endsWith("'") ? o.map.slice(0, -1) : o.map
      maps.add(raw)
    }
    for (const val of Object.values(o)) visit(val, b)
  }
  visit(node, bound)
  return {vars, maps}
}

function contractDigest(spec: Omit<ContractSpec, 'digest'>): string {
  return sha256Hex(JSON.stringify({
    name: spec.name,
    params: [...spec.params],
    exports: {scalars: [...spec.exports.scalars], maps: [...spec.exports.maps]},
    invariants: spec.invariants,
    stepGuarantees: spec.stepGuarantees,
  }))
}

// Declare an assume-guarantee interface contract over exported scalars/maps and shared parameters.
export function contract<
  const Scalars extends string = never,
  const Maps extends string = never,
>(name: string, input: ContractInput<Scalars, Maps>): ContractSpec<Scalars, Maps> {
  const scalars: Scalars[] = [...(input.exports.scalars ?? [])]
  const maps: Maps[] = [...(input.exports.maps ?? [])]
  const invariants = [...(input.invariants ?? [])]
  const stepGuarantees = [...(input.stepGuarantees ?? [])]
  if (scalars.length + maps.length === 0) {
    throw new Error(`contract "${name}": must export at least one scalar or map`)
  }
  const exportedScalars = new Set<string>(scalars)
  const exportedMaps = new Set<string>(maps)

  // Infer params from laws/stepGuarantees when not explicitly listed, and ensure no leaked unexported maps.
  const inferredParams = new Set<string>(input.params ?? [])
  const checkScope = (label: string, node: unknown, binders: readonly string[]) => {
    const {vars, maps: usedMaps} = collectFreeNames(node, new Set(binders))
    for (const mp of usedMaps) {
      if (!exportedMaps.has(mp)) {
        throw new Error(`contract "${name}" (${label}): reads unexported map "${mp}"`)
      }
    }
    for (const vr of vars) {
      if (!exportedScalars.has(vr)) {
        if (input.params && !inferredParams.has(vr)) {
          throw new Error(`contract "${name}" (${label}): reads undeclared variable "${vr}"`)
        }
        inferredParams.add(vr)
      }
    }
  }
  for (const law of invariants) {
    const binders = [...(law.forall ? [law.forall] : []), ...(law.keys ?? [])]
    checkScope(`invariant "${law.name}"`, law.holds, binders)
  }
  for (const sl of stepGuarantees) {
    if (sl.steps && sl.steps > 1) {
      throw new Error(`contract "${name}" (stepGuarantee "${sl.name}"): only 1-step guarantees are supported`)
    }
    const binders = [...(sl.forall ? [sl.forall] : []), ...(sl.keys ?? [])]
    if (sl.when) checkScope(`stepGuarantee "${sl.name}".when`, sl.when, binders)
    checkScope(`stepGuarantee "${sl.name}".then`, sl.then, binders)
  }

  const base: Omit<ContractSpec<Scalars, Maps>, 'digest'> = {
    name,
    params: [...inferredParams].sort(),
    exports: {scalars, maps},
    invariants,
    stepGuarantees,
  }
  return {...base, digest: contractDigest(base)}
}

// Prove that `provider` satisfies every invariant and step guarantee in `spec`, returning a verified certificate.
export function proveContract<Scalars extends string = string, Maps extends string = string>(
  provider: AnyRule,
  spec: ContractSpec<Scalars, Maps>,
  opts: ProveOptions & {extraLaws?: Law[]} = {},
): ContractCertificate<Scalars, Maps> {
  const m = provider.machine
  for (const p of spec.params) {
    if (!m.params.includes(p)) {
      throw new Error(`proveContract(${provider.name}, ${spec.name}): provider is missing param "${p}"`)
    }
  }
  for (const s of spec.exports.scalars) {
    if (!(s in m.state)) {
      throw new Error(`proveContract(${provider.name}, ${spec.name}): provider is missing scalar "${s}"`)
    }
  }
  for (const mp of spec.exports.maps) {
    if (!(mp in (m.maps ?? {}))) {
      throw new Error(`proveContract(${provider.name}, ${spec.name}): provider is missing map "${mp}"`)
    }
  }

  const extra = opts.extraLaws ?? []
  const lawsToProve = [...extra, ...spec.invariants]
  const verdict = proveSteps(provider, lawsToProve, [...spec.stepGuarantees], opts)
  const verified = verdict.proven === true && verdict.checked === true

  const initialScalars: Record<string, E> = {}
  for (const s of spec.exports.scalars) initialScalars[s] = m.state[s]!
  const initialMaps: Record<string, number> = {}
  const mapWriteShapes: Record<string, MapWriteShape> = {}
  for (const mp of spec.exports.maps) {
    initialMaps[mp] = m.maps![mp]!
    const upd = m.step.maps?.[mp]
    mapWriteShapes[mp] = !upd ? 'none' : 'each' in upd ? 'each' : 'point'
  }

  return {
    verified,
    proven: verdict.proven,
    checked: verdict.checked,
    provider: m.name,
    contract: spec,
    digest: spec.digest,
    initialScalars,
    initialMaps,
    mapWriteShapes,
    ...(m.pre ? {pre: m.pre} : {}),
    verdict,
  }
}

// Rewrite primed variables and primed map reads inside a contract's step guarantee for an abstract environment turn.
function instantiateAbstractStepGuarantee(
  c: C,
  scalarNext: ReadonlyMap<string, E>,
  mapNext: ReadonlyMap<string, {key: E, value: E}>,
): C {
  const rwE = (e: E): E => {
    switch (e.op) {
      case 'const': return e
      case 'var': {
        if (e.name.endsWith("'")) {
          const base = e.name.slice(0, -1)
          return scalarNext.get(base) ?? x(base)
        }
        return e
      }
      case 'get': {
        const key = rwE(e.key)
        if (e.map.endsWith("'")) {
          const base = e.map.slice(0, -1)
          const upd = mapNext.get(base)
          if (!upd) return {op: 'get', map: base, key}
          return {op: 'if', c: same(key, upd.key), then: upd.value, else: {op: 'get', map: base, key}}
        }
        return {op: 'get', map: e.map, key}
      }
      case 'mul': case 'proj': return {...e, a: rwE(e.a)}
      case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup':
        return {...e, a: rwE(e.a), b: rwE(e.b)}
      case 'if': return {op: 'if', c: rwC(e.c), then: rwE(e.then), else: rwE(e.else)}
    }
  }
  const rwC = (cc: C): C => {
    switch (cc.op) {
      case 'flag': return cc
      case 'not': return {op: 'not', x: rwC(cc.x)}
      case 'and': case 'or': return {op: cc.op, xs: cc.xs.map(rwC)}
      case '<': case '<=': case '=': return {...cc, a: rwE(cc.a), b: rwE(cc.b)}
      case 'all': return {...cc, c: rwC(cc.c)}
    }
  }
  return rwC(c)
}

function instantiatePostInvariant(
  law: Law,
  scalarNext: ReadonlyMap<string, E>,
  mapNext: ReadonlyMap<string, {key: E, value: E}>,
): C[] {
  const substBody = (body: C): C => {
    const rwE = (e: E): E => {
      switch (e.op) {
        case 'const': return e
        case 'var': return scalarNext.get(e.name) ?? e
        case 'get': {
          const key = rwE(e.key)
          const upd = mapNext.get(e.map)
          if (!upd) return {op: 'get', map: e.map, key}
          return {op: 'if', c: same(key, upd.key), then: upd.value, else: {op: 'get', map: e.map, key}}
        }
        case 'mul': case 'proj': return {...e, a: rwE(e.a)}
        case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup':
          return {...e, a: rwE(e.a), b: rwE(e.b)}
        case 'if': return {op: 'if', c: rwC(e.c), then: rwE(e.then), else: rwE(e.else)}
      }
    }
    const rwC = (cc: C): C => {
      switch (cc.op) {
        case 'flag': return cc
        case 'not': return {op: 'not', x: rwC(cc.x)}
        case 'and': case 'or': return {op: cc.op, xs: cc.xs.map(rwC)}
        case '<': case '<=': case '=': return {...cc, a: rwE(cc.a), b: rwE(cc.b)}
        case 'all': return {...cc, c: rwC(cc.c)}
      }
    }
    return rwC(body)
  }

  if (!law.forall && !law.keys?.length) return [substBody(law.holds)]
  if (law.keys && law.keys.length > 1) return []
  const binder = law.forall ?? law.keys![0]!
  const out: C[] = []
  const touched = new Set<string>()
  walk(law.holds, o => { if (o.op === 'get' && typeof o.map === 'string') touched.add(o.map) })
  for (const mp of touched) {
    const upd = mapNext.get(mp)
    if (!upd) continue
    const inst = substC(law.holds, {vars: {[binder]: upd.key}, maps: {}, flags: {}})
    out.push(substBody(inst))
  }
  return out
}

export type ProveWithContractsResult = {
  proven: boolean
  checked: boolean
  contractsChecked: string[]
  abstractMachine: Machine
  goal?: string
  stuck?: string
  witness?: Record<string, number>
  why?: string
}

// Prove `laws` (and optional `stepLaws`) on `consumer` assuming ONLY the verified `certs` (never flattening any
// provider's private state or transitions). Sound by simulation: every concrete provider step satisfies its contract,
// so every concrete run of the composed system is a run of `abstractMachine`.
export function proveWithContracts(
  consumer: AnyRule,
  laws: Law[],
  certs: readonly ContractCertificate[],
  opts: {stepLaws?: StepLaw[]} = {},
): ProveWithContractsResult {
  const m = consumer.machine
  if (certs.length === 0) {
    throw new Error(`proveWithContracts(${m.name}): at least one ContractCertificate is required`)
  }

  // 1) Fail-closed verification of every contract certificate and ownership disjointness.
  const ownedScalars = new Map<string, string>()
  const ownedMaps = new Map<string, string>()
  for (const cert of certs) {
    const expectedDigest = contractDigest({
      name: cert.contract.name,
      params: cert.contract.params,
      exports: cert.contract.exports,
      invariants: cert.contract.invariants,
      stepGuarantees: cert.contract.stepGuarantees,
    })
    if (!cert.verified || !cert.proven || !cert.checked || cert.digest !== expectedDigest) {
      return {
        proven: false,
        checked: false,
        contractsChecked: [],
        abstractMachine: m,
        why: `contract "${cert.contract.name}" is not validly verified`,
      }
    }
    for (const s of cert.contract.exports.scalars) {
      if (ownedScalars.has(s)) {
        return {
          proven: false, checked: false, contractsChecked: [], abstractMachine: m,
          why: `scalar "${s}" exported by multiple contracts (${ownedScalars.get(s)}, ${cert.contract.name})`,
        }
      }
      if (m.step.state && s in m.step.state && JSON.stringify(m.step.state[s]) !== JSON.stringify(x(s))) {
        return {
          proven: false, checked: false, contractsChecked: [], abstractMachine: m,
          why: `consumer "${m.name}" mutates contract-owned scalar "${s}" (owned by "${cert.contract.name}")`,
        }
      }
      ownedScalars.set(s, cert.contract.name)
    }
    for (const mp of cert.contract.exports.maps) {
      if (ownedMaps.has(mp)) {
        return {
          proven: false, checked: false, contractsChecked: [], abstractMachine: m,
          why: `map "${mp}" exported by multiple contracts (${ownedMaps.get(mp)}, ${cert.contract.name})`,
        }
      }
      if (m.step.maps && mp in m.step.maps) {
        return {
          proven: false, checked: false, contractsChecked: [], abstractMachine: m,
          why: `consumer "${m.name}" mutates contract-owned map "${mp}" (owned by "${cert.contract.name}")`,
        }
      }
      if (cert.mapWriteShapes[mp] === 'each') {
        return {
          proven: false, checked: false, contractsChecked: [], abstractMachine: m,
          why: `contract "${cert.contract.name}" broadcasts over map "${mp}"; abstract point-update soundness requires point writes`,
        }
      }
      ownedMaps.set(mp, cert.contract.name)
    }
  }

  // 2) Build the contract-abstracted machine M_abs:
  //    turn == 0 => consumer steps; turn == i (1..certs.length) => contract i takes an abstract step constrained by its guarantees.
  const turnVar = 'ag$turn'
  const extraInputs: string[] = [turnVar]
  const absParams = [...new Set([...m.params, ...certs.flatMap(c => [...c.contract.params])])]
  const absState: Record<string, E> = {...m.state}
  const absMaps: Record<string, number> = {...(m.maps ?? {})}
  const absStepState: Record<string, E> = {}
  const absStepMaps: Record<string, MapUpdate> = {}
  const turnAssumes: C[] = [{op: '<=', a: x(turnVar), b: n(certs.length)}]

  // Consumer turn (turn == 0)
  const isConsumerTurn: C = same(x(turnVar), n(0))
  if (m.assume) {
    turnAssumes.push({op: 'or', xs: [{op: 'not', x: isConsumerTurn}, m.assume]})
  }
  for (const s of Object.keys(m.state)) {
    if (ownedScalars.has(s)) continue
    const upd = m.step.state?.[s] ?? x(s)
    absStepState[s] = {op: 'if', c: isConsumerTurn, then: upd, else: x(s)}
  }
  for (const [mp, upd] of Object.entries(m.step.maps ?? {})) {
    if ('each' in upd) {
      absStepMaps[mp] = {
        each: upd.each,
        value: {op: 'if', c: isConsumerTurn, then: upd.value, else: {op: 'get', map: mp, key: x(upd.each)}},
      }
    } else {
      absStepMaps[mp] = {
        key: upd.key,
        value: {op: 'if', c: isConsumerTurn, then: upd.value, else: {op: 'get', map: mp, key: upd.key}},
      }
    }
  }

  // Provider contract turns (turn == 1..certs.length)
  const contractLaws: Law[] = []
  for (let idx = 0; idx < certs.length; idx++) {
    const cert = certs[idx]!
    const turnIdx = idx + 1
    const isTurn: C = same(x(turnVar), n(turnIdx))
    const scalarNext = new Map<string, E>()
    const mapNext = new Map<string, {key: E, value: E}>()

    for (const s of cert.contract.exports.scalars) {
      absState[s] = cert.initialScalars[s]!
      const nextIn = `ag$${idx}_${s}`
      extraInputs.push(nextIn)
      scalarNext.set(s, x(nextIn))
      absStepState[s] = {op: 'if', c: isTurn, then: x(nextIn), else: x(s)}
    }
    for (const mp of cert.contract.exports.maps) {
      absMaps[mp] = cert.initialMaps[mp]!
      if (cert.mapWriteShapes[mp] === 'none') continue
      const kIn = `ag$${idx}_${mp}_k`
      const vIn = `ag$${idx}_${mp}_v`
      extraInputs.push(kIn, vIn)
      mapNext.set(mp, {key: x(kIn), value: x(vIn)})
      absStepMaps[mp] = {
        key: x(kIn),
        value: {op: 'if', c: isTurn, then: x(vIn), else: {op: 'get', map: mp, key: x(kIn)}},
      }
    }

    const turnConstraints: C[] = []
    for (const inv of cert.contract.invariants) {
      contractLaws.push({
        name: `contract:${cert.contract.name}:${inv.name}`,
        holds: inv.holds,
        ...(inv.forall ? {forall: inv.forall} : {}),
        ...(inv.keys ? {keys: inv.keys} : {}),
      })
      turnConstraints.push(...instantiatePostInvariant(inv, scalarNext, mapNext))
    }
    for (const sg of cert.contract.stepGuarantees) {
      const binders = [...(sg.forall ? [sg.forall] : []), ...(sg.keys ?? [])]
      if (binders.length === 0) {
        const whenC = sg.when
          ? instantiateAbstractStepGuarantee(Array.isArray(sg.when) ? all(...sg.when) : sg.when, scalarNext, mapNext)
          : undefined
        const thenC = instantiateAbstractStepGuarantee(sg.then, scalarNext, mapNext)
        turnConstraints.push(whenC ? {op: 'or', xs: [{op: 'not', x: whenC}, thenC]} : thenC)
      } else if (binders.length === 1) {
        // Instantiate single-key step guarantees at every updated key of maps mentioned in the guarantee.
        const binder = binders[0]!
        const touched = new Set<string>()
        walk([sg.when, sg.then], o => {
          if (o.op === 'get' && typeof o.map === 'string') touched.add(o.map.endsWith("'") ? o.map.slice(0, -1) : o.map)
        })
        for (const mp of touched) {
          const upd = mapNext.get(mp)
          if (!upd) continue
          const instThen = substC(sg.then, {vars: {[binder]: upd.key}, maps: {}, flags: {}})
          const rawWhen = sg.when ? (Array.isArray(sg.when) ? all(...sg.when) : sg.when) : undefined
          const instWhen = rawWhen ? substC(rawWhen, {vars: {[binder]: upd.key}, maps: {}, flags: {}}) : undefined
          const thenC = instantiateAbstractStepGuarantee(instThen, scalarNext, mapNext)
          const whenC = instWhen ? instantiateAbstractStepGuarantee(instWhen, scalarNext, mapNext) : undefined
          turnConstraints.push(whenC ? {op: 'or', xs: [{op: 'not', x: whenC}, thenC]} : thenC)
        }
      }
    }
    if (turnConstraints.length) {
      turnAssumes.push({op: 'or', xs: [{op: 'not', x: isTurn}, all(...turnConstraints)]})
    }
  }

  const preParts = [...(m.pre ? [m.pre] : []), ...certs.map(c => c.pre).filter((c): c is C => c !== undefined)]
  const abstractMachine: Machine = {
    name: `${m.name} [with ${certs.map(c => c.contract.name).join(', ')}]`,
    params: absParams,
    inputs: [...new Set([...m.inputs, ...extraInputs])],
    state: absState,
    ...(Object.keys(absMaps).length ? {maps: absMaps} : {}),
    step: {
      ...(m.step.flags ? {flags: m.step.flags} : {}),
      state: absStepState,
      ...(Object.keys(absStepMaps).length ? {maps: absStepMaps} : {}),
    },
    ...(preParts.length ? {pre: all(...preParts)} : {}),
    assume: all(...turnAssumes),
  }

  // 3) Prove all contract invariants + consumer kind laws + consumer laws & step laws on the abstract machine.
  const consumerKinds = consumer.kindLaws().filter(kl => !laws.some(l => l.name === kl.name))
  const allLaws = [...contractLaws, ...consumerKinds, ...laws]
  const stepLaws = opts.stepLaws ?? []
  const raw = proveStepLaws(abstractMachine, allLaws, stepLaws)

  return {
    proven: raw.proven === true,
    checked: raw.checked === true,
    contractsChecked: certs.map(c => c.contract.name),
    abstractMachine,
    ...(raw.failed?.goal ? {goal: raw.failed.goal} : {}),
    ...(raw.failed?.stuck ? {stuck: raw.failed.stuck} : {}),
    ...(raw.failed?.witness ? {witness: raw.failed.witness} : {}),
    ...(raw.failed?.why ? {why: raw.failed.why} : {}),
  }
}
