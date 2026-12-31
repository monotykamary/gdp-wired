// Pure statement-pinned Lean handoff specification builder and strict axiom audit.
// Zero `node:*` imports so it ships on `gdp-wired/lean` as well as `gdp-wired/lean-handoff`.
//
// Trust boundary:
//   - `Spec.lean` is always regenerated from the canonical `Machine` AST + `defs`
//     inside namespace `GdpHandoffSpec`, pinning both the plain Nat propositions
//     and their exact bridge into `Kern.MLaw.Holds` / `Kern.holdsOver`.
//   - `Challenge.lean` and `comparator.json` pin the exact target theorem statements
//     and permitted axioms for Lean 4.37.1's `lake comparator`.
//   - A human or proof agent edits only `Proof.lean`.
//   - `Verifier.lean` imports both `Spec` and `Proof`, type-checks each proof
//     against `GdpHandoffSpec.*`, prints fully-qualified axioms, and is verified
//     through `lake comparator` and/or `leanchecker --fresh` (plus optional extra checkers).
import {directOf, walk, type C, type Law, type Machine} from '../core/machine.ts'
import {answers, standard} from './axiom-audit.ts'
import {leanSurface, leanTerms} from './lean-terms.ts'

export const HANDOFF_SCHEMA = 'gdp-wired/lean-handoff/v1'
export const HANDOFF_ASSUMPTIONS_SCHEMA = 'gdp-wired/handoff-assumptions/v1'
export const HANDOFF_LEAN_VERSION = '4.37.1'
export const STANDARD_PERMITTED_AXIOMS = ['propext', 'Quot.sound', 'Classical.choice'] as const

export type ExternalLeanLibName = 'Mathlib' | 'PaperLib' | 'cslib' | 'cslib-frontier' | (string & {})

export type ExternalLeanLibSpec = Readonly<{
  /** Canonical library name (e.g. 'Mathlib', 'PaperLib', 'cslib', 'cslib-frontier'). */
  name: ExternalLeanLibName
  /** Lake dependency package name emitted in `lakefile.toml` / `lakefile.lean`. */
  lakePackage: string
  /** Lean module imports emitted into generated Lean files (may be `[]` for link-only deps). */
  imports: readonly string[]
  /** Optional git URL for Lake `require`. */
  git?: string
  /** Optional git revision / tag / branch pin. */
  rev?: string
  /** Optional local filesystem path for Lake `require`. */
  path?: string
}>

export type ExternalLeanLibInput =
  | ExternalLeanLibName
  | Readonly<{
      name: ExternalLeanLibName
      lakePackage?: string
      imports?: readonly string[]
      git?: string
      rev?: string
      path?: string
    }>

export type MegatheoremSpec = Readonly<{
  /** Fully-qualified Lean declaration or axiom name (e.g. `PaperLib.MainTheorem.result`). */
  name: string
  /** Source library (e.g. `'PaperLib'`, `'cslib'`, `'Mathlib'`). */
  library?: ExternalLeanLibName
  /** Literature / paper / DOI / provenance citation for reviewers. */
  citation?: string
  /** Whether this is a literature `@[megatheorem]` or an explicit external axiom. */
  kind?: 'megatheorem' | 'external-axiom'
  /** Exact Lean axiom name(s) introduced into `#print axioms` (defaults to `[name]`). */
  axioms?: readonly string[]
}>

export type ComparatorConfig = Readonly<{
  challenge_module: string
  solution_module: string
  theorem_names: readonly string[]
  permitted_axioms: readonly string[]
  enable_nanoda: boolean
  external_kernels?: Readonly<Record<string, readonly string[]>>
}>

export type HandoffAssumptionEntry = Readonly<{
  id: string
  kind: 'megatheorem' | 'external-axiom' | 'external-lib'
  name: string
  library?: string
  citation?: string
  axioms: readonly string[]
  /** Exact 1:1 string mapping onto `verdict.assumes` and Rust `TrustReport`. */
  verdictAssume: string
  /** Populated after verification: whether any axiom from this entry was actually used. */
  used?: boolean
}>

export type HandoffAssumptionLedger = Readonly<{
  schema: typeof HANDOFF_ASSUMPTIONS_SCHEMA
  id: string
  leanVersion: typeof HANDOFF_LEAN_VERSION
  challengeModule: string
  solutionModule: string
  permittedAxioms: readonly string[]
  standardAxiomsOnly: boolean
  externalLibs: readonly ExternalLeanLibSpec[]
  megatheorems: readonly MegatheoremSpec[]
  entries: readonly HandoffAssumptionEntry[]
  /** Deterministic 1:1 list mapping directly onto `verdict.assumes` and Rust `TrustReport`. */
  verdictAssumes: readonly string[]
  /** True iff no megatheorems or external axioms are declared/permitted. */
  noExternalAxioms: boolean
}>

export type FactObligationItem = Readonly<{
  index: number
  factName: string
  propName: string
  qualifiedPropName: string
  theoremName: string
  verifiedName: string
  multiKey: boolean
  params: readonly string[]
  keys: readonly string[]
  prop: string
}>

export type FactHandoffOptions = Readonly<{
  /** Lean definitions for the `.fns` referenced by the obligated facts (e.g. `def pairs : Nat → Nat := ...`). */
  defs?: string
  /** Include built-in `recur` and `divBy`/`modBy` facts in addition to custom `.fns` facts (default: false). */
  includeBuiltIns?: boolean
  /** Optional external Lean libraries (e.g. `'Mathlib'`, `'PaperLib'`, `'cslib'`, `'cslib-frontier'`). */
  externalLibs?: readonly ExternalLeanLibInput[]
  /** Explicitly tracked `@[megatheorem]` / external axioms permitted alongside standard axioms. */
  megatheorems?: readonly MegatheoremSpec[]
  /** Convenience shorthand for additional explicitly tracked external axiom names. */
  externalAxioms?: readonly string[]
  /** Whether to set `enable_nanoda: true` in `comparator.json` (default: false). */
  enableNanoda?: boolean
}>

export type FactObligationBundle = Readonly<{
  schema: typeof HANDOFF_SCHEMA
  id: string
  leanVersion: typeof HANDOFF_LEAN_VERSION
  importModule: 'Kernel' | 'Sets'
  fns: readonly string[]
  obligations: readonly FactObligationItem[]
  /** Prop definitions inside `namespace GdpHandoffSpec`, reusable inside `toLean`. */
  specPrelude: string
  /** Standalone `Spec.lean` (always regenerated from the machine on verify). */
  specLean: string
  /** Initial `Proof.lean` stub with `sorry` holes — the only file an agent edits. */
  proofStubLean: string
  /** Fixed `Verifier.lean` pinning every theorem to `GdpHandoffSpec.*` and printing full axioms. */
  verifierLean: string
  /** Canonical `Challenge.lean` pinning exact target theorem statements for `lake comparator`. */
  challengeLean: string
  /** Structured `comparator.json` configuration matching Lean 4.37.1 `lake comparator`. */
  comparatorConfig: ComparatorConfig
  /** Canonical pretty-printed `comparator.json` text. */
  comparatorJson: string
  /** Normalized external libraries declared for this handoff. */
  externalLibs: readonly ExternalLeanLibSpec[]
  /** Normalized `@[megatheorem]` / external axiom entries declared for this handoff. */
  megatheorems: readonly MegatheoremSpec[]
  /** Complete list of permitted axioms (`STANDARD_PERMITTED_AXIOMS` + explicitly declared external axioms). */
  permittedAxioms: readonly string[]
  /** Machine-readable assumption ledger mapping 1:1 onto `verdict.assumes` and Rust `TrustReport`. */
  assumptionLedger: HandoffAssumptionLedger
  requiredTheorems: readonly string[]
}>

const ID_RE = /^[A-Za-z][A-Za-z0-9_]{0,63}$/
const LEAN_MODULE_RE = /^[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*$/
const LEAN_QUALIFIED_NAME_RE = /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/
const LAKE_PACKAGE_RE = /^[A-Za-z0-9_-]{1,64}$/
const SAFE_LOCATOR_RE = /^[^\r\n"'`\\]+$/
const FORBIDDEN_AXIOM_RE = /(?:^|\.)(?:sorryAx|sorry|admit|ofReduceBool|trustCompiler)$|native_decide\.ax_/i
const MAX_DEFS_BYTES = 256 * 1024

const EXTERNAL_LIB_PRESETS: Readonly<Record<string, {lakePackage: string, imports: readonly string[]}>> = {
  Mathlib: {lakePackage: 'mathlib', imports: ['Mathlib']},
  PaperLib: {lakePackage: 'PaperLib', imports: ['PaperLib']},
  cslib: {lakePackage: 'cslib', imports: ['Cslib']},
  'cslib-frontier': {lakePackage: 'cslib-frontier', imports: ['CslibFrontier']},
}

function assertLeanId(id: string): void {
  if (!ID_RE.test(id)) throw new Error(`lean-handoff: invalid Lean identifier '${id}'`)
}

function assertSafeName(name: string, where: string): void {
  if (!name || name === 'ρ' || name === 'μ' || name.includes('«') || name.includes('»') || /[\r\n]/.test(name))
    throw new Error(`${where}: variable name '${name}' cannot be printed safely in Lean`)
}

/** Validate a Lean axiom name and refuse soundness-bypassing axioms (sorry, admit, native_decide, ofReduceBool) fail-closed. */
export function assertSafeAxiomName(name: string, where = 'lean-handoff'): void {
  if (!LEAN_QUALIFIED_NAME_RE.test(name)) {
    throw new Error(`${where}: invalid Lean axiom name '${name}'`)
  }
  if (FORBIDDEN_AXIOM_RE.test(name)) {
    throw new Error(`${where}: forbidden axiom '${name}' can never be permitted`)
  }
}

export function normalizeExternalLibs(inputs?: readonly ExternalLeanLibInput[]): readonly ExternalLeanLibSpec[] {
  if (!inputs?.length) return []
  const out: ExternalLeanLibSpec[] = []
  const seen = new Map<string, ExternalLeanLibSpec>()
  for (const raw of inputs) {
    const obj = typeof raw === 'string' ? {name: raw} : raw
    const name = obj.name
    if (typeof name !== 'string' || !LAKE_PACKAGE_RE.test(name)) {
      throw new Error(`lean-handoff: invalid external library name '${String(name)}'`)
    }
    const preset = EXTERNAL_LIB_PRESETS[name]
    const lakePackage = obj.lakePackage ?? preset?.lakePackage ?? name
    if (!LAKE_PACKAGE_RE.test(lakePackage)) {
      throw new Error(`lean-handoff: invalid Lake package name '${lakePackage}' for '${name}'`)
    }
    const imports = obj.imports !== undefined ? [...obj.imports] : preset ? [...preset.imports] : [name]
    for (const mod of imports) {
      if (!LEAN_MODULE_RE.test(mod)) {
        throw new Error(`lean-handoff: invalid Lean import module '${mod}' for external library '${name}'`)
      }
    }
    for (const [field, val] of [['git', obj.git], ['rev', obj.rev], ['path', obj.path]] as const) {
      if (val !== undefined && (!val.trim() || !SAFE_LOCATOR_RE.test(val))) {
        throw new Error(`lean-handoff: unsafe ${field} locator for external library '${name}'`)
      }
    }
    if (obj.git !== undefined && obj.path !== undefined) {
      throw new Error(`lean-handoff: external library '${name}' cannot set both 'git' and 'path'`)
    }
    const spec: ExternalLeanLibSpec = {
      name,
      lakePackage,
      imports,
      ...(obj.git !== undefined ? {git: obj.git} : {}),
      ...(obj.rev !== undefined ? {rev: obj.rev} : {}),
      ...(obj.path !== undefined ? {path: obj.path} : {}),
    }
    const prev = seen.get(name)
    if (prev) {
      if (JSON.stringify(prev) !== JSON.stringify(spec)) {
        throw new Error(`lean-handoff: conflicting declarations for external library '${name}'`)
      }
      continue
    }
    seen.set(name, spec)
    out.push(spec)
  }
  return out
}

export function normalizeMegatheorems(
  megatheorems?: readonly MegatheoremSpec[],
  externalAxioms?: readonly string[],
): readonly MegatheoremSpec[] {
  const out: MegatheoremSpec[] = []
  const seen = new Map<string, MegatheoremSpec>()
  const addSpec = (raw: MegatheoremSpec): void => {
    assertSafeAxiomName(raw.name, 'lean-handoff')
    const kind = raw.kind ?? 'megatheorem'
    if (kind !== 'megatheorem' && kind !== 'external-axiom') {
      throw new Error(`lean-handoff: invalid megatheorem kind '${String(kind)}'`)
    }
    const axioms = raw.axioms?.length ? [...new Set(raw.axioms)] : [raw.name]
    for (const ax of axioms) assertSafeAxiomName(ax, 'lean-handoff')
    if (raw.library !== undefined && !LAKE_PACKAGE_RE.test(raw.library)) {
      throw new Error(`lean-handoff: invalid library '${raw.library}' on megatheorem '${raw.name}'`)
    }
    if (raw.citation !== undefined && /[\r\n]/.test(raw.citation)) {
      throw new Error(`lean-handoff: citation for '${raw.name}' must be single-line`)
    }
    const spec: MegatheoremSpec = {
      name: raw.name,
      kind,
      axioms,
      ...(raw.library !== undefined ? {library: raw.library} : {}),
      ...(raw.citation !== undefined ? {citation: raw.citation} : {}),
    }
    const prev = seen.get(spec.name)
    if (prev) {
      if (JSON.stringify(prev) !== JSON.stringify(spec)) {
        throw new Error(`lean-handoff: conflicting declarations for megatheorem/axiom '${spec.name}'`)
      }
      return
    }
    seen.set(spec.name, spec)
    out.push(spec)
  }
  for (const m of megatheorems ?? []) addSpec(m)
  for (const ax of externalAxioms ?? []) addSpec({name: ax, kind: 'external-axiom', axioms: [ax]})
  return out
}

export function buildHandoffAssumptionLedger(params: Readonly<{
  id: string
  challengeModule?: string
  solutionModule?: string
  externalLibs?: readonly ExternalLeanLibInput[]
  megatheorems?: readonly MegatheoremSpec[]
  externalAxioms?: readonly string[]
}>): HandoffAssumptionLedger {
  const externalLibs = normalizeExternalLibs(params.externalLibs)
  const megatheorems = normalizeMegatheorems(params.megatheorems, params.externalAxioms)
  const permittedSet = new Set<string>(STANDARD_PERMITTED_AXIOMS)
  const entries: HandoffAssumptionEntry[] = []

  for (const lib of externalLibs) {
    const meta = [
      ...(lib.rev ? [`rev=${lib.rev}`] : []),
      ...(lib.git ? [`git=${lib.git}`] : []),
      ...(lib.path ? [`path=${lib.path}`] : []),
    ]
    const suffix = meta.length ? ` (${meta.join(', ')})` : ''
    entries.push({
      id: `external-lib:${lib.name}`,
      kind: 'external-lib',
      name: lib.name,
      library: lib.name,
      axioms: [],
      verdictAssume: `lean:external-lib:${lib.name}${suffix}`,
    })
  }

  let hasExternalAxiom = false
  for (const m of megatheorems) {
    const kind = m.kind ?? 'megatheorem'
    const axioms = m.axioms ?? [m.name]
    for (const ax of axioms) {
      if (!standard.includes(ax)) {
        permittedSet.add(ax)
        hasExternalAxiom = true
      }
    }
    const meta = [
      ...(m.library ? [`library=${m.library}`] : []),
      ...(m.citation ? [`citation=${m.citation}`] : []),
    ]
    const suffix = meta.length ? ` (${meta.join(', ')})` : ''
    entries.push({
      id: `${kind}:${m.name}`,
      kind,
      name: m.name,
      ...(m.library !== undefined ? {library: m.library} : {}),
      ...(m.citation !== undefined ? {citation: m.citation} : {}),
      axioms,
      verdictAssume: `lean:${kind}:${m.name}${suffix}`,
    })
  }

  return {
    schema: HANDOFF_ASSUMPTIONS_SCHEMA,
    id: params.id,
    leanVersion: HANDOFF_LEAN_VERSION,
    challengeModule: params.challengeModule ?? 'Challenge',
    solutionModule: params.solutionModule ?? 'Verifier',
    permittedAxioms: [...permittedSet],
    standardAxiomsOnly: !hasExternalAxiom,
    externalLibs,
    megatheorems,
    entries,
    verdictAssumes: entries.map(e => e.verdictAssume),
    noExternalAxioms: !hasExternalAxiom,
  }
}

/** Update a `HandoffAssumptionLedger` with observed `#print axioms` output so callers know which
 *  declared megatheorems / external axioms were actually depended on during proof verification. */
export function finalizeHandoffAssumptionLedger(
  ledger: HandoffAssumptionLedger,
  axiomsByTheorem: Readonly<Record<string, readonly string[]>>,
): Readonly<{
  ledger: HandoffAssumptionLedger
  usedExternalAxioms: readonly string[]
  standardAxiomsOnly: boolean
}> {
  const observed = new Set<string>()
  for (const list of Object.values(axiomsByTheorem)) {
    for (const ax of list) observed.add(ax)
  }
  const usedExternalAxioms = [...observed].filter(ax => !standard.includes(ax)).sort()
  const entries = ledger.entries.map((entry): HandoffAssumptionEntry => {
    if (entry.kind === 'external-lib') return entry
    const used = entry.axioms.some(ax => observed.has(ax))
    return {...entry, used}
  })
  const standardAxiomsOnly = usedExternalAxioms.length === 0
  return {
    ledger: {
      ...ledger,
      entries,
      standardAxiomsOnly,
      noExternalAxioms: ledger.noExternalAxioms && standardAxiomsOnly,
    },
    usedExternalAxioms,
    standardAxiomsOnly,
  }
}

function isBuiltInDischarged(fn: NonNullable<Machine['fns']>[string]): boolean {
  if (fn.recur) return true
  const direct = directOf(fn)
  return Boolean(direct && (direct.kind === 'div' || direct.kind === 'mod' || direct.kind === 'const' || direct.kind === 'recur') && fn.lean)
}

function referencedMaps(c: C): string[] {
  const out = new Set<string>()
  walk(c, o => { if (o.op === 'get' && typeof o.map === 'string') out.add(o.map) })
  return [...out].sort()
}

function referencedVars(c: C): Set<string> {
  const out = new Set<string>()
  walk(c, o => { if (o.op === 'var' && typeof o.name === 'string') out.add(o.name) })
  return out
}

function factOwner(fact: Law, fnNames: ReadonlySet<string>): string | undefined {
  const idx = fact.name.indexOf(': ')
  if (idx > 0) {
    const owner = fact.name.slice(0, idx)
    if (fnNames.has(owner)) return owner
  }
  return undefined
}

const cleanDoc = (text: string): string => text.replace(/-\//g, '- /').replace(/\/-/g, '/ -')
const leanList = (xs: readonly string[]): string => `[${xs.join(', ')}]`

export function emitFactObligation(id: string, machine: Machine, opts: FactHandoffOptions = {}): FactObligationBundle {
  assertLeanId(id)
  const defs = opts.defs?.trim() ?? ''
  if (defs.length > MAX_DEFS_BYTES) throw new Error(`lean-handoff: defs exceeds ${MAX_DEFS_BYTES} bytes`)

  const assumptionLedger = buildHandoffAssumptionLedger({
    id,
    challengeModule: 'Challenge',
    solutionModule: 'Verifier',
    externalLibs: opts.externalLibs,
    megatheorems: opts.megatheorems,
    externalAxioms: opts.externalAxioms,
  })
  const {externalLibs, megatheorems, permittedAxioms} = assumptionLedger

  const fns = machine.fns ?? {}
  const fnNames = new Set(Object.keys(fns))
  const allFacts = machine.facts ?? []

  // Select obligated facts (default: custom `.fns` facts not already proved by `recur`/`divBy`/`modBy`).
  const selected: Law[] = []
  for (const fact of allFacts) {
    const owner = factOwner(fact, fnNames)
    const refs = referencedMaps(fact.holds)
    const builtIn = !opts.includeBuiltIns && (
      (owner !== undefined && Boolean(fns[owner]) && isBuiltInDischarged(fns[owner]!))
      || (refs.length > 0 && refs.every(r => Boolean(fns[r]) && isBuiltInDischarged(fns[r]!)))
    )
    if (!builtIn) selected.push(fact)
  }

  if (!selected.length) {
    throw new Error(`lean-handoff(${id}): no unproved function facts to discharge`)
  }

  // Every map/function referenced by selected facts must be a declared fn with a `.lean` term.
  const usedFns = new Set<string>()
  for (const fact of selected) {
    const owner = factOwner(fact, fnNames)
    if (owner) usedFns.add(owner)
    for (const mp of referencedMaps(fact.holds)) {
      if (!fnNames.has(mp)) throw new Error(`lean-handoff(${id}): fact '${fact.name}' references non-function map '${mp}'`)
      usedFns.add(mp)
    }
  }
  const fnList = [...usedFns].sort()
  for (const name of fnList) {
    const fn = fns[name]!
    if (!fn.lean || !fn.lean.trim()) {
      throw new Error(`lean-handoff(${id}): function '${name}' has no .lean definition; pass {lean: '<LeanTerm>'} on fn(...)`)
    }
  }

  // Deterministic variable and map tables for the MLaw/PFacts semantic bridge inside Spec.lean.
  const varSet = new Set<string>()
  for (const p of machine.params) varSet.add(p)
  for (const fact of selected) {
    if (fact.forall) varSet.add(fact.forall)
    for (const k of fact.keys ?? []) varSet.add(k)
    for (const v of referencedVars(fact.holds)) varSet.add(v)
  }
  const vars = [...varSet]
  const maps = fnList
  const ix = (name: string) => {
    const i = vars.indexOf(name)
    if (i < 0) throw new Error(`lean-handoff(${id}): missing variable index for '${name}'`)
    return i
  }
  const mx = (name: string) => {
    const i = maps.indexOf(name)
    if (i < 0) throw new Error(`lean-handoff(${id}): missing map index for '${name}'`)
    return i
  }
  const {c: encC} = leanTerms(vars, maps, `lean-handoff(${id})`)

  const obligations: FactObligationItem[] = []
  const propDefs: string[] = []
  const stubTheorems: string[] = []
  const verifiedTheorems: string[] = []
  const challengeTheorems: string[] = []
  const requiredTheorems: string[] = []

  const singleFacts: {fact: Law, item: FactObligationItem}[] = []
  const multiFacts: {fact: Law, item: FactObligationItem}[] = []

  for (const [index, fact] of selected.entries()) {
    const boundKeys = fact.forall ? [fact.forall, ...(fact.keys ?? [])] : []
    const boundSet = new Set(boundKeys)
    const usedVars = referencedVars(fact.holds)
    const usedParams = machine.params.filter(p => usedVars.has(p) && !boundSet.has(p))

    // Reject unbound non-param variables so Spec.lean never silently quantifies unintended state.
    for (const v of usedVars) {
      if (!boundSet.has(v) && !machine.params.includes(v)) {
        throw new Error(`lean-handoff(${id}): fact '${fact.name}' reads non-parameter variable '${v}'`)
      }
    }

    const paramNames = usedParams.map(p => {
      assertSafeName(p, `lean-handoff(${id})`)
      return p
    })
    const taken = new Set(paramNames)
    const canonicalKey = (kIdx: number): string => {
      let base = kIdx === 0 ? 'k' : `k${kIdx + 1}`
      while (taken.has(base)) base = `${base}_`
      taken.add(base)
      return base
    }
    const keyBinders = boundKeys.map((_, kIdx) => canonicalKey(kIdx))

    const surfaceNames: Record<string, string> = {}
    for (const p of paramNames) surfaceNames[p] = `«${p}»`
    for (const [kIdx, orig] of boundKeys.entries()) surfaceNames[orig] = keyBinders[kIdx]!

    const allBinderDecls = [
      ...paramNames.map(p => `«${p}»`),
      ...keyBinders,
    ]
    const surf = leanSurface(surfaceNames, `lean-handoff(${id}): ${fact.name}`, (mp, key, e) => {
      const leanTerm = fns[mp]?.lean
      if (!leanTerm) throw new Error(`lean-handoff(${id}): missing .lean term for '${mp}'`)
      return `((${leanTerm}) ${e(key)})`
    })
    const body = surf.c(fact.holds)
    const prop = allBinderDecls.length ? `∀ (${allBinderDecls.join(' ')} : Nat), ${body}` : body

    const propName = `${id}_fact_${index}_prop`
    const qualifiedPropName = `GdpHandoffSpec.${propName}`
    const theoremName = `${id}_fact_${index}`
    const verifiedName = `verified_${theoremName}`
    const multiKey = Boolean(fact.keys?.length)

    const item: FactObligationItem = {
      index,
      factName: fact.name,
      propName,
      qualifiedPropName,
      theoremName,
      verifiedName,
      multiKey,
      params: usedParams,
      keys: boundKeys,
      prop,
    }
    obligations.push(item)
    if (multiKey) multiFacts.push({fact, item})
    else singleFacts.push({fact, item})

    propDefs.push(`/-- ${cleanDoc(fact.name)} -/\ndef ${propName} : Prop := ${prop}`)
    stubTheorems.push(`/-- ${cleanDoc(fact.name)} -/\ntheorem ${theoremName} : ${qualifiedPropName} := by\n  sorry`)
    verifiedTheorems.push(`theorem ${verifiedName} : ${qualifiedPropName} := ${theoremName}`)
    challengeTheorems.push(`theorem ${verifiedName} : ${qualifiedPropName} := sorry`)
    requiredTheorems.push(verifiedName)
  }

  const importModule: 'Kernel' | 'Sets' = multiFacts.length ? 'Sets' : 'Kernel'
  const fnHypBinders = maps.map((n, j) => `(hm${j} : μ ${mx(n)} = (${fns[n]!.lean!}))`).join(' ')
  const fnHypNames = maps.map((_, j) => `hm${j}`)
  const simpSet = ['holdsC', 'evalE', 'evalC_iff', 'upd', ...fnHypNames].join(', ')

  const callArgs = (item: FactObligationItem): string => {
    const paramArgs = item.params.map(p => `(ρ ${ix(p)})`)
    if (!item.keys.length) return paramArgs.join(' ')
    const keyArgs = item.keys.map((_, kIdx) => (kIdx === 0 ? 'v' : `w${kIdx}`))
    return [...paramArgs, ...keyArgs].join(' ')
  }

  const bridgeBlocks: string[] = []
  const verifierBridgeBlocks: string[] = []
  const challengeBridgeBlocks: string[] = []

  if (singleFacts.length) {
    const listLit = leanList(singleFacts.map(({fact}) => `⟨${encC(fact.holds)}, ${fact.forall ? `some ${ix(fact.forall)}` : 'none'}⟩`))
    const plainParams = singleFacts.map(({item}) => `(hf${item.index} : ${item.propName})`).join(' ')
    const branches = singleFacts.map(({fact, item}) => {
      const intro = fact.forall ? 'intro v; ' : ''
      const args = callArgs(item)
      const cite = args ? `hplain ${args}` : 'hplain'
      return `  · simp only [MLaw.Holds]; ${intro}have hplain := hf${item.index}; unfold ${item.propName} at hplain; exact (evalC_iff _ _ _).mpr (by simpa [${simpSet}] using ${cite})`
    }).join('\n')
    const cases = `rcases hl with ${singleFacts.map(() => 'rfl').join(' | ')}`
    bridgeBlocks.push(`def ${id}_handoff_facts : List MLaw := ${listLit}

theorem ${id}_handoff_facts_of_plain ${plainParams}
    (ρ : Nat → Nat) (μ : Nat → Nat → Nat) ${fnHypBinders} :
    ∀ l ∈ ${id}_handoff_facts, l.Holds ρ μ := by
  intro l hl
  simp only [${id}_handoff_facts, List.mem_cons, List.not_mem_nil, or_false] at hl
  ${cases}
${branches}`)
    const verifiedName = `verified_${id}_handoff_facts`
    verifierBridgeBlocks.push(`theorem ${verifiedName} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) ${fnHypBinders} :
    ∀ l ∈ GdpHandoffSpec.${id}_handoff_facts, l.Holds ρ μ :=
  GdpHandoffSpec.${id}_handoff_facts_of_plain ${singleFacts.map(({item}) => item.verifiedName).join(' ')} ρ μ ${fnHypNames.join(' ')}`)
    challengeBridgeBlocks.push(`theorem ${verifiedName} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) ${fnHypBinders} :
    ∀ l ∈ GdpHandoffSpec.${id}_handoff_facts, l.Holds ρ μ := sorry`)
    requiredTheorems.push(verifiedName)
  }

  if (multiFacts.length) {
    const listLit = leanList(multiFacts.map(({fact}) => `(⟨${encC(fact.holds)}, some ${ix(fact.forall!)}⟩, ${leanList(fact.keys!.map(k => String(ix(k))))})`))
    const plainParams = multiFacts.map(({item}) => `(hf${item.index} : ${item.propName})`).join(' ')
    const branches = multiFacts.map(({fact, item}) => {
      const ws = fact.keys!.map((_, kIdx) => `w${kIdx + 1}`).join(' ')
      const args = callArgs(item)
      const cite = args ? `hplain ${args}` : 'hplain'
      return `  · simp only [holdsOver]; intro ${ws}; simp only [MLaw.Holds]; intro v; have hplain := hf${item.index}; unfold ${item.propName} at hplain; exact (evalC_iff _ _ _).mpr (by simpa [${simpSet}] using ${cite})`
    }).join('\n')
    const cases = `rcases hp with ${multiFacts.map(() => 'rfl').join(' | ')}`
    bridgeBlocks.push(`def ${id}_handoff_pfacts : List (MLaw × List Nat) := ${listLit}

theorem ${id}_handoff_pfacts_of_plain ${plainParams}
    (ρ : Nat → Nat) (μ : Nat → Nat → Nat) ${fnHypBinders} :
    ∀ p ∈ ${id}_handoff_pfacts, holdsOver p.1 μ p.2 ρ := by
  intro p hp
  simp only [${id}_handoff_pfacts, List.mem_cons, List.not_mem_nil, or_false] at hp
  ${cases}
${branches}`)
    const verifiedName = `verified_${id}_handoff_pfacts`
    verifierBridgeBlocks.push(`theorem ${verifiedName} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) ${fnHypBinders} :
    ∀ p ∈ GdpHandoffSpec.${id}_handoff_pfacts, holdsOver p.1 μ p.2 ρ :=
  GdpHandoffSpec.${id}_handoff_pfacts_of_plain ${multiFacts.map(({item}) => item.verifiedName).join(' ')} ρ μ ${fnHypNames.join(' ')}`)
    challengeBridgeBlocks.push(`theorem ${verifiedName} (ρ : Nat → Nat) (μ : Nat → Nat → Nat) ${fnHypBinders} :
    ∀ p ∈ GdpHandoffSpec.${id}_handoff_pfacts, holdsOver p.1 μ p.2 ρ := sorry`)
    requiredTheorems.push(verifiedName)
  }

  const externalImports = [...new Set(externalLibs.flatMap(lib => lib.imports))]
  const externalImportHeader = externalImports.length ? `${externalImports.map(mod => `import ${mod}`).join('\n')}\n` : ''
  const specPrelude = `namespace GdpHandoffSpec\n${propDefs.join('\n\n')}\nend GdpHandoffSpec`

  const specLean = `${externalImportHeader}import ${importModule}
open Kern Cert
set_option maxRecDepth 100000

/-! Statement-pinned obligation spec for \`${id}\`. Regenerated from the canonical Machine AST on verification. -/
${defs ? `\n${defs}\n` : ''}
namespace GdpHandoffSpec
${propDefs.join('\n\n')}

${bridgeBlocks.join('\n\n')}
end GdpHandoffSpec
`

  const proofStubLean = `import Spec
open Kern Cert

/-! Fill in the proofs below. Do not edit Spec.lean or Challenge.lean: verification regenerates them from the rule. -/

${stubTheorems.join('\n\n')}
`

  const axiomPrints = requiredTheorems.map(t => `set_option pp.fullNames true in\n#print axioms ${t}`).join('\n')
  const verifierLean = `import Spec
import Proof
open Kern Cert

/-! Fixed verifier tail: type-checks Proof against regenerated GdpHandoffSpec and prints fully qualified axioms. -/

${verifiedTheorems.join('\n')}
${verifierBridgeBlocks.length ? `\n${verifierBridgeBlocks.join('\n\n')}\n` : ''}
${axiomPrints}
`

  const challengeLean = `import Spec
open Kern Cert

/-! Canonical challenge statements for \`lake comparator\` (\`${id}\`). Regenerated from the canonical Machine AST. -/

${challengeTheorems.join('\n')}
${challengeBridgeBlocks.length ? `\n${challengeBridgeBlocks.join('\n\n')}\n` : ''}`

  const comparatorConfig: ComparatorConfig = {
    challenge_module: 'Challenge',
    solution_module: 'Verifier',
    theorem_names: [...requiredTheorems],
    permitted_axioms: [...permittedAxioms],
    enable_nanoda: opts.enableNanoda ?? false,
  }
  const comparatorJson = `${JSON.stringify(comparatorConfig, null, 2)}\n`

  return {
    schema: HANDOFF_SCHEMA,
    id,
    leanVersion: HANDOFF_LEAN_VERSION,
    importModule,
    fns: fnList,
    obligations,
    specPrelude,
    specLean,
    proofStubLean,
    verifierLean,
    challengeLean,
    comparatorConfig,
    comparatorJson,
    externalLibs,
    megatheorems,
    permittedAxioms,
    assumptionLedger,
    requiredTheorems,
  }
}

/** Strip leading `import Spec` / `open Kern Cert` header lines when embedding a verified Proof.lean inside `toLean`. */
export function stripHandoffImports(proofSource: string): string {
  const lines = proofSource.replace(/\r\n/g, '\n').split('\n')
  const out: string[] = []
  let header = true
  for (const line of lines) {
    const trimmed = line.trim()
    if (header && (trimmed === '' || trimmed === 'import Spec' || trimmed === 'import Kernel' || trimmed === 'import Sets' || trimmed === 'open Kern Cert')) {
      continue
    }
    header = false
    out.push(line)
  }
  return out.join('\n').trim()
}

export type AuditHandoffAxiomsOptions = Readonly<{
  /** Permitted axioms in addition to (or subset of) standard axioms. Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, etc.) are always refused fail-closed. */
  permittedAxioms?: readonly string[]
}>

/** Strict pp.fullNames axiom audit over `Verifier.lean` stdout.
 *  Rejects any error, warning mentioning sorry/admit, missing/duplicate theorem row,
 *  any forbidden soundness-bypass axiom, or any axiom outside the permitted set
 *  (default: `propext`, `Classical.choice`, `Quot.sound`). */
export function auditHandoffAxioms(
  log: string,
  requiredTheorems: readonly string[],
  opts: AuditHandoffAxiomsOptions = {},
): Readonly<Record<string, readonly string[]>> {
  if (!requiredTheorems.length) throw new Error('Expected at least one required handoff theorem.')
  if (/\b(?:error|warning):[^\r\n]*(?:sorry|admit)|declaration uses ['`]?sorry['`]?|\berror:/i.test(log)) {
    throw new Error('Lean reported an error or sorry/admit warning during handoff verification.')
  }
  const permitted = new Set<string>(standard)
  if (opts.permittedAxioms !== undefined) {
    for (const ax of opts.permittedAxioms) {
      assertSafeAxiomName(ax, 'auditHandoffAxioms')
      permitted.add(ax)
    }
  }
  const rows = answers(log)
  const expectedSet = new Set(requiredTheorems)
  if (rows.length !== expectedSet.size) {
    throw new Error(`Expected exactly ${expectedSet.size} axiom report(s), got ${rows.length}.`)
  }
  const result: Record<string, readonly string[]> = {}
  for (const name of requiredTheorems) {
    const matching = rows.filter(r => r.name === name)
    if (matching.length !== 1) throw new Error(`Expected exactly one axiom report for '${name}', got ${matching.length}.`)
    const axioms = matching[0]!.axioms
    const bad = axioms.filter(a => FORBIDDEN_AXIOM_RE.test(a) || !permitted.has(a))
    if (bad.length) throw new Error(`Theorem '${name}' depends on forbidden or undeclared axiom(s): ${bad.join(', ')}.`)
    if (new Set(axioms).size !== axioms.length) throw new Error(`Duplicate axiom entry reported for '${name}'.`)
    result[name] = axioms
  }
  return result
}
