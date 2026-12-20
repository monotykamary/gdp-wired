// Pure statement-pinned Lean handoff specification builder and strict axiom audit.
// Zero `node:*` imports so it ships on `gdp-wired/lean` as well as `gdp-wired/lean-handoff`.
//
// Trust boundary:
//   - `Spec.lean` is always regenerated from the canonical `Machine` AST + `defs`
//     inside namespace `GdpHandoffSpec`, pinning both the plain Nat propositions
//     and their exact bridge into `Kern.MLaw.Holds` / `Kern.holdsOver`.
//   - A human or proof agent edits only `Proof.lean`.
//   - `Verifier.lean` imports both `Spec` and `Proof`, type-checks each proof
//     against `GdpHandoffSpec.*`, prints fully-qualified axioms, and is replayed
//     through `leanchecker --fresh`.
import {directOf, walk, type C, type Law, type Machine} from '../core/machine.ts'
import {answers, standard} from './axiom-audit.ts'
import {leanSurface, leanTerms} from './lean-terms.ts'

export const HANDOFF_SCHEMA = 'gdp-wired/lean-handoff/v1'
export const HANDOFF_LEAN_VERSION = '4.37.1'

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
  requiredTheorems: readonly string[]
}>

const ID_RE = /^[A-Za-z][A-Za-z0-9_]{0,63}$/
const MAX_DEFS_BYTES = 256 * 1024

function assertLeanId(id: string): void {
  if (!ID_RE.test(id)) throw new Error(`lean-handoff: invalid Lean identifier '${id}'`)
}

function assertSafeName(name: string, where: string): void {
  if (!name || name === 'ρ' || name === 'μ' || name.includes('«') || name.includes('»') || /[\r\n]/.test(name))
    throw new Error(`${where}: variable name '${name}' cannot be printed safely in Lean`)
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
    requiredTheorems.push(verifiedName)
  }

  const specPrelude = `namespace GdpHandoffSpec\n${propDefs.join('\n\n')}\nend GdpHandoffSpec`

  const specLean = `import ${importModule}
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

/-! Fill in the proofs below. Do not edit Spec.lean: verification regenerates Spec.lean from the rule. -/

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

/** Strict pp.fullNames axiom audit over `Verifier.lean` stdout.
 *  Rejects any error, warning mentioning sorry/admit, missing/duplicate theorem row,
 *  or any axiom outside `propext`, `Classical.choice`, `Quot.sound`. */
export function auditHandoffAxioms(log: string, requiredTheorems: readonly string[]): Readonly<Record<string, readonly string[]>> {
  if (!requiredTheorems.length) throw new Error('Expected at least one required handoff theorem.')
  if (/\b(?:error|warning):[^\r\n]*(?:sorry|admit)|declaration uses ['`]?sorry['`]?|\berror:/i.test(log)) {
    throw new Error('Lean reported an error or sorry/admit warning during handoff verification.')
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
    const bad = axioms.filter(a => !standard.includes(a))
    if (bad.length) throw new Error(`Theorem '${name}' depends on forbidden axiom(s): ${bad.join(', ')}.`)
    if (new Set(axioms).size !== axioms.length) throw new Error(`Duplicate axiom entry reported for '${name}'.`)
    result[name] = axioms
  }
  return result
}
