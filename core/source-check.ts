// Source proofs are proofs of translated rules. Keep their native observations outside the
// symbolic rule and outside serialized evidence, and require a native-law check at finalization.
// This module has no extractor/TypeScript dependency: ordinary builder proofs stay unchanged.
import type {NativeExecutionObservation} from './native-observations.ts'
export type Translation = 'exhaustive' | 'sampled' | 'unchecked' | 'error'
export type NativeObservation = {
  where: string, method?: string, before: unknown, after: unknown,
  params: Record<string, unknown>, inputs: Record<string, unknown>, bindings: Record<string, unknown>,
  args: unknown[], result: unknown, failed: boolean, legacyResult?: boolean,
  observed?: NativeExecutionObservation, nativeEquality?: 'scalar',
}
export type NativeJournal = {
  enabled: boolean, complete: boolean, scope: 'exhaustive' | 'sampled', reason?: string,
  observations: NativeObservation[],
}
export type TranslationFields = {translation?: Translation, translationChecks?: number, translationWitness?: NativeObservation, kernelProven?: boolean}
// A non-enumerable, versioned marker survives independent module copies. Losing
// the private observations must downgrade a source proof, not turn it into a DSL proof.
const sourceMarker = Symbol.for('gdp-wired.source-proof.v1')
const marked = (value: object): boolean => Object.prototype.hasOwnProperty.call(value, sourceMarker)
// A model counterexample is not a native source replay.
export const isSourceBound = (rule: object, laws: object[]): boolean => marked(rule) || laws.some(marked)
const mark = (value: object, enumerable = false): void => { if (!marked(value)) Object.defineProperty(value, sourceMarker, {value: true, enumerable}) }
const markRule = (value: object): void => {
  mark(value)
  // A Rule's immutable specification is spread by constructor-based transforms.
  // Carry only the fail-closed marker, never a native journal, across such copies.
  const spec: unknown = Object.getOwnPropertyDescriptor(value, 'spec')?.value
  if (spec && typeof spec === 'object') mark(spec, true)
}
export function inheritSource(from: object, to: object, transparent = false): void {
  if (marked(from)) markRule(to)
  const source = sources.get(from)
  if (transparent && source) sources.set(to, source)
}
// Rule.machine makes a fresh structural model. Carry source provenance onto that
// exact model so public consumers that receive only a Machine still fail closed.
// The marker is enumerable here: spread/reconstruction keeps the warning, but
// never the private WeakMap journal (a copied machine is therefore rejected).
export function bindSourceMachine(rule: object, machine: object): void {
  const source = sources.get(rule)
  if (source) { mark(machine, true); sources.set(machine, source) }
  else if (marked(rule)) mark(machine, true)
}
const evidence = new WeakMap<object, NativeJournal>()
const sources = new WeakMap<object, {root: object, journal?: NativeJournal, generated: Set<object>}>()
const nativeLaws = new WeakMap<object, {rule: object, method?: string, name: string, evaluate: (observation: NativeObservation) => boolean}>()
export function rememberNative(e: object, journal: NativeJournal): void { evidence.set(e, journal) }
export function attachSource(rule: object, e: object, generated: object[]): void {
  markRule(rule)
  sources.set(rule, {root: rule, journal: evidence.get(e), generated: new Set(generated)})
}
export function attachNativeLaw(rule: object, law: object, name: string, method: string | undefined, evaluate: (observation: NativeObservation) => boolean): void {
  mark(law)
  nativeLaws.set(law, {rule: sources.get(rule)?.root ?? rule, name, method, evaluate})
}
type TranslatedVerdict<V> = Omit<V, 'proven' | 'checked'> & {proven: boolean, checked: boolean} & TranslationFields
export function translationVerdict<V extends {proven: boolean, checked: boolean, why?: string, stuck?: string, fairRing?: unknown, acceleratedRun?: unknown}>(rule: object, laws: object[], input: V): TranslatedVerdict<V> {
  const source = sources.get(rule), bound = laws.map(l => nativeLaws.get(l)).filter(x => x !== undefined)
  if (!source && !bound.length && !marked(rule) && !laws.some(marked)) return input
  const verdict = input.fairRing === undefined && input.acceleratedRun === undefined ? input : {...input, fairRing: undefined, acceleratedRun: undefined}
  const journal = source?.journal
  const unchecked = (why: string): TranslatedVerdict<V> => ({...verdict, proven: false, checked: false, kernelProven: verdict.proven && verdict.checked, translation: 'unchecked', why: `source translation unchecked: ${why}`})
  if (!journal?.enabled || !journal.complete) return unchecked(journal?.reason ?? 'native source replay is unavailable or disabled')
  if (bound.some(b => b.rule !== source?.root)) return unchecked('the source law belongs to a different rule')
  if (laws.some(l => !nativeLaws.has(l) && !source!.generated.has(l))) return unchecked('a source proof contains a law with no native interpretation')
  if (!verdict.proven || !verdict.checked) return {...verdict, translation: journal.scope}
  let checks = 0
  for (const law of bound) {
    let observed = 0
    for (const observation of journal.observations) {
      if (law.method && observation.method !== law.method) continue
      observed++; checks++
      let holds: boolean
      try { holds = law.evaluate(observation) }
      catch (e) { return unchecked(`native interpretation of ${law.name}: ${e instanceof Error ? e.message : String(e)}`) }
      if (!holds) return {...verdict, proven: false, checked: false, kernelProven: true, translation: 'error', translationChecks: checks,
        translationWitness: observation, stuck: 'translation-error', why: `translation error: ${law.name} is false in the native code (${observation.where})`}
    }
    if (!observed) return unchecked(`no native observation of ${law.method ?? law.name}`)
  }
  return {...verdict, translation: journal.scope, translationChecks: checks}
}
// Lean export is a public proof boundary. It must repeat source admission from
// the bound machine and laws instead of trusting caller-supplied fields or an
// old verdict: the journal and native-law identities live only in these maps.
export function requireSourceTranslation(rule: object, laws: object[]): void {
  const verdict = translationVerdict<{proven: boolean, checked: boolean, why?: string}>(rule, laws, {proven: true, checked: true})
  if (!verdict.proven || !verdict.checked) throw new Error(verdict.why ?? 'source translation was not checked')
}
const sourceIdentity = new WeakMap<object, number>(), cloneIdentity = new WeakMap<object, number>()
let nextIdentity = 0
const identify = (original: object, clone: object) => {
  let id = sourceIdentity.get(original)
  if (id === undefined) { id = ++nextIdentity; sourceIdentity.set(original, id) }
  cloneIdentity.set(clone, id)
}
export const nativeSame = (a: unknown, b: unknown): boolean => a === b || (a !== null && b !== null && typeof a === 'object' && typeof b === 'object' && cloneIdentity.has(a) && cloneIdentity.get(a) === cloneIdentity.get(b))
// Snapshot real JS values, preserving undefined, NaN, keys, aliasing and class prototypes.
// Functions are not invoked; laws cannot introduce arbitrary calls. An unsupported snapshot
// must make source proof finalization unchecked, never silently lose an observation.
export function nativeSnapshot(value: unknown, seen = new Map<object, unknown>()): unknown {
  if (value === null || typeof value !== 'object') return value
  if (seen.has(value)) return seen.get(value)
  if (seen.size >= 10000) throw new Error('native state exceeds the snapshot bound')
  const tag = Object.prototype.toString.call(value)
  if (tag === '[object Date]') { const out = new Date(Number(value)); identify(value, out); return out }
  if (tag === '[object Map]') {
    const out = new Map<unknown, unknown>(); seen.set(value, out); identify(value, out)
    for (const [k, v] of (value as Map<unknown, unknown>).entries()) out.set(nativeSnapshot(k, seen), nativeSnapshot(v, seen))
    return out
  }
  if (tag === '[object Set]') {
    const out = new Set<unknown>(); seen.set(value, out); identify(value, out)
    for (const v of (value as Set<unknown>).values()) out.add(nativeSnapshot(v, seen))
    return out
  }
  const out = (Array.isArray(value) ? [] : Object.create(Object.getPrototypeOf(value))) as Record<PropertyKey, unknown>
  seen.set(value, out); identify(value, out)
  for (const key of Reflect.ownKeys(value)) {
    const d = Object.getOwnPropertyDescriptor(value, key)!
    if ('value' in d) Object.defineProperty(out, key, {...d, value: nativeSnapshot(d.value, seen)})
    else Object.defineProperty(out, key, d)
  }
  return out
}

// Only reachable native executions are journaled. Drawn states and symbolic
// witnesses cannot justify emitting a regression test. Keep observations private.
export function shortestNativeFailure(
  rule: object,
  law: object,
  standalone: boolean,
  options?: {allowInitial?: boolean, accept?: (observation: NativeObservation) => boolean},
): NativeObservation[] | undefined {
  const source = sources.get(rule), bound = nativeLaws.get(law), journal = source?.journal
  if (!bound || bound.rule !== source?.root || !journal?.complete || journal.reason) return
  const allowInitial = !!options?.allowInitial && !standalone && !bound.method
  const accept = options?.accept
  let prefix: NativeObservation[] = [], valid = true, best: NativeObservation[] | undefined
  for (const observation of journal.observations) {
    if (!observation.method || standalone) { prefix = []; valid = true }
    if (!observation.method) {
      if (allowInitial) {
        try {
          if (!bound.evaluate(observation)) return []
        } catch { return }
      }
      continue
    }
    if (accept && !accept(observation)) valid = false
    prefix.push(observation)
    if (!valid || best && prefix.length >= best.length || bound.method && observation.method !== bound.method) continue
    try {
      if (!bound.evaluate(observation)) best = prefix.slice()
    } catch { return }
    if (best?.length === 1) break
  }
  return best
}
