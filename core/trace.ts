// Offline trace conformance: check a recorded execution trace (JSONL or an array of steps) against a gdp-wired Rule or
// Chart. Every step is encoded with the rule's own kinds, checked against its preconditions and assumptions, stepped
// through the rule's interpreter, compared against any recorded state observations (including XState-shaped `{value,
// context}` snapshots), and optionally checked against laws and step laws. The first step that diverges is reported
// with its line number, the field or law that failed, and the prefix of inputs that reached it.
//
// JSONL format:
//   Optional first line (header): {"params": {...}, "init"?: {...}}
//   Step lines:
//     {"input": {"c": 3}, "state"?: {"s": 3}}
//     {"event": "PAY", "payload"?: {"amount": 2}, "value"?: {"active": "paid"}, "context"?: {"retries": 0}}
import type {Chart} from './chart.ts'
import type {Rule} from './dsl.ts'
import {type Request, type State, evalC, interpret} from './machine.ts'
import {type Watched, allowed, watch} from './watch.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Obj = Record<string, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export type TraceTarget = Rule<any, any, any, any, any, any, any, any> | Chart<any, any, any>

export type TraceHeader = {params?: Obj, init?: Obj, value?: unknown, context?: Obj, meta?: unknown}
export type TraceStep = {
  input?: Obj,
  request?: Obj,
  event?: string,
  payload?: Obj,
  state?: Obj,
  after?: Obj,
  value?: unknown,
  context?: Obj,
  meta?: unknown,
  line?: number,
}
export type TraceEntry = TraceHeader | TraceStep

export type TraceNameMap = {code: string, rule: string, role: string, method?: string}

export type TraceOptions = {
  params?: Obj,
  laws?: readonly Watched[],
  // Require every decoded state field (except internal chart history fields unless listed) to be present in `state`.
  strict?: boolean,
  // Quantified-law key bound when evaluating `opts.laws` along the trace (default 8).
  bound?: number,
  // Default chart state field name when matching `value` (default 'state').
  stateField?: string,
  // Optional extractor name table (`Extraction.names`) so traces can use code-level method/arg names (`n` -> `take_n`).
  names?: readonly TraceNameMap[],
}

export type TraceFailureKind = 'parse' | 'params' | 'init' | 'input' | 'disallowed' | 'mismatch' | 'law'

export type TraceFailure = {
  step: number,
  line?: number,
  kind: TraceFailureKind,
  field?: string,
  expected?: unknown,
  actual?: unknown,
  law?: string,
  message: string,
  trace: Obj[],
}

export type TraceResult = {
  ok: boolean,
  steps: number,
  params: Obj,
  finalState?: Obj,
  failure?: TraceFailure,
}

export type ParsedTrace =
  | {ok: true, params?: Obj, init?: Obj, initValue?: unknown, initContext?: Obj, initLine?: number, entries: TraceStep[]}
  | {ok: false, line: number, message: string}

const HEADER_KEYS = new Set(['params', 'init', 'value', 'context', 'meta'])
const STEP_KEYS = new Set(['input', 'request', 'event', 'payload', 'state', 'after', 'value', 'context', 'meta', 'line'])

const isPlainObject = (v: unknown): v is Obj => !!v && typeof v === 'object' && !Array.isArray(v)

const isHeader = (o: Obj): boolean =>
  ('params' in o || 'init' in o) && !('input' in o) && !('request' in o) && !('event' in o)

export function parseTraceJsonl(text: string): ParsedTrace {
  const lines = text.split(/\r?\n/)
  const entries: TraceStep[] = []
  let params: Obj | undefined, init: Obj | undefined, initValue: unknown, initContext: Obj | undefined, initLine: number | undefined
  let seenAny = false

  for (let i = 0; i < lines.length; i++) {
    const raw = lines[i]!.trim()
    if (!raw) continue
    const line = i + 1
    let parsed: unknown
    try { parsed = JSON.parse(raw) } catch (e) {
      return {ok: false, line, message: `line ${line}: invalid JSON (${(e as Error).message})`}
    }
    if (!isPlainObject(parsed)) return {ok: false, line, message: `line ${line}: expected a JSON object`}

    if (!seenAny && isHeader(parsed)) {
      for (const k of Object.keys(parsed)) if (!HEADER_KEYS.has(k)) return {ok: false, line, message: `line ${line}: unknown header key ${JSON.stringify(k)}`}
      if (parsed.params !== undefined && !isPlainObject(parsed.params)) return {ok: false, line, message: `line ${line}: header params must be an object`}
      if (parsed.init !== undefined && !isPlainObject(parsed.init)) return {ok: false, line, message: `line ${line}: header init must be an object`}
      if (parsed.context !== undefined && !isPlainObject(parsed.context)) return {ok: false, line, message: `line ${line}: header context must be an object`}
      params = parsed.params as Obj | undefined
      init = parsed.init as Obj | undefined
      initValue = parsed.value
      initContext = parsed.context as Obj | undefined
      initLine = line
      seenAny = true
      continue
    }
    seenAny = true

    for (const k of Object.keys(parsed)) if (!STEP_KEYS.has(k)) return {ok: false, line, message: `line ${line}: unknown step key ${JSON.stringify(k)}`}
    if (isHeader(parsed)) return {ok: false, line, message: `line ${line}: params/init header is only allowed on the first non-empty line`}
    if (parsed.input !== undefined && parsed.request !== undefined) return {ok: false, line, message: `line ${line}: give either input or request, not both`}
    if ((parsed.input !== undefined || parsed.request !== undefined) && parsed.event !== undefined) return {ok: false, line, message: `line ${line}: give either input/request or event, not both`}
    if (parsed.state !== undefined && parsed.after !== undefined) return {ok: false, line, message: `line ${line}: give either state or after, not both`}
    if (parsed.input !== undefined && !isPlainObject(parsed.input)) return {ok: false, line, message: `line ${line}: input must be an object`}
    if (parsed.request !== undefined && !isPlainObject(parsed.request)) return {ok: false, line, message: `line ${line}: request must be an object`}
    if (parsed.event !== undefined && typeof parsed.event !== 'string') return {ok: false, line, message: `line ${line}: event must be a string`}
    if (parsed.payload !== undefined && !isPlainObject(parsed.payload)) return {ok: false, line, message: `line ${line}: payload must be an object`}
    if (parsed.state !== undefined && !isPlainObject(parsed.state)) return {ok: false, line, message: `line ${line}: state must be an object`}
    if (parsed.after !== undefined && !isPlainObject(parsed.after)) return {ok: false, line, message: `line ${line}: after must be an object`}
    if (parsed.context !== undefined && !isPlainObject(parsed.context)) return {ok: false, line, message: `line ${line}: context must be an object`}
    if (parsed.input === undefined && parsed.request === undefined && parsed.event === undefined) {
      return {ok: false, line, message: `line ${line}: step needs input (or request, or event)`}
    }
    entries.push({...parsed, line})
  }
  return {ok: true, params, init, initValue, initContext, initLine, entries}
}

const isChart = (t: TraceTarget): t is Chart<Obj, Obj, Obj> =>
  'rule' in t && typeof (t as Chart).in === 'function'

// Flatten an XState state value (e.g. `"idle"`, `{active: "paid"}`, `{payment: "paid", shipping: "sent"}`, or nested
// parallel `{editing: {bold: "on", italic: "off"}}`) into the chart's decoded state fields.
function flattenChartValue(val: unknown, decoded: Obj, stateField: string): Obj | {error: string} {
  const keys = Object.keys(decoded)
  const hasSingle = stateField in decoded
  const out: Obj = {}
  const walkPath = (v: unknown, prefix: string, field: string): string | undefined => {
    if (typeof v === 'string') {
      out[field] = prefix ? `${prefix}.${v}` : v
      return undefined
    }
    if (!isPlainObject(v)) return `expected string or object for state value, got ${JSON.stringify(v)}`
    const es = Object.entries(v)
    if (!es.length) { out[field] = '(machine)'; return undefined }
    if (es.length === 1) {
      const [k, child] = es[0]!
      const nextPrefix = prefix ? `${prefix}.${k}` : k
      // Check if `nextPrefix` is a nested parallel state whose regions live in `${field}.${nextPrefix}.<region>`.
      const subPrefix = `${field}.${nextPrefix}.`
      const hasNestedRegions = keys.some(dk => dk.startsWith(subPrefix))
      if (hasNestedRegions && isPlainObject(child)) {
        out[field] = nextPrefix
        for (const [rk, rv] of Object.entries(child)) {
          const rField = `${field}.${nextPrefix}.${rk}`
          if (!(rField in decoded)) return `unknown parallel region ${JSON.stringify(rk)} under ${JSON.stringify(nextPrefix)}`
          const err = walkPath(rv, '', rField)
          if (err) return err
        }
        return undefined
      }
      return walkPath(child, nextPrefix, field)
    }
    return `unexpected multi-key state value ${JSON.stringify(v)} for single region ${JSON.stringify(field)}`
  }

  if (hasSingle) {
    const err = walkPath(val, '', stateField)
    return err ? {error: err} : out
  }
  // Top-level parallel chart: each key of `val` is a region field name.
  if (!isPlainObject(val)) return {error: `parallel chart expects an object state value, got ${JSON.stringify(val)}`}
  for (const [rk, rv] of Object.entries(val)) {
    if (!(rk in decoded)) return {error: `unknown region ${JSON.stringify(rk)} in state value`}
    const err = walkPath(rv, '', rk)
    if (err) return {error: err}
  }
  return out
}

// Normalize a decoded rule value (converting Maps to plain objects so JSON observations compare cleanly).
function normalizeValue(v: unknown): unknown {
  if (v instanceof Map) {
    const o: Obj = {}
    for (const [k, val] of [...v.entries()].sort((a, b) => String(a[0]).localeCompare(String(b[0])))) o[String(k)] = normalizeValue(val)
    return o
  }
  if (Array.isArray(v)) return v.map(normalizeValue)
  if (isPlainObject(v)) {
    const o: Obj = {}
    for (const k of Object.keys(v).sort()) o[k] = normalizeValue(v[k])
    return o
  }
  return v
}

function deepEqual(a: unknown, b: unknown): boolean {
  if (Object.is(a, b)) return true
  if (Array.isArray(a) && Array.isArray(b)) return a.length === b.length && a.every((x, i) => deepEqual(x, b[i]))
  if (isPlainObject(a) && isPlainObject(b)) {
    const ka = Object.keys(a), kb = Object.keys(b)
    return ka.length === kb.length && ka.every(k => Object.prototype.hasOwnProperty.call(b, k) && deepEqual(a[k], b[k]))
  }
  return false
}

// Decode both scalar/kinded state fields (`r.decode`) and plain map cells (`st.maps`).
function decodeFull(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, st: State): Obj {
  const out: Obj = {...(normalizeValue(r.decode(st)) as Obj)}
  for (const [mName, entries] of Object.entries(st.maps)) {
    if (mName in out) continue
    const obj: Obj = {}
    for (const [k, v] of [...entries.entries()].sort((a, b) => a[0] - b[0])) obj[String(k)] = v
    out[mName] = obj
  }
  return out
}

function compareObserved(
  decoded: Obj,
  expectedState: Obj | undefined,
  expectedValue: unknown,
  expectedContext: Obj | undefined,
  strict: boolean,
  stateField: string,
): {field: string, expected: unknown, actual: unknown, message: string} | undefined {
  const normDecoded = normalizeValue(decoded) as Obj
  const want: Obj = {}
  if (expectedValue !== undefined) {
    const flat = flattenChartValue(expectedValue, decoded, stateField)
    if ('error' in flat) return {field: 'value', expected: expectedValue, actual: normDecoded, message: flat.error}
    Object.assign(want, flat)
  }
  if (expectedContext) Object.assign(want, expectedContext)
  if (expectedState) Object.assign(want, expectedState)

  for (const [k, rawExp] of Object.entries(want)) {
    if (!(k in normDecoded)) return {field: k, expected: rawExp, actual: undefined, message: `unknown state field ${JSON.stringify(k)} (rule has: ${Object.keys(normDecoded).join(', ')})`}
    const exp = normalizeValue(rawExp), act = normDecoded[k]
    if (!deepEqual(exp, act)) return {field: k, expected: exp, actual: act, message: `field ${k}: expected ${JSON.stringify(exp)}, got ${JSON.stringify(act)}`}
  }
  if (strict && Object.keys(want).length > 0) {
    for (const k of Object.keys(normDecoded)) {
      if (k.includes('.last.')) continue
      if (!(k in want)) return {field: k, expected: undefined, actual: normDecoded[k], message: `strict mode: state field ${JSON.stringify(k)} (value ${JSON.stringify(normDecoded[k])}) missing from trace observation`}
    }
  }
  return undefined
}

export function conformTrace(
  target: TraceTarget,
  trace: string | readonly TraceEntry[],
  opts: TraceOptions = {},
): TraceResult {
  const r = (isChart(target) ? target.rule : target) as Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>
  const m = r.machine
  const runner = interpret(m)
  const stateField = opts.stateField ?? 'state'

  let headerParams: Obj | undefined, initState: Obj | undefined, initValue: unknown, initContext: Obj | undefined, initLine: number | undefined
  let entries: TraceStep[]

  if (typeof trace === 'string') {
    const parsed = parseTraceJsonl(trace)
    if (!parsed.ok) {
      return {ok: false, steps: 0, params: opts.params ?? {}, failure: {step: 0, line: parsed.line, kind: 'parse', message: parsed.message, trace: []}}
    }
    headerParams = parsed.params
    initState = parsed.init
    initValue = parsed.initValue
    initContext = parsed.initContext
    initLine = parsed.initLine
    entries = parsed.entries
  } else {
    entries = []
    for (let i = 0; i < trace.length; i++) {
      const e = trace[i]!
      if (i === 0 && isHeader(e)) {
        headerParams = (e as TraceHeader).params
        initState = (e as TraceHeader).init
        initValue = (e as TraceHeader).value
        initContext = (e as TraceHeader).context
      } else {
        entries.push(e as TraceStep)
      }
    }
  }

  const params: Obj = {...(headerParams ?? {}), ...(opts.params ?? {})}
  let ps: Record<string, number>
  try {
    ps = r.encodeParams(params as never)
  } catch (e) {
    return {ok: false, steps: 0, params, failure: {step: 0, line: initLine, kind: 'params', message: `invalid params: ${(e as Error).message}`, trace: []}}
  }

  let st: State = runner.init(ps)
  if (m.pre && !evalC(m.pre, ps, st, m)) {
    return {ok: false, steps: 0, params, failure: {step: 0, line: initLine, kind: 'params', message: `params ${JSON.stringify(params)} violate the rule's precondition`, trace: []}}
  }

  const watchers = (opts.laws ?? []).map(w => ({law: w, w: watch(m, runner, w, ps, opts.bound ?? 8)}))
  for (const {law, w} of watchers) {
    if (!w.start(st)) {
      return {ok: false, steps: 0, params, finalState: decodeFull(r, st), failure: {step: 0, line: initLine, kind: 'law', law: law.name, message: `initial state violates law ${JSON.stringify(law.name)}`, trace: []}}
    }
  }

  if (initState !== undefined || initValue !== undefined || initContext !== undefined) {
    const cmp = compareObserved(decodeFull(r, st), initState, initValue, initContext, !!opts.strict, stateField)
    if (cmp) {
      return {
        ok: false, steps: 0, params, finalState: decodeFull(r, st),
        failure: {step: 0, line: initLine, kind: 'init', field: cmp.field, expected: cmp.expected, actual: cmp.actual, message: `initial state mismatch: ${cmp.message}`, trace: []},
      }
    }
  }

  // Normalize input keys using `opts.names` (e.g. `{method: 'take', n: 4}` -> `{method: 'take', take_n: 4}`,
  // or auto-fill single-method `method` when omitted).
  const methodNames = opts.names ? [...new Set(opts.names.filter(n => n.method).map(n => n.method!))] : []
  const normalizeInput = (raw: Obj): Obj => {
    if (!opts.names?.length) return raw
    const out: Obj = {...raw}
    if (!('method' in out) && methodNames.length === 1 && m.inputs.includes('method')) out.method = methodNames[0]!
    const activeMethod = typeof out.method === 'string' ? out.method : undefined
    for (const nm of opts.names) {
      if (nm.role !== 'input' || nm.code === nm.rule) continue
      if (nm.method && activeMethod && nm.method !== activeMethod) continue
      if (nm.code in out && !(nm.rule in out)) {
        out[nm.rule] = out[nm.code]
        delete out[nm.code]
      }
    }
    return out
  }

  const prefix: Obj[] = []
  for (let i = 0; i < entries.length; i++) {
    const entry = entries[i]!, stepNum = i + 1, line = entry.line
    const rawInput0: Obj = entry.input ?? entry.request ?? (entry.event !== undefined ? {event: entry.event, ...(entry.payload ?? {})} : undefined as never)
    if (!isPlainObject(rawInput0)) {
      return {ok: false, steps: i, params, finalState: decodeFull(r, st), failure: {step: stepNum, line, kind: 'input', message: `step ${stepNum}: missing input (or event)`, trace: prefix}}
    }
    const rawInput = normalizeInput(rawInput0)

    let req: Request
    try {
      req = r.encodeInput(rawInput as never, params as never)
    } catch (e) {
      return {ok: false, steps: i, params, finalState: decodeFull(r, st), failure: {step: stepNum, line, kind: 'input', message: `step ${stepNum}${line ? ` (line ${line})` : ''}: invalid input ${JSON.stringify(rawInput)} (${(e as Error).message})`, trace: [...prefix, rawInput]}}
    }

    prefix.push(rawInput)
    if (!allowed(m, runner, ps, st, req)) {
      return {ok: false, steps: i, params, finalState: decodeFull(r, st), failure: {step: stepNum, line, kind: 'disallowed', message: `step ${stepNum}${line ? ` (line ${line})` : ''}: input ${JSON.stringify(rawInput)} is disallowed by the rule's assumptions`, trace: prefix}}
    }

    const next = runner.step(ps, st, req)
    for (const {law, w} of watchers) {
      if (!w.step(st, req, next)) {
        return {ok: false, steps: stepNum, params, finalState: decodeFull(r, next), failure: {step: stepNum, line, kind: 'law', law: law.name, message: `step ${stepNum}${line ? ` (line ${line})` : ''}: violates law ${JSON.stringify(law.name)}`, trace: prefix}}
      }
    }
    st = next

    const obsState = entry.state ?? entry.after
    if (obsState !== undefined || entry.value !== undefined || entry.context !== undefined) {
      const cmp = compareObserved(decodeFull(r, st), obsState, entry.value, entry.context, !!opts.strict, stateField)
      if (cmp) {
        return {
          ok: false, steps: stepNum, params, finalState: decodeFull(r, st),
          failure: {step: stepNum, line, kind: 'mismatch', field: cmp.field, expected: cmp.expected, actual: cmp.actual, message: `step ${stepNum}${line ? ` (line ${line})` : ''}: ${cmp.message}`, trace: prefix},
        }
      }
    }
  }

  return {ok: true, steps: entries.length, params, finalState: decodeFull(r, st)}
}

export function formatTraceResult(result: TraceResult, label?: string): string {
  const head = label ? `${label}: ` : ''
  if (result.ok) return `${head}ok (${result.steps} step${result.steps === 1 ? '' : 's'} conformed)`
  const f = result.failure!
  const lines = [`${head}FAIL (${f.kind}): ${f.message}`]
  if (f.trace.length) lines.push(`  trace (${f.trace.length} step${f.trace.length === 1 ? '' : 's'}): ${f.trace.map(x => JSON.stringify(x)).join(' -> ')}`)
  return lines.join('\n')
}
