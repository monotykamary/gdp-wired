import {cliFs as fs, cliPath as path} from './cli-io.ts'
import type {Extraction} from './extract.ts'
import type {Built} from './laws.ts'
import {shortestNativeFailure} from './source-check.ts'

export type RegressionEmit = {file?: string, skipped?: string}

function hasNamedExport(source: string, entry: string, standalone: boolean): boolean {
  const direct = new RegExp('^\\s*export\\s+' + (standalone ? '(?:function|const)' : 'class') + '\\s+' + entry + '\\b', 'm')
  const named = new RegExp('^\\s*export\\s*\\{[^}]*\\b(?:as\\s+)?' + entry + '\\b[^}]*\\}', 'm')
  return direct.test(source) || named.test(source)
}

// Never splice a law or a printed model trace into executable JavaScript.
// Only emit comparisons whose operands can be reconstructed from native calls.
export function emitRegression(
  file: string,
  x: Extraction,
  built: Pick<Built, 'law' | 'kind' | 'method'>,
  name: string,
  expr: string,
): RegressionEmit {
  const m = x.model
  if (!m || !x.rule || m.params.length || (!m.standalone && m.shape !== 'class')) return {}
  const entry = m.entry
  if (!/^[A-Za-z_]\w*$/.test(entry) || !hasNamedExport(fs.readFileSync(file, 'utf8'), entry, !!m.standalone)) return {}
  const match = /^\s*(-?\w+)\s*(<=|>=|==|!=|<|>)\s*(-?\w+)\s*$/.exec(expr)
  if (!match || x.names?.some(n => n.role === 'clock' || n.role === 'answer')) return {}
  const trace = shortestNativeFailure(x.rule, built.law, !!m.standalone, {
    allowInitial: built.kind === 'law',
    accept: o => !o.failed && o.args.every(scalar),
  })
  if (!trace || (m.standalone && !trace.length)) return {}
  const last = trace.at(-1)
  const isState = (key: string) => !m.standalone && !!x.names?.some(n => n.role === 'state' && n.code === key)
  const isMethodInput = (key: string) => !!built.method && !!x.names?.some(n => n.role === 'input' && n.code === key && n.method === built.method)
  const hasBinding = (key: string) => !!last && Object.hasOwn(last.bindings, key) && scalar(last.bindings[key])
  const constValue = (key: string) => {
    const hit = x.names?.find(n => n.role === 'const' && n.code === key && scalar(n.value))
    return hit ? JSON.stringify(hit.value) : undefined
  }
  const operand = (key: string) => {
    if (/^(?:true|false|-?(?:0|[1-9]\d*))$/.test(key)) return key
    if (built.kind === 'step' && key === 'result' && last && scalar(last.result)) return 'result'
    if (m.standalone) return hasBinding(key) ? JSON.stringify(last!.bindings[key]) : constValue(key)
    if (built.kind === 'law') return isState(key) ? 'subject[' + JSON.stringify(key) + ']' : constValue(key)
    // Class step law: match laws.ts precedence — explicit method argument beats
    // state field, while state field beats another method's argument.
    if (isMethodInput(key)) return hasBinding(key) ? JSON.stringify(last!.bindings[key]) : undefined
    if (isState(key)) return 'subject[' + JSON.stringify(key) + ']'
    if (hasBinding(key)) return JSON.stringify(last!.bindings[key])
    return constValue(key)
  }
  const a = operand(match[1]!), b = operand(match[3]!)
  if (!a || !b || ![a, b].some(v => v === 'result' || v.startsWith('subject['))) return {}
  const op = ['==', '!='].includes(match[2]!) ? match[2] + '=' : match[2]
  const lines = ["import {test} from 'node:test'", "import {ok} from 'node:assert/strict'",
    'import {' + entry + ' as Target} from ' + JSON.stringify('./' + encodeURIComponent(path.basename(file))), '',
    'test(' + JSON.stringify(name) + ', () => {']
  if (!m.standalone) lines.push('  const subject = new Target()')
  for (const call of trace) {
    const fn = m.standalone ? 'Target' : 'subject[' + JSON.stringify(call.method) + ']'
    lines.push('  ' + (call === last && [a, b].includes('result') ? 'const result = ' : '') + fn + '(' + call.args.map(v => JSON.stringify(v)).join(', ') + ')')
  }
  lines.push('  ok(' + a + ' ' + op + ' ' + b + ')', '})', '')
  const target = file + '.' + (entry + '-' + name).replace(/[^\w-]/g, '-').slice(0, 100) + '.test.mjs'
  try {
    fs.writeFileSync(target, lines.join('\n'), {flag: 'wx'})
    return {file: target}
  } catch (e) {
    if ((e as NodeJS.ErrnoException)?.code === 'EEXIST') return {skipped: 'regression test already exists: ' + target}
    throw e
  }
}

function scalar(value: unknown) {
  return typeof value === 'string' || typeof value === 'boolean' || Number.isSafeInteger(value) && !Object.is(value, -0)
}
