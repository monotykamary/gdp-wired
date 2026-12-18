import {cliFs as fs, cliPath as path} from './cli-io.ts'
import type {Extraction} from './extract.ts'
import {shortestNativeFailure} from './source-check.ts'

// Never splice a law or a printed model trace into executable JavaScript.
// Only emit comparisons whose operands can be reconstructed from native calls.
export function emitRegression(file: string, x: Extraction, law: object, name: string, expr: string): string | undefined {
  const m = x.model
  if (!m || !x.rule || m.params.length || (!m.standalone && m.shape !== 'class')) return
  const entry = m.entry
  if (!/^[A-Za-z_]\w*$/.test(entry) || !new RegExp('^export\\s+' + (m.standalone ? '(?:function|const)' : 'class') + '\\s+' + entry + '\\b', 'm').test(fs.readFileSync(file, 'utf8'))) return
  const match = /^\s*(\w+)\s*(<=|>=|==|!=|<|>)\s*(-?\w+)\s*$/.exec(expr)
  if (!match || x.names?.some(n => n.role === 'clock' || n.role === 'answer')) return
  const trace = shortestNativeFailure(x.rule, law, !!m.standalone)
  if (!trace?.length || trace.some(o => o.failed || o.args.some(a => !scalar(a)))) return
  const last = trace.at(-1)!
  const operand = (key: string) => {
    if (/^(?:true|false|-?(?:0|[1-9]\d*))$/.test(key)) return key
    if (key === 'result' && scalar(last.result)) return 'result'
    if (Object.hasOwn(last.bindings, key) && scalar(last.bindings[key])) return JSON.stringify(last.bindings[key])
    if (!m.standalone && x.names?.some(n => n.role === 'state' && n.code === key)) return 'subject[' + JSON.stringify(key) + ']'
    return undefined
  }
  const a = operand(match[1]!), b = operand(match[3]!)
  if (!a || !b || ![a, b].some(v => v === 'result' || v.startsWith('subject['))) return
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
  fs.writeFileSync(target, lines.join('\n'), {flag: 'wx'})
  return target
}

function scalar(value: unknown) {
  return typeof value === 'string' || typeof value === 'boolean' || Number.isSafeInteger(value) && !Object.is(value, -0)
}
