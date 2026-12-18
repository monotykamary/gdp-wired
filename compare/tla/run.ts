// Run each pair in a fresh process so RSS and timeouts belong to one case.
import {spawnSync} from 'node:child_process'
import {explainVerdict, forall, min, nat, oneOf, proveRule, recur, rule, when} from '../../core/dsl.ts'
import {checkWithEverystate, checkWithTlaTs, type ToTlaOptions} from '../../core/tla.ts'
import {accounts, accountsLaw} from '../../examples/infer.ts'

function fixture(name: string): {r: Parameters<typeof proveRule>[0], law: Parameters<typeof proveRule>[1][number], options: ToTlaOptions} {
  if (name === 'maps') {
    const r = rule('DayCap').params({b: nat}).inputs({k: nat, c: nat}).maps({Day: 0})
      .step(({b, k, c, Day}) => ({Day: Day.set(k, when(Day.at(k).plus(c).atMost(b), Day.at(k).plus(c), Day.at(k)))}))
    return {r, options: {params: {b: 3}, inputs: {k: 1, c: 2}, keys: 2}, law: r.law('day cap', ({Day, b}) => forall(d => Day.at(d).atMost(b)))}
  }
  if (name === 'recur') {
    const stepFn = recur('capStep', {args: [], zero: 0, next: (_x, prev) => min(prev.plus(1), 3)}, {bounded: (_x, v) => v.atMost(3)})
    const r = rule('RecurCap').inputs({n: nat}).state({x: 0}).fns({stepFn})
      .step(({n, stepFn}) => ({x: stepFn(n)}))
    return {r, options: {inputs: {n: 4}}, law: r.law('bounded', ({x}) => x.atMost(3))}
  }
  if (name === 'symView') {
    const r = rule('SymMap').inputs({k: nat}).maps({M: 0})
      .step(({k, M}) => ({M: M.set(k, min(M.at(k).plus(1), 2))}))
    return {r, options: {inputs: {k: 2}, keys: 3, symmetryView: true}, law: r.law('cell cap', ({M}) => forall(k => M.at(k).atMost(2)))}
  }
  if (name === 'ring') {
    // Three sites can pass a token to their successor. Only its owner may send.
    const r = rule('Ring').inputs({sender: oneOf('A','B','C')}).state({a: 1, b: 0, c: 0})
      .step(({sender, a, b, c}) => {
        const ab = sender.is('A').and(a.eq(1)), bc = sender.is('B').and(b.eq(1)), ca = sender.is('C').and(c.eq(1))
        return {
          a: when(ab, 0, when(ca, 1, a)),
          b: when(bc, 0, when(ab, 1, b)),
          c: when(ca, 0, when(bc, 1, c)),
        }
      })
    return {r, options: {}, law: r.law('one token', ({a,b,c}) => a.plus(b).plus(c).eq(1))}
  }
  if (name === 'pipeline') {
    // Each stage inherits its predecessor's cap. Three missing invariants.
    const r = rule('Pipeline').inputs({n: nat}).state({a: 0, b: 0, c: 0, d: 0})
      .step(({n, a, b, c}) => ({a: min(n, 3), b: a, c: b, d: c}))
    return {r, options: {inputs: {n: 4}}, law: r.law('last stage bounded', ({d}) => d.atMost(3))}
  }
  if (name === 'largeInput') {
    const r = rule('Boundary').inputs({n: nat}).state({bad: 0})
      .step(({n}) => ({bad: when(n.eq(1000000), 1, 0)}))
    return {r, options: {inputs: {n: [0, 1, 1000000]}}, law: r.law('zero', ({bad}) => bad.eq(0))}
  }
  if (name === 'ledger') {
    const r = accounts()
    return {r, options: {stateConstraint: 'total <= 6'}, law: accountsLaw(r)}
  }
  if (name.startsWith('counter')) {
    const max = name === 'counter10' ? 9 : 999_999_999_999
    const r = rule('Counter').inputs({}).state({count: 0}).step(({count}) => ({count: min(count.plus(1), max)}))
    return {r, options: {}, law: r.law('bounded', ({count}) => count.atMost(max))}
  }
  if (name === 'queue') {
    const r = rule('Queue').inputs({op: oneOf('putA', 'putB', 'take')}).state({size: 0})
      .step(({op, size}) => ({size: when(op.is('take'), size.minus(1), min(size.plus(1), 8))}))
    return {r, options: {}, law: r.law('capacity', ({size}) => size.atMost(8))}
  }
  if (name.startsWith('mutex')) {
    const r = rule('Mutex').inputs({op: oneOf('enterA', 'exitA', 'enterB', 'exitB')}).state({a: 0, b: 0})
      .step(({op, a, b}) => ({
        a: when(op.is('enterA').and(b.eq(0)), 1, when(op.is('exitA'), 0, a)),
        b: when(op.is('enterB').and(name === 'mutex' ? a.eq(0) : a.atLeast(0)), 1, when(op.is('exitB'), 0, b)),
      }))
    return {r, options: {}, law: r.law('exclusive', ({a, b}) => a.plus(b).atMost(1))}
  }
  const r = rule('Budget').params({b: nat, m: nat}).inputs({c: nat}).state({spent: 0})
    .step(({spent, b, m, c}) => ({spent: when(spent.lt(b), spent.plus(name === 'budget' ? min(c, m) : c), spent)}))
  return {r, options: {params: {b: 5, m: 10}, inputs: {c: name === 'miss' ? 3 : 20}},
    law: r.law('bounded', ({spent, b, m}) => spent.atMost(b.plus(m)))}
}

const cases = ['counter10', 'counter1T', 'budget', 'miss', 'uncapped', 'queue', 'mutex', 'mutexBroken', 'ring', 'ledger', 'pipeline', 'largeInput']
const parityCases = ['maps', 'recur', 'symView']
const args = process.argv.slice(2)
const parityOnly = args[0] === '--parity'
const [name, engine] = parityOnly ? [undefined, undefined] : args
if (!name) {
  const finite = new Map<string, number>()
  const runCases = parityOnly ? parityCases : cases
  for (const id of runCases) for (const backend of ['proof', 'everystate', 'tla']) {
    if (id === 'counter1T' && backend !== 'proof') {
      console.log(JSON.stringify({id, backend, status: 'skipped-state-budget'}))
      continue
    }
    const started = performance.now()
    const p = spawnSync(process.execPath, [import.meta.path, id, backend], {encoding: 'utf8', timeout: 30000})
    const wallMs = Math.round(performance.now() - started)
    if (!p.stdout.trim()) {
      console.log(JSON.stringify({id, backend, status: 'error', reason: p.error?.message ?? p.stderr.split('\n').filter(line => !/^\d+ \|/.test(line)).join('\n').slice(0, 600)}))
      process.exitCode = 1
    } else {
      const row = JSON.parse(p.stdout) as {status: string, states?: number}
      console.log(JSON.stringify({...row, wallMs}))
      // Refutations may stop on different frontiers. Full explorations
      // of the same emitted model must agree on distinct reachable states.
      if (row.status === 'exhaustive') {
        if (row.states === undefined || (finite.has(id) && finite.get(id) !== row.states)) {
          console.error('Missing or conflicting state count for ' + id)
          process.exitCode = 1
        } else finite.set(id, row.states)
      }
      if (p.status !== 0) process.exitCode = 1
    }
  }
} else {
  const {r, options, law} = fixture(name)
  const opts: ToTlaOptions = {...options, laws: [law]}
  const start = performance.now()
  const report = (status: string, extra: object) => {
    console.log(JSON.stringify({id: name, backend: engine, status, ms: Math.round(performance.now() - start),
      maxRSSKiB: process.resourceUsage().maxRSS, helperAnnotations: 0, bounds: engine === 'proof' ? null : options, ...extra}))
    const broken = name === 'largeInput' || name === 'mutexBroken' || name === 'uncapped' || (name === 'miss' && engine === 'proof')
    if (status !== (broken ? 'refuted' : engine === 'proof' ? 'proven' : 'exhaustive')) process.exitCode = 1
  }
  if (engine === 'proof') {
    const v = proveRule(r, [law])
    const {status, kernelProven, discovered} = explainVerdict(v)
    report(status, {kernel: kernelProven, discovered, inductionDepth: v.k})
  } else if (engine === 'everystate') {
    const {check} = await import('everystate')
    const {result} = checkWithEverystate(r, check, opts)
    report(result.status === 'ok' && !result.queue ? 'exhaustive' : result.status === 'invariant' ? 'refuted' : result.status, {states: result.distinct})
  } else {
    const specifier = process.env.TLA_PACKAGE ?? 'tla'
    const {check} = await import(specifier)
    const {result, exhaustive} = await checkWithTlaTs(r, check, opts)
    const status = exhaustive ? 'exhaustive'
      : ['invariant-violation', 'property-violation', 'liveness-violation'].includes(result.status) ? 'refuted'
        : result.status
    report(status, {states: 'distinctStates' in result ? result.distinctStates : undefined})
  }
}
