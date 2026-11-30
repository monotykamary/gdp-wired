// Offline JSONL trace conformance (core/trace.ts): Rules (with params, preconditions, assumptions, maps, laws and
// step laws) and Charts (single-region, nested compounds, top-level and nested parallel states, XState-shaped
// `{value, context}` logs), plus parse and strict-mode diagnostics.
import {expect, test} from 'bun:test'
import {min, nat, rule, when} from './dsl.ts'
import {chart} from './chart.ts'
import {conformTrace, formatTraceResult, parseTraceJsonl} from './trace.ts'

const budget = rule('budget')
  .params({b: nat, m: nat})
  .pre(({b}) => b.atLeast(1))
  .inputs({c: nat})
  .assume(({c}) => c.atMost(100))
  .state({s: 0})
  .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))

test('conformTrace on a Rule: valid JSONL trace, divergence at exact step/line, preconditions, assumptions and laws', () => {
  const good = [
    JSON.stringify({params: {b: 10, m: 4}, init: {s: 0}}),
    JSON.stringify({input: {c: 3}, state: {s: 3}}),
    JSON.stringify({input: {c: 10}, state: {s: 7}}),
    JSON.stringify({input: {c: 5}, state: {s: 11}}),
    JSON.stringify({input: {c: 5}, state: {s: 11}}),
  ].join('\n')

  const ok = conformTrace(budget, good, {
    laws: [
      budget.law('bounded', ({s, b, m}) => s.atMost(b.plus(m))),
      budget.stepLaw('monotone', (before, after) => after.s.atLeast(before.s)),
    ],
  })
  expect(ok).toEqual({ok: true, steps: 4, params: {b: 10, m: 4}, finalState: {s: 11}})
  expect(formatTraceResult(ok, 'budget')).toBe('budget: ok (4 steps conformed)')

  // State divergence on line 3 (step 2): recorded s=9 instead of capped s=7.
  const bad = [
    JSON.stringify({params: {b: 10, m: 4}}),
    JSON.stringify({input: {c: 3}, state: {s: 3}}),
    JSON.stringify({input: {c: 10}, state: {s: 9}}),
  ].join('\n')
  const fail = conformTrace(budget, bad)
  expect(fail.ok).toBe(false)
  expect(fail.failure).toMatchObject({step: 2, line: 3, kind: 'mismatch', field: 's', expected: 9, actual: 7})
  expect(fail.failure!.trace).toEqual([{c: 3}, {c: 10}])
  expect(formatTraceResult(fail, 'budget')).toContain('FAIL (mismatch)')

  // Precondition violation: b=0 violates b >= 1.
  const badPre = conformTrace(budget, JSON.stringify({params: {b: 0, m: 4}}))
  expect(badPre.ok).toBe(false)
  expect(badPre.failure!.kind).toBe('params')

  // Assumption violation: c=200 violates c <= 100.
  const badAssume = conformTrace(budget, [
    JSON.stringify({params: {b: 10, m: 4}}),
    JSON.stringify({input: {c: 200}}),
  ].join('\n'))
  expect(badAssume.ok).toBe(false)
  expect(badAssume.failure).toMatchObject({step: 1, line: 2, kind: 'disallowed'})

  // Law violation on a valid execution trace (false law: s <= b).
  const badLaw = conformTrace(budget, good, {laws: [budget.law('too tight', ({s, b}) => s.atMost(b))]})
  expect(badLaw.ok).toBe(false)
  expect(badLaw.failure).toMatchObject({step: 3, line: 4, kind: 'law', law: 'too tight'})
})

test('conformTrace on a Rule with maps and strict mode', () => {
  const caps = rule('caps')
    .params({cap: nat})
    .inputs({k: nat, n: nat})
    .maps({used: 0})
    .step(({cap, k, n, used}) => ({used: used.set(k, when(used.at(k).plus(n).atMost(cap), used.at(k).plus(n), used.at(k)))}))

  const trace = [
    {params: {cap: 5}},
    {input: {k: 1, n: 3}, state: {used: {1: 3}}},
    {input: {k: 1, n: 4}, state: {used: {1: 3}}},
    {input: {k: 2, n: 5}, state: {used: {1: 3, 2: 5}}},
  ]
  expect(conformTrace(caps, trace, {strict: true})).toMatchObject({ok: true, steps: 3})

  // Strict mode rejects missing state fields.
  const two = rule('two').inputs({x: nat}).state({a: 0, b: 0}).step(({x, a, b}) => ({a: a.plus(x), b}))
  expect(conformTrace(two, [{input: {x: 1}, state: {a: 1}}], {strict: false}).ok).toBe(true)
  const strictFail = conformTrace(two, [{input: {x: 1}, state: {a: 1}}], {strict: true})
  expect(strictFail.ok).toBe(false)
  expect(strictFail.failure).toMatchObject({kind: 'mismatch', field: 'b'})
})

test('conformTrace on Charts with XState-shaped {value, context} traces, including nested parallel states', () => {
  const editor = chart('editor')
    .context({edits: 0})
    .states({
      idle: {},
      editing: {
        parallel: true,
        states: {
          bold: {states: {off: {}, on: {}}},
          italic: {states: {off: {}, on: {}}},
        },
      },
    })
    .on('OPEN', {from: 'idle', to: 'editing'})
    .on('TOGGLE_BOLD', {from: 'editing.bold.off', to: 'editing.bold.on', set: ({edits}) => ({edits: edits.plus(1)})})
    .on('TOGGLE_BOLD', {from: 'editing.bold.on', to: 'editing.bold.off', set: ({edits}) => ({edits: edits.plus(1)})})
    .on('TOGGLE_ITALIC', {from: 'editing.italic.off', to: 'editing.italic.on'})
    .on('CLOSE', {from: 'editing', to: 'idle'})

  const jsonl = [
    JSON.stringify({init: {state: 'idle', edits: 0}}),
    JSON.stringify({event: 'OPEN', value: {editing: {bold: 'off', italic: 'off'}}, context: {edits: 0}}),
    JSON.stringify({event: 'TOGGLE_BOLD', value: {editing: {bold: 'on', italic: 'off'}}, context: {edits: 1}}),
    JSON.stringify({event: 'TOGGLE_ITALIC', value: {editing: {bold: 'on', italic: 'on'}}, context: {edits: 1}}),
    JSON.stringify({event: 'CLOSE', value: 'idle', context: {edits: 1}}),
  ].join('\n')

  expect(conformTrace(editor, jsonl)).toMatchObject({ok: true, steps: 4})

  const wrongValue = [
    JSON.stringify({event: 'OPEN'}),
    JSON.stringify({event: 'TOGGLE_BOLD', value: {editing: {bold: 'off', italic: 'off'}}}),
  ].join('\n')
  const fail = conformTrace(editor, wrongValue)
  expect(fail.ok).toBe(false)
  expect(fail.failure).toMatchObject({step: 2, line: 2, kind: 'mismatch', field: 'state.editing.bold', expected: 'off', actual: 'on'})
})

test('parseTraceJsonl reports malformed JSON, unknown keys, and misplaced headers cleanly', () => {
  expect(parseTraceJsonl('{bad')).toMatchObject({ok: false, line: 1})
  expect(parseTraceJsonl(JSON.stringify({inpt: {c: 1}}))).toMatchObject({ok: false, line: 1})
  expect(parseTraceJsonl(`${JSON.stringify({input: {c: 1}})}\n${JSON.stringify({params: {b: 1}})}`)).toMatchObject({ok: false, line: 2})
  expect(parseTraceJsonl(JSON.stringify({state: {s: 0}}))).toMatchObject({ok: false, line: 1})
})
