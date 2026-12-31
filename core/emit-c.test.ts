// Tests & differential conformance for `core/emit-c.ts` (ISO C23 emitter).
import {expect, test} from 'bun:test'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {emitC, emitCMachine} from './emit-c.ts'
import {nat, rule, when} from './dsl.ts'
import {atMost, get, interpret, ite, min, n, plus, seeded, x, type Law, type Machine} from './machine.ts'
import {proveLaws} from '../kernel/prove.ts'

function findCompiler(): {cmd: string, kind: 'ftlc' | 'clang' | 'gcc', stdFlag?: string} | undefined {
  for (const [cmd, kind] of [['ftlc', 'ftlc'], ['clang', 'clang'], ['gcc', 'gcc']] as const) {
    try {
      execFileSync(cmd, ['--version'], {stdio: 'ignore'})
      if (kind === 'ftlc') return {cmd, kind}
      // GCC 13 uses -std=c2x; GCC 14+ and Clang 18+ accept -std=c23
      let stdFlag = '-std=c23'
      try {
        execFileSync(cmd, ['-std=c23', '-x', 'c', '-fsyntax-only', '/dev/null'], {stdio: 'ignore'})
      } catch {
        stdFlag = '-std=c2x'
      }
      return {cmd, kind, stdFlag}
    } catch { /* next */ }
  }
  return undefined
}

const compiler = findCompiler()

test('emitC emits deterministic SHA-256 provenance, structs, check_laws, and policy_shield', () => {
  const budget = rule('budget')
    .params({cap: nat})
    .inputs({amt: nat})
    .state({used: () => 0})
    .flags(({used, amt, cap}) => ({
      ok: used.plus(amt).atMost(cap),
    }))
    .step(({used, amt, ok}) => ({
      used: when(ok, used.plus(amt), used),
    }))
  const law = budget.law('never past cap', ({used, cap}) => used.atMost(cap))
  const res = emitC(budget, {laws: [law]})
  expect(res.allProven).toBe(true)
  expect(res.digest).toMatch(/^sha256:[0-9a-f]{64}$/)
  expect(res.prefix).toBe('budget')
  expect(res.source).toContain('BUDGET_ALL_PROVEN = true')
  expect(res.source).toContain('budget_init(')
  expect(res.source).toContain('budget_step(')
  expect(res.source).toContain('budget_check_laws(')
  expect(res.source).toContain('budget_shield_enforce(')
  // Deterministic
  expect(emitC(budget, {laws: [law]}).source).toBe(res.source)
})

test('emitCMachine refuses unproven laws unless allowUnproven is set', () => {
  const m: Machine = {
    name: 'unproven_demo',
    params: ['cap'],
    inputs: ['amt'],
    state: {used: n(0)},
    step: {state: {used: plus(x('used'), x('amt'))}},
  }
  const laws: Law[] = [{name: 'under', holds: atMost(x('used'), x('cap'))}]
  expect(() => emitCMachine(m, {laws})).toThrow(/refusing to emit unproven/)
  const allowed = emitCMachine(m, {laws, allowUnproven: true})
  expect(allowed.allProven).toBe(false)
  expect(allowed.source).toContain('UNPROVEN_DEMO_ALL_PROVEN = false')
})

;(compiler ? test : test.skip)('differential conformance: emitted C23 rule matches reference interpreter 100%', () => {
  // Build a machine with params, inputs, scalar state, map state, flags, min, and saturating sub
  const m: Machine = {
    name: 'quota_wallet',
    params: ['cap'],
    inputs: ['amt', 'acct', 'refund'],
    state: {used: n(0)},
    maps: {spent: 0},
    step: {
      flags: {
        allow: atMost(plus(x('used'), x('amt')), x('cap')),
      },
      state: {
        used: ite({op: 'flag', name: 'allow'}, plus(x('used'), x('amt')), {op: 'sub', a: x('used'), b: x('refund')}),
      },
      maps: {
        spent: {
          key: x('acct'),
          value: min(plus(get('spent', x('acct')), x('amt')), x('cap')),
        },
      },
    },
  }
  const laws: Law[] = [
    {name: 'under_cap', holds: atMost(x('used'), x('cap'))},
    {name: 'cell_under_cap', holds: atMost(get('spent', x('j')), x('cap')), forall: 'j'},
  ]
  const v = proveLaws(m, laws)
  expect(v.proven && v.checked).toBe(true)

  const emitted = emitCMachine(m, {
    laws,
    lawReports: laws.map(l => ({name: l.name, proven: v.proven, checked: v.checked})),
  })

  // Generate 200 deterministic random requests and compare interpreter vs compiled C23 binary step-by-step
  const rand = seeded(42)
  const cap = 50
  const reqs: {amt: number, acct: number, refund: number}[] = []
  for (let i = 0; i < 200; i++) {
    reqs.push({amt: rand(25), acct: rand(5), refund: rand(12)})
  }

  const ref = interpret(m)
  let st = ref.init({cap})
  const expectedLines: string[] = [`INIT ${st.scalars.used ?? 0} 0 0 0 0 0`]
  for (const r of reqs) {
    const ok = (st.scalars.used ?? 0) + r.amt <= cap
    st = ref.step({cap}, st, r)
    const cells = [0, 1, 2, 3, 4].map(k => st.maps.spent?.get(k) ?? 0).join(' ')
    expectedLines.push(`STEP ${ok ? 1 : 0} ${st.scalars.used ?? 0} ${cells}`)
  }

  const work = mkdtempSync(`${tmpdir()}/gdp-emit-c-`)
  try {
    writeFileSync(`${work}/quota_wallet.h`, emitted.source)
    const driver = `
#include <stdio.h>
#include "quota_wallet.h"
static int noop_action(void *ctx) { (*(int *)ctx)++; return 0; }
int main(void) {
  quota_wallet_params_t p = { .cap = ${cap}ULL };
  quota_wallet_state_t st;
  if (!quota_wallet_init(&p, &st)) return 2;
  if (!quota_wallet_check_laws(&p, &st)) return 3;
  printf("INIT %llu %llu %llu %llu %llu %llu\\n",
    (unsigned long long)st.used,
    (unsigned long long)quota_wallet_map_get(&st.spent, 0),
    (unsigned long long)quota_wallet_map_get(&st.spent, 1),
    (unsigned long long)quota_wallet_map_get(&st.spent, 2),
    (unsigned long long)quota_wallet_map_get(&st.spent, 3),
    (unsigned long long)quota_wallet_map_get(&st.spent, 4));
  const struct { uint64_t amt, acct, refund; } reqs[] = {
    ${reqs.map(r => `{${r.amt}ULL, ${r.acct}ULL, ${r.refund}ULL}`).join(',\n    ')}
  };
  for (size_t i = 0; i < sizeof(reqs)/sizeof(reqs[0]); i++) {
    quota_wallet_input_t in = { .amt = reqs[i].amt, .acct = reqs[i].acct, .refund = reqs[i].refund };
    quota_wallet_step_result_t r = quota_wallet_step(&p, &st, &in);
    if (!r.ok) return 4;
    st = r.state;
    if (!quota_wallet_check_laws(&p, &st)) return 5;
    printf("STEP %d %llu %llu %llu %llu %llu %llu\\n",
      r.flags.allow ? 1 : 0,
      (unsigned long long)st.used,
      (unsigned long long)quota_wallet_map_get(&st.spent, 0),
      (unsigned long long)quota_wallet_map_get(&st.spent, 1),
      (unsigned long long)quota_wallet_map_get(&st.spent, 2),
      (unsigned long long)quota_wallet_map_get(&st.spent, 3),
      (unsigned long long)quota_wallet_map_get(&st.spent, 4));
  }
  quota_wallet_policy_shield_t sh;
  if (!quota_wallet_shield_init(&sh, &p)) return 6;
  int ran = 0, rc = -1;
  quota_wallet_input_t ok_in = { .amt = 30ULL, .acct = 1ULL, .refund = 0ULL };
  quota_wallet_input_t bad_in = { .amt = 30ULL, .acct = 1ULL, .refund = 0ULL };
  if (!quota_wallet_shield_enforce(&sh, QUOTA_WALLET_FLAG_ALLOW, &ok_in, noop_action, &ran, &rc)) return 7;
  if (ran != 1 || rc != 0) return 8;
  if (quota_wallet_shield_enforce(&sh, QUOTA_WALLET_FLAG_ALLOW, &bad_in, noop_action, &ran, &rc)) return 9;
  if (ran != 1) return 10;
  return 0;
}
`
    writeFileSync(`${work}/driver.c`, driver)
    const bin = `${work}/driver`
    const flags = compiler!.kind === 'ftlc'
      ? ['-O3', '-Wall', '-Wextra', '-Werror', `-I${work}`, `${work}/driver.c`, '-o', bin]
      : [compiler!.stdFlag ?? '-std=c23', '-O3', '-Wall', '-Wextra', '-Werror', `-I${work}`, `${work}/driver.c`, '-o', bin]
    execFileSync(compiler!.cmd, flags, {stdio: 'pipe'})
    const actual = execFileSync(bin, [], {encoding: 'utf8'}).trim().split('\n')
    expect(actual).toEqual(expectedLines)

    if (compiler!.kind === 'ftlc') {
      execFileSync('ftlc', ['--diff-opt', `-I${work}`, `${work}/driver.c`], {stdio: 'pipe'})
    }
  } finally {
    rmSync(work, {recursive: true, force: true})
  }
})
