// Comprehensive cross-engine parity, cross-kernel proof portability, workflow, WASM transport,
// and latency tests for the native Rust `gdp-wired` FFI bridge (`core/rust-bridge.ts`).
import {beforeAll, describe, expect, test} from 'bun:test'
import {readFileSync} from 'node:fs'
import {join} from 'node:path'

const PKG_VERSION = (JSON.parse(readFileSync(join(import.meta.dir, '..', 'package.json'), 'utf8')) as {version: string}).version
import {forall, min, nat, rule, when, yes} from './dsl.ts'
import {type Law, type Machine, atMost, ite, min as eMin, n, plus, x} from './machine.ts'
import {
  type Fold,
  type Loop,
  type QMachine,
  checkLaws,
  checkStepLaws,
  loopObligations,
} from '../kernel/kernel.ts'
import {grow, proveLaws, proveStepLaws} from '../kernel/prove.ts'
import {proveQMachine} from './rationals.ts'
import {q} from './q.ts'
import {kindCases, reseed} from './conformance.ts'
import {type Certificate, type Document, fromInterchange, toInterchange} from '../interchange/format.ts'
import {checkDocument, goalsOf} from '../interchange/check.ts'
import {
  bv,
  loadNativeBridge,
  loadWasmBridge,
  resolveNativeLibPath,
  rustAuditMachine,
  rustBoundsOf,
  rustCheckConflicts,
  rustCheckDocument,
  rustCheckRustSafety,
  rustDiffMachines,
  rustEmitRust,
  rustGoalsOf,
  rustInferLaws,
  rustProveBv,
  rustProveFold,
  rustProveKInduction,
  rustProveLaws,
  rustProveLiveness,
  rustProveLoop,
  rustProveMigration,
  rustProveStepLaws,
  rustSearch,
  rustSynthesizeGuard,
  rustVerifyProphecy,
  rustVersion,
  sanitizeMachineForRust,
} from './rust-bridge.ts'

beforeAll(() => {
  try {
    resolveNativeLibPath()
  } catch {
    const root = join(import.meta.dir, '..')
    const built = Bun.spawnSync(['bun', join(root, 'scripts', 'build-rust-core.ts')], {
      cwd: root,
      stdout: 'inherit',
      stderr: 'inherit',
      env: process.env,
    })
    if (built.exitCode !== 0) {
      throw new Error(`Failed to build Rust core cdylib (exit ${built.exitCode ?? 1})`)
    }
  }
})

// =================================================================================================
// Helpers: build a tiny real WebAssembly 1.0 module for exercising `loadWasmBridge`
// =================================================================================================

function uleb128(n: number): number[] {
  const out: number[] = []
  let v = n >>> 0
  do {
    let b = v & 0x7f
    v >>>= 7
    if (v !== 0) b |= 0x80
    out.push(b)
  } while (v !== 0)
  return out
}

function sleb128(n: number): number[] {
  const out: number[] = []
  let v = n | 0
  let more = true
  while (more) {
    let b = v & 0x7f
    v >>= 7
    if ((v === 0 && (b & 0x40) === 0) || (v === -1 && (b & 0x40) !== 0)) {
      more = false
    } else {
      b |= 0x80
    }
    out.push(b)
  }
  return out
}

function wasmSection(id: number, body: number[]): number[] {
  return [id, ...uleb128(body.length), ...body]
}

function wasmStr(s: string): number[] {
  const bytes = Array.from(new TextEncoder().encode(s))
  return [...uleb128(bytes.length), ...bytes]
}

function buildTestWasmModule(responseJson: string): Uint8Array {
  const respBytes = Array.from(new TextEncoder().encode(responseJson))
  const dataOffset = 1024
  const heapStart = 2048

  // Type section:
  //   0: (i32) -> (i32)
  //   1: (i32, i32) -> ()
  //   2: (i32, i32, i32) -> (i32)
  const typeSec = wasmSection(1, [
    3,
    0x60, 1, 0x7f, 1, 0x7f,
    0x60, 2, 0x7f, 0x7f, 0,
    0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7f,
  ])

  // Function section: 3 functions with types 0, 1, 2
  const funcSec = wasmSection(3, [3, 0, 1, 2])

  // Memory section: 1 memory, min 1 page
  const memSec = wasmSection(5, [1, 0x00, 1])

  // Global section: 1 mutable i32 = heapStart
  const globalSec = wasmSection(6, [1, 0x7f, 0x01, 0x41, ...sleb128(heapStart), 0x0b])

  // Export section: memory, gdp_wired_alloc, gdp_wired_free, gdp_wired_call
  const exportSec = wasmSection(7, [
    4,
    ...wasmStr('memory'), 0x02, 0,
    ...wasmStr('gdp_wired_alloc'), 0x00, 0,
    ...wasmStr('gdp_wired_free'), 0x00, 1,
    ...wasmStr('gdp_wired_call'), 0x00, 2,
  ])

  // Code bodies:
  //   func 0 (alloc(len) -> ptr): local 1 = global 0; global 0 = local 1 + len + 8; return local 1
  const body0 = [
    1, 1, 0x7f, // 1 local of type i32 (local 1)
    0x23, 0, // global.get 0
    0x22, 1, // local.tee 1
    0x20, 0, // local.get 0
    0x6a, // i32.add
    0x41, ...sleb128(8), // i32.const 8
    0x6a, // i32.add
    0x24, 0, // global.set 0
    0x20, 1, // local.get 1
    0x0b, // end
  ]
  //   func 1 (free(ptr, len)): nop
  const body1 = [0, 0x0b]
  //   func 2 (call(req_ptr, req_len, out_len_ptr) -> resp_ptr):
  //     *(u32*)out_len_ptr = respBytes.length; return dataOffset
  const body2 = [
    0,
    0x20, 2, // local.get 2 (out_len_ptr)
    0x41, ...sleb128(respBytes.length), // i32.const respLen
    0x36, 0x02, 0x00, // i32.store align=4 offset=0
    0x41, ...sleb128(dataOffset), // i32.const dataOffset
    0x0b, // end
  ]
  const codeSec = wasmSection(10, [
    3,
    ...uleb128(body0.length), ...body0,
    ...uleb128(body1.length), ...body1,
    ...uleb128(body2.length), ...body2,
  ])

  // Data section: passive/active memory 0 at dataOffset containing response JSON bytes
  const dataSec = wasmSection(11, [
    1,
    0, // memory index 0
    0x41, ...sleb128(dataOffset), 0x0b,
    ...uleb128(respBytes.length),
    ...respBytes,
  ])

  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, // \0asm
    0x01, 0x00, 0x00, 0x00, // version 1
    ...typeSec,
    ...funcSec,
    ...memSec,
    ...globalSec,
    ...exportSec,
    ...codeSec,
    ...dataSec,
  ])
}

// =================================================================================================
// 1. Bridge Lifecycle, Version, Error Handling & WASM Transport
// =================================================================================================

describe('Rust FFI & WASM bridge basics', () => {
  test('auto-discovers release cdylib and reports version & features', () => {
    const libPath = resolveNativeLibPath()
    expect(libPath).toContain('gdp_wired_ffi')

    const info = rustVersion()
    expect(info.version).toBe(PKG_VERSION)
    expect(info.engine).toBe('rust')
    expect(info.features).toContain('interchange-1.1')
    expect(info.features).toContain('bitvector-rup')
    expect(info.features).toContain('rust-unsafe-safety')
    expect(info.features).toContain('prophecy-borrow-verification')
    expect(info.features).toContain('emit-rust')
  })

  test('explicit loadNativeBridge handles invalid RPC errors cleanly without crashing', () => {
    const bridge = loadNativeBridge()
    try {
      const raw = bridge.callRaw('{"op":"nonexistent_op"}')
      const parsed = JSON.parse(raw) as {ok: boolean, error?: string}
      expect(parsed.ok).toBe(false)
      expect(parsed.error).toBeDefined()
      expect(() => bridge.call({op: 'nonexistent_op'})).toThrow(/Rust core RPC error/)
    } finally {
      bridge.close()
    }
  })

  test('loadWasmBridge works with standard WebAssembly.instantiate (zero wasm-bindgen)', async () => {
    const mockResp = JSON.stringify({
      ok: true,
      result: {version: '0.72.0', engine: 'rust-wasm', features: ['interchange-1.1', 'wasm32']},
    })
    const wasmBytes = buildTestWasmModule(mockResp)
    const wasmBridge = await loadWasmBridge(wasmBytes)
    expect(wasmBridge.transport).toBe('wasm')
    const ver = wasmBridge.version()
    expect(ver.version).toBe('0.72.0')
    expect(ver.engine).toBe('rust-wasm')
    expect(ver.features).toContain('wasm32')
    wasmBridge.close()
  })

  test('sanitizeMachineForRust strips function closures and direct.source cleanly', () => {
    const m: Machine = {
      name: 'div_test',
      params: ['n'],
      inputs: [],
      state: {q: n(0)},
      step: {state: {q: {op: 'get', map: 'div$2', key: x('n')}}},
      fns: {
        div$2: {
          js: 'x => Math.floor(x / 2)',
          arity: 1,
          direct: {
            kind: 'div',
            divisor: 2,
            source: {js: 'x => Math.floor(x / 2)', arity: 1, descriptor: '{"kind":"div","divisor":2}'},
          },
        },
      },
    }
    const clean = sanitizeMachineForRust(m)
    expect((clean.fns?.div$2?.direct as unknown as Record<string, unknown>)?.source).toBeUndefined()
    expect(clean.fns?.div$2?.direct?.kind).toBe('div')
  })
})

// =================================================================================================
// 2. TS <-> Rust `checkDocument` & `goalsOf` Parity (Valid + Tampered Twins)
// =================================================================================================

describe('TS <-> Rust interchange checkDocument parity', () => {
  function generateParityDocuments(): {label: string, doc: Document, expectedAccepted: boolean}[] {
    const env = process.env as Record<string, string | undefined>
    const prevCert = env.GDP_CERT
    env.GDP_CERT = 'usual'
    try {
      const budgetM: Machine = {
        name: 'budget',
        params: ['b', 'm'],
        inputs: ['c'],
        state: {s: n(0)},
        step: {
          state: {
            s: ite({op: '<', a: x('s'), b: x('b')}, plus(x('s'), eMin(x('c'), x('m'))), x('s')),
          },
        },
      }
      const budgetLaws: Law[] = [{name: 'bounded', holds: atMost(x('s'), plus(x('b'), x('m')))}]
      const lawsRes = proveLaws(budgetM, budgetLaws)
      if (!lawsRes.proof) throw new Error('expected TS laws proof')

      const stepLaws = [{name: 'monotonic', then: atMost(x('s'), x("s'"))}]
      const stepRes = proveStepLaws(budgetM, budgetLaws, stepLaws)
      if (!stepRes.proof) throw new Error('expected TS stepLaws proof')

      reseed(7)
      const kc = kindCases(1)[0]!

      const loopDef: Loop = {
        name: 'countdown',
        params: ['p'],
        inputs: [],
        state: {i: x('p')},
        while: {op: '<', a: n(0), b: x('i')},
        body: {i: {op: 'sub', a: x('i'), b: n(1)}},
      }
      const loopGoals = loopObligations(loopDef, [], x('i'))
      const loopTrees = Object.fromEntries(
        loopGoals.map(g => {
          const out = grow(g)
          if (!('tree' in out)) throw new Error(`loop goal stuck: ${g.name}`)
          return [g.name, out.tree]
        }),
      )

      const qm: QMachine = {
        name: 'half_decay',
        params: [],
        inputs: [],
        state: {x: {op: 'const', q: q(1, 1)}},
        step: {x: {op: 'mul', k: q(1, 2), a: {op: 'var', name: 'x'}}},
      }
      const qlaws = [{name: 'nonneg_and_le_1', holds: {op: '<=', a: {op: 'var', name: 'x'}, b: {op: 'const', q: q(1, 1)}} as const}]
      const qRes = proveQMachine(qm, qlaws)
      if (!qRes.proof) throw new Error('expected TS qmachine proof')

      const certs: [string, Certificate][] = [
        ['laws', {kind: 'laws', machine: budgetM, laws: budgetLaws, proof: {instances: lawsRes.proof.instances, trees: lawsRes.proof.trees}}],
        ['stepLaws', {kind: 'stepLaws', machine: budgetM, laws: budgetLaws, stepLaws, proof: stepRes.proof}],
        ['kInduction', {kind: 'kInduction', machine: kc.m, laws: kc.laws, kInduction: kc.kl, proof: kc.proof}],
        ['loop', {kind: 'loop', loop: loopDef, laws: [], rank: x('i'), trees: loopTrees}],
        ['qmachine', {kind: 'qmachine', machine: qm, laws: qlaws, trees: qRes.proof.trees}],
      ]

      const findMultiStepLeaf = (node: unknown): {leaf: unknown[]} | undefined => {
        if (Array.isArray(node)) {
          for (const item of node) {
            const found = findMultiStepLeaf(item)
            if (found) return found
          }
          return undefined
        }
        if (node && typeof node === 'object') {
          const obj = node as Record<string, unknown>
          if (Array.isArray(obj.leaf) && obj.leaf.length > 0) {
            return obj as {leaf: unknown[]}
          }
          for (const val of Object.values(obj)) {
            const found = findMultiStepLeaf(val)
            if (found) return found
          }
        }
        return undefined
      }

      const pairs: {label: string, doc: Document, expectedAccepted: boolean}[] = []
      for (const [label, cert] of certs) {
        const validDoc = JSON.parse(JSON.stringify(toInterchange(cert))) as Document
        pairs.push({label: `${label} (valid)`, doc: validDoc, expectedAccepted: true})

        const tamperedDoc = JSON.parse(JSON.stringify(validDoc)) as Document
        const leaf = findMultiStepLeaf(tamperedDoc)
        if (!leaf) throw new Error(`no leaf found to tamper in ${label}`)
        leaf.leaf.pop()
        pairs.push({label: `${label} (tampered)`, doc: tamperedDoc, expectedAccepted: false})
      }
      return pairs
    } finally {
      if (prevCert === undefined) delete env.GDP_CERT
      else env.GDP_CERT = prevCert
    }
  }

  test('TS checkDocument and Rust rustCheckDocument agree 100% on valid & tampered certificates', () => {
    const cases = generateParityDocuments()
    let tsCheckMs = 0
    let rustCheckMs = 0

    for (const {label, doc, expectedAccepted} of cases) {
      const t0 = performance.now()
      const tsRep = checkDocument(doc)
      tsCheckMs += performance.now() - t0

      const r0 = performance.now()
      const rustRep = rustCheckDocument(doc)
      rustCheckMs += performance.now() - r0

      expect(tsRep.accepted, `TS ${label}`).toBe(expectedAccepted)
      expect(rustRep.accepted, `Rust ${label}`).toBe(expectedAccepted)
      expect(rustRep.kind, `kind ${label}`).toBe(tsRep.kind)
      expect(rustRep.claims.map(c => [c.name, c.accepted]), `claims ${label}`).toEqual(
        tsRep.claims.map(c => [c.name, c.accepted]),
      )
    }

    // Verify goalsOf parity on a valid laws certificate
    const validLaws = cases.find(c => c.label === 'laws (valid)')!.doc
    const rustGoalsDoc = rustGoalsOf(validLaws)
    const tsGoalsDoc = JSON.parse(JSON.stringify(toInterchange(goalsOf(fromInterchange(validLaws))))) as Document
    expect(rustGoalsDoc.kind).toBe('goals')
    expect(tsGoalsDoc.kind).toBe('goals')
    expect(checkDocument(rustGoalsDoc).accepted).toBe(true)
    expect(rustCheckDocument(rustGoalsDoc).accepted).toBe(true)
    expect(rustCheckDocument(tsGoalsDoc).accepted).toBe(true)
    expect(checkDocument(rustGoalsDoc).claims.map(c => c.name)).toEqual(
      checkDocument(tsGoalsDoc).claims.map(c => c.name),
    )

    console.log(
      `[latency] checkDocument (${cases.length} certs): TS=${tsCheckMs.toFixed(2)}ms vs Rust(FFI)=${rustCheckMs.toFixed(2)}ms`,
    )
  })
})

// =================================================================================================
// 3. TS `rule()` -> Rust Core Proving Parity & Cross-Kernel Proof Portability
// =================================================================================================

describe('TS rule() -> Rust Core proving & cross-kernel portability', () => {
  test('budget, uncapped, one-time tokens (maps+flags+forall+stepLaw), and quota', () => {
    // 1. TS `budget` rule
    const budget = rule('budget')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
    const budgetBounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))

    // 2. TS `uncapped` rule (broken)
    const uncapped = rule('uncapped')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({b, c, s}) => ({s: when(s.lt(b), s.plus(c), s)}))
    const uncappedBounded = uncapped.law('bounded', ({s, b, m}) => s.atMost(b.plus(m)))

    // 3. TS `one-time tokens` rule (maps + flags + forall + stepLaw)
    const oneTimeTokens = rule('one_time_tokens')
      .inputs({tok: nat})
      .maps({Used: 0})
      .flags(({tok, Used}) => ({fresh: Used.at(tok).eq(0)}))
      .step(({tok, fresh, Used}) => ({Used: Used.set(tok, when(fresh, 1, Used.at(tok)))}))
    const tokAtMostOne = oneTimeTokens.law('each token used at most once', ({Used}) =>
      forall(k => Used.at(k).atMost(1)),
    )
    const tokMonotone = oneTimeTokens.stepLaw(
      'used tokens stay used',
      ({Used}, after) => forall(k => Used.at(k).atMost(after.Used.at(k))),
    )
    const tokFreshGuard = oneTimeTokens.stepLaw(
      'redeeming marks token used',
      ({tok}, after) => after.Used.at(tok).eq(1),
      ({fresh}) => fresh,
    )

    // 4. TS `quota` rule (per-account + per-day caps)
    const quota = rule('quota')
      .params({acctCap: nat, dayCap: nat})
      .inputs({acct: nat, day: nat, cost: nat})
      .maps({Acct: 0, Day: 0})
      .flags(({acct, day, cost, acctCap, dayCap, Acct, Day}) => ({
        ok: Acct.at(acct).plus(cost).atMost(acctCap).and(Day.at(day).plus(cost).atMost(dayCap)),
      }))
      .step(({acct, day, cost, ok, Acct, Day}) => ({
        Acct: Acct.set(acct, when(ok, Acct.at(acct).plus(cost), Acct.at(acct))),
        Day: Day.set(day, when(ok, Day.at(day).plus(cost), Day.at(day))),
      }))
    const quotaAcctLaw = quota.law('per-account cap', ({Acct, acctCap}) =>
      forall(k => Acct.at(k).atMost(acctCap)),
    )
    const quotaDayLaw = quota.law('per-day cap', ({Day, dayCap}) =>
      forall(k => Day.at(k).atMost(dayCap)),
    )

    // Prove in Rust AND independently verify returned proofs in TS's trusted `kernel/kernel.ts`!
    const r0 = performance.now()
    const rustBudget = rustProveLaws(budget.machine, [budgetBounded])
    const rustUncapped = rustProveLaws(uncapped.machine, [uncappedBounded])
    const rustTokens = rustProveStepLaws(
      oneTimeTokens.machine,
      [tokAtMostOne],
      [tokMonotone, tokFreshGuard],
    )
    const rustQuota = rustProveLaws(quota.machine, [quotaAcctLaw, quotaDayLaw])
    const rustProveMs = performance.now() - r0

    // Measure TS prover on the exact same 4 rules for latency comparison
    const t0 = performance.now()
    const tsBudget = proveLaws(budget.machine, [budgetBounded])
    const tsUncapped = proveLaws(uncapped.machine, [uncappedBounded])
    const tsTokens = proveStepLaws(
      oneTimeTokens.machine,
      [tokAtMostOne],
      [tokMonotone, tokFreshGuard],
    )
    const tsQuota = proveLaws(quota.machine, [quotaAcctLaw, quotaDayLaw])
    const tsProveMs = performance.now() - t0

    // Verdicts match 100%
    expect(rustBudget.proven && rustBudget.checked).toBe(true)
    expect(tsBudget.proven && tsBudget.checked).toBe(true)
    expect(rustUncapped.proven).toBe(false)
    expect(tsUncapped.proven).toBe(false)
    expect(rustTokens.proven && rustTokens.checked).toBe(true)
    expect(tsTokens.proven && tsTokens.checked).toBe(true)
    expect(rustQuota.proven && rustQuota.checked).toBe(true)
    expect(tsQuota.proven && tsQuota.checked).toBe(true)

    // Cross-kernel proof portability: Rust-produced proofs pass TS `kernel/kernel.ts`!!
    expect(rustBudget.proof).toBeDefined()
    expect(checkLaws(budget.machine, [budgetBounded], rustBudget.proof!)).toBe(true)
    expect(rustBudget.certificate).toBeDefined()
    expect(checkDocument(rustBudget.certificate).accepted).toBe(true)

    expect(rustTokens.stepProof).toBeDefined()
    expect(
      checkStepLaws(
        oneTimeTokens.machine,
        [tokAtMostOne],
        [tokMonotone, tokFreshGuard],
        rustTokens.stepProof!,
      ),
    ).toBe(true)
    expect(rustTokens.certificate).toBeDefined()
    expect(checkDocument(rustTokens.certificate).accepted).toBe(true)

    expect(rustQuota.proof).toBeDefined()
    expect(checkLaws(quota.machine, [quotaAcctLaw, quotaDayLaw], rustQuota.proof!)).toBe(true)
    expect(rustQuota.certificate).toBeDefined()
    expect(checkDocument(rustQuota.certificate).accepted).toBe(true)

    console.log(
      `[latency] prove suite (budget + uncapped + tokens + quota): TS=${tsProveMs.toFixed(2)}ms vs Rust(FFI)=${rustProveMs.toFixed(2)}ms`,
    )
  })
})

// =================================================================================================
// 4. All Rust Core Workflows & Additional Provers from TypeScript
// =================================================================================================

describe('Rust core workflows via TS bridge', () => {
  test('rustSynthesizeGuard synthesizes tightest s <= b (weakest: true) on draft budget', () => {
    const draft = rule('draft_budget')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .flags(() => ({allow: yes}))
      .step(({m, c, s, allow}) => ({s: when(allow, s.plus(min(c, m)), s)}))
    const bounded = draft.law('bounded', ({s, b, m}) => s.atMost(b.plus(m)))

    const syn = rustSynthesizeGuard(draft.machine, 'allow', [bounded], {
      reads: ['s', 'b'],
      checkWeakest: true,
    })
    expect(syn.proven).toBe(true)
    expect(syn.checked).toBe(true)
    expect(syn.weakest).toBe(true)
    expect(syn.guardSource).toContain('s <= b')
    expect(syn.repaired).toBeDefined()

    // Confirm repaired machine proves cleanly in TS kernel too!
    const verified = rustProveLaws(syn.repaired!, [bounded])
    expect(verified.proven && verified.checked).toBe(true)
    expect(checkLaws(syn.repaired!, [bounded], verified.proof!)).toBe(true)
  })

  test('rustAuditMachine catches dead flag and passes clean rule', () => {
    const clean = rule('clean_budget')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .flags(({s, b}) => ({ok: s.lt(b)}))
      .step(({m, c, s, ok}) => ({s: when(ok, s.plus(min(c, m)), s)}))
    const cleanLaw = clean.law('bounded', ({s, b, m}) => s.atMost(b.plus(m)))
    const cleanRep = rustAuditMachine(clean.machine, [cleanLaw])
    expect(cleanRep.clean).toBe(true)
    expect(cleanRep.dead_flags).toEqual([])

    const withDeadFlag = rule('dead_flag_rule')
      .params({cap: nat})
      .inputs({amt: nat})
      .state({used: 0})
      .flags(({used, cap, amt}) => ({
        allow: used.plus(amt).atMost(cap),
        impossible: used.gt(cap),
      }))
      .step(({used, amt, allow}) => ({used: when(allow, used.plus(amt), used)}))
    const capLaw = withDeadFlag.law('under_cap', ({used, cap}) => used.atMost(cap))
    const deadRep = rustAuditMachine(withDeadFlag.machine, [capLaw])
    expect(deadRep.clean).toBe(false)
    expect(deadRep.dead_flags).toContain('impossible')
  })

  test('rustBoundsOf proves tight upper bound b + m on TS budget', () => {
    const budget = rule('budget')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
    const bounded = budget.law('bounded', ({s, b, m}) => s.atMost(b.plus(m)))

    const rep = rustBoundsOf(budget.machine, [bounded], x('s'), ['b', 'm'], {direction: 'upper'})
    expect(rep.upper).not.toBeNull()
    expect(rep.upper!.proven).toBe(true)
    expect(rep.upper!.checked).toBe(true)
    expect(rep.upper!.tight).toBe(true)
    expect(rep.upper!.coefs).toEqual({b: 1, m: 1})
    expect(rep.upper!.constant).toBe(0)
  })

  test('rustCheckConflicts detects Owicki-Gries interference & proves conflict-free pair', () => {
    const guardedWriter = rule('guarded_spend')
      .params({cap: nat})
      .inputs({amt: nat})
      .state({used: 0})
      .flags(({used, amt, cap}) => ({ok: used.plus(amt).atMost(cap)}))
      .step(({used, amt, ok}) => ({used: when(ok, used.plus(amt), used)}))
    const guardedLaw = guardedWriter.law('under_cap', ({used, cap}) => used.atMost(cap))

    const rogueWriter = rule('rogue_topup')
      .params({cap: nat})
      .inputs({amt: nat})
      .state({used: 0})
      .step(({used, amt}) => ({used: used.plus(amt)}))

    const conflictRep = rustCheckConflicts([
      {name: 'guarded_spend', machine: guardedWriter.machine, laws: [guardedLaw]},
      {name: 'rogue_topup', machine: rogueWriter.machine, laws: []},
    ])
    expect(conflictRep.conflict_free).toBe(false)
    expect(conflictRep.interference_conflicts.length).toBeGreaterThan(0)
    expect(conflictRep.interference_conflicts[0]!.writer).toBe('rogue_topup')
    expect(conflictRep.interference_conflicts[0]!.target).toBe('guarded_spend')

    const refundWriter = rule('safe_refund')
      .params({cap: nat})
      .inputs({amt: nat})
      .state({used: 0})
      .step(({used, amt}) => ({used: used.minus(amt)}))

    const cleanRep = rustCheckConflicts([
      {name: 'guarded_spend', machine: guardedWriter.machine, laws: [guardedLaw]},
      {name: 'safe_refund', machine: refundWriter.machine, laws: []},
    ])
    expect(cleanRep.conflict_free).toBe(true)
    expect(cleanRep.proven_conflict_free).toBe(true)
    expect(cleanRep.checked).toBe(true)
  })

  test('rustInferLaws discovers hidden helper invariant & proveLaws(infer: true) proves it', () => {
    const paired = rule('paired')
      .params({cap: nat})
      .state({a: 0, b: 0})
      .step(({cap, a, b}) => ({
        a: when(b.lt(cap), a.plus(1), a),
        b: when(b.lt(cap), b.plus(1), b),
      }))
    const target = paired.law('a_le_cap', ({a, cap}) => a.atMost(cap))

    // Direct proof fails because `a <= cap` alone is not inductive without `a == b` (or `a <= b`)
    expect(rustProveLaws(paired.machine, [target]).proven).toBe(false)

    const inferred = rustInferLaws(paired.machine, [target])
    expect(inferred.proven).toBe(true)
    expect(inferred.checked).toBe(true)
    expect(inferred.laws.length).toBeGreaterThan(0)
    expect(checkLaws(paired.machine, [target, ...inferred.laws], inferred.verdict.proof!)).toBe(true)

    const withInf = rustProveLaws(paired.machine, [target], {infer: true})
    expect(withInf.proven && withInf.checked).toBe(true)
    expect((withInf.inferredLaws ?? []).length).toBeGreaterThan(0)
  })

  test('rustSearch with minimize: true finds minimal counterexample for uncapped budget', () => {
    const uncapped = rule('uncapped')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({b, c, s}) => ({s: when(s.lt(b), s.plus(c), s)}))
    const bounded = uncapped.law('bounded', ({s, b, m}) => s.atMost(b.plus(m)))

    const cex = rustSearch(uncapped.machine, bounded, {maxSteps: 6, maxRuns: 200, minimize: true})
    expect(cex).not.toBeNull()
    expect(cex!.trace.length).toBe(1)
    expect(cex!.params.b).toBe(1)
    expect(cex!.params.m).toBe(0)
    expect(cex!.trace[0]!.scalars.c).toBe(2)
    expect(cex!.final_state.scalars.s).toBe(2)
  })

  test('rustDiffMachines & rustProveMigration verify rule evolution & state refactor', () => {
    const oldRule = rule('old_gate')
      .params({cap: nat})
      .state({used: 0})
      .flags(({used, cap}) => ({ok: used.atMost(cap)}))
      .step(({used, ok}) => ({used: when(ok, used.plus(1), used)}))

    const newRule = rule('new_gate')
      .params({cap: nat})
      .state({used: 0})
      .flags(({used, cap}) => ({ok: used.lt(cap)}))
      .step(({used, ok}) => ({used: when(ok, used.plus(1), used)}))

    const diff = rustDiffMachines(oldRule.machine, newRule.machine, {
      compareFlagOld: 'ok',
      compareFlagNew: 'ok',
      stateMap: {used: x('used')},
    })
    expect(diff.classification).toBe('StrictlyTighter')
    expect(diff.newly_allowed.proven && diff.newly_allowed.checked).toBe(true)
    expect(diff.newly_denied.possible).toBe(true)

    const v2Rem = rule('v2_remaining')
      .params({cap: nat})
      .state({rem: ({cap}) => cap})
      .step(({rem}) => ({rem: when(rem.gt(0), rem.minus(1), rem)}))
    const v1Law = newRule.law('used_le_cap', ({used, cap}) => used.atMost(cap))
    const v2Law = v2Rem.law('rem_le_cap', ({rem, cap}) => rem.atMost(cap))

    const mig = rustProveMigration(newRule.machine, v2Rem.machine, {
      v1Laws: [v1Law],
      v2Laws: [v2Law],
      migrate: {rem: {op: 'sub', a: x('cap'), b: x('used')}},
    })
    expect(mig.proven && mig.checked).toBe(true)
    expect(mig.v1_ok && mig.transfer_ok && mig.v2_from_any_ok).toBe(true)
  })

  test('rustProveKInduction, rustProveLiveness, rustProveLoop (auto rank), and rustProveFold', () => {
    // k-induction
    const toggle = rule('toggle2')
      .state({a: 0, b: 0})
      .step(({a}) => ({a: when(a.eq(0), 1, 0), b: a}))
    const bBounded = toggle.law('b_le_1', ({b}) => b.atMost(1))
    const kindRes = rustProveKInduction(toggle.machine, [], bBounded, {maxK: 4})
    expect(kindRes.proven && kindRes.checked).toBe(true)
    expect(kindRes.certificate).toBeDefined()
    expect(checkDocument(kindRes.certificate).accepted).toBe(true)

    // liveness
    const countdown = rule('countdown')
      .params({p: nat})
      .inputs({d: nat})
      .state({cnt: ({p}) => p})
      .step(({d, cnt}) => ({cnt: when(d.gt(0), cnt.minus(1), cnt)}))
    const liveRes = rustProveLiveness(countdown.machine, [], {
      name: 'reaches_zero',
      from: atMost(n(0), x('cnt')),
      to: {op: '=', a: x('cnt'), b: n(0)},
      rank: x('cnt'),
      request: {d: n(1)},
    })
    expect(liveRes.proven && liveRes.checked).toBe(true)

    // loop without explicit rank (Rust synthesizes rank via find_rank)
    const loopDef: Loop = {
      name: 'down',
      params: ['n'],
      inputs: [],
      state: {i: x('n')},
      while: {op: '<', a: n(0), b: x('i')},
      body: {i: {op: 'sub', a: x('i'), b: n(1)}},
    }
    const loopRes = rustProveLoop(loopDef, [])
    expect(loopRes.proven && loopRes.checked).toBe(true)
    expect((loopRes.rank ?? []).length).toBeGreaterThan(0)
    expect(checkDocument(loopRes.certificate).accepted).toBe(true)

    // fold
    const foldDef: Fold = {
      name: 'tree_size',
      params: [],
      inputs: [],
      leaf: {sz: n(1)},
      node: {sz: plus(plus(x('l_sz'), x('r_sz')), n(1))},
    }
    const foldRes = rustProveFold(foldDef, [{name: 'pos', holds: atMost(n(1), x('sz'))}])
    expect(foldRes.proven && foldRes.checked).toBe(true)
    expect(checkDocument(foldRes.certificate).accepted).toBe(true)
  })

  test('rustProveBv proves CleverLang u32 safe average and refutes overflowing (a + b) / 2', () => {
    const a = bv.u32('a')
    const b = bv.u32('b')

    // Safe average: a + (b - a) / 2 under a <= b, with overflow/div-zero trap checking enabled
    const safeAvg = bv.checkedAdd(a, bv.udiv(bv.checkedSub(b, a), bv.const(2, 32)))
    const safeClaim = bv.implies(
      bv.ule(a, b),
      bv.and(bv.ule(a, safeAvg), bv.ule(safeAvg, b)),
    )
    const t0 = performance.now()
    const safeVerdict = rustProveBv('safe_average_u32', safeClaim, {checkTraps: true})
    const safeMs = performance.now() - t0
    expect(safeVerdict.kind).toBe('proven')
    if (safeVerdict.kind === 'proven') {
      expect(safeVerdict.checked).toBe(true)
      expect(safeVerdict.clauses).toBeGreaterThan(0)
      expect(safeVerdict.rupSteps).toBeGreaterThan(0)
    }

    // Broken average: (a + b) / 2 overflows u32::MAX when a + b >= 2^32
    const brokenAvg = bv.udiv(bv.checkedAdd(a, b), bv.const(2, 32))
    const brokenClaim = bv.implies(
      bv.ule(a, b),
      bv.and(bv.ule(a, brokenAvg), bv.ule(brokenAvg, b)),
    )
    const t1 = performance.now()
    const brokenVerdict = rustProveBv('broken_average_u32', brokenClaim, {checkTraps: true})
    const brokenMs = performance.now() - t1
    expect(brokenVerdict.kind).toBe('counterexample')
    if (brokenVerdict.kind === 'counterexample') {
      expect(brokenVerdict.trapped).toBe(true)
      expect(brokenVerdict.inputs.a!).toBeLessThanOrEqual(brokenVerdict.inputs.b!)
      expect(brokenVerdict.inputs.a! + brokenVerdict.inputs.b!).toBeGreaterThan(0xffffffff)
    }

    console.log(
      `[latency] prove_bv u32 average: safe(RUP-checked)=${safeMs.toFixed(2)}ms, broken(overflow-trap)=${brokenMs.toFixed(2)}ms`,
    )
  })

  test('rustCheckRustSafety proves guarded get_unchecked and flags unguarded get_unchecked', () => {
    const safeSrc = `
      pub fn safe_peek(xs: &[u64], i: usize) -> u64 {
        if i < xs.len() {
          unsafe { *xs.get_unchecked(i) }
        } else {
          0
        }
      }
    `
    const safeRep = rustCheckRustSafety(safeSrc)
    expect(safeRep.all_proven).toBe(true)
    expect(safeRep.results.length).toBeGreaterThan(0)
    expect(safeRep.results.every(r => r.status === 'Proven')).toBe(true)

    const unsafeSrc = `
      pub fn unguarded_peek(xs: &[u64], i: usize) -> u64 {
        unsafe { *xs.get_unchecked(i) }
      }
    `
    const unsafeRep = rustCheckRustSafety(unsafeSrc)
    expect(unsafeRep.all_proven).toBe(false)
    expect(unsafeRep.results.some(r => r.status === 'Broken')).toBe(true)
    expect(unsafeRep.results.find(r => r.status === 'Broken')?.miri_plan).not.toBeNull()
  })

  test('rustEmitRust emits self-contained Rust source for TS budget', () => {
    const budget = rule('budget')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))

    const emitted = rustEmitRust(budget.machine, {
      moduleName: 'budget',
      noStd: true,
      provenanceLaws: [['spend stays within b + m', true, true]],
    })
    expect(emitted.struct_name).toBe('Budget')
    expect(emitted.all_proven).toBe(true)
    expect(emitted.digest).toMatch(/^sha256:[0-9a-f]{64}$/)
    expect(emitted.source).toContain('pub struct Budget')
    expect(emitted.source).toContain('spend stays within b + m: proven, kernel-checked')
    expect(emitted.source).not.toContain('use std::')
  })

  test('rustVerifyProphecy proves transfer & pick_max/bump_max, refutes broken transfer, and refuses unsafe/RefCell', () => {
    const validSrc = `
      /// requires: amt <= from.now
      /// ensures: from.fin + to.fin == from.now + to.now && to.fin >= to.now
      pub fn transfer(from: &mut u64, to: &mut u64, amt: u64) {
        *from -= amt;
        *to += amt;
      }

      /// ensures: (a.now >= b.now => result.now == a.now && a.fin == result.fin && b.fin == b.now)
      ///       && (a.now < b.now  => result.now == b.now && b.fin == result.fin && a.fin == a.now)
      pub fn pick_max<'a>(a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
        if *a >= *b { a } else { b }
      }

      /// ensures: a.fin + b.fin == a.now + b.now + 1
      pub fn bump_max(a: &mut u64, b: &mut u64) {
        *pick_max(a, b) += 1;
      }
    `
    const okRep = rustVerifyProphecy(validSrc)
    expect(okRep.all_proven).toBe(true)
    expect(okRep.refusals).toEqual([])
    expect(okRep.functions.length).toBe(3)
    for (const fnRep of okRep.functions) {
      expect(fnRep.status).toBe('Proven')
      expect(fnRep.kernel_checked).toBe(true)
      expect(fnRep.obligations.length).toBeGreaterThan(0)
      expect(fnRep.obligations.every(o => o.status === 'Proven' && o.kernel_checked)).toBe(true)
    }

    const brokenSrc = `
      /// requires: amt <= from.now
      /// ensures: from.fin + to.fin == from.now + to.now && to.fin >= to.now
      pub fn broken_transfer(from: &mut u64, to: &mut u64, amt: u64) {
        *to += amt;
      }
    `
    const brokenRep = rustVerifyProphecy(brokenSrc)
    expect(brokenRep.all_proven).toBe(false)
    expect(brokenRep.functions[0]?.status).toBe('Refuted')
    expect(brokenRep.functions[0]?.kernel_checked).toBe(false)
    expect(brokenRep.functions[0]?.counterexample).toBeDefined()
    expect(brokenRep.functions[0]!.counterexample!.amt!).toBeGreaterThan(0)

    const refusedSrc = `
      use std::cell::RefCell;
      pub fn sneaky(cell: &RefCell<u64>) {
        let _ = cell;
      }
    `
    const refusedRep = rustVerifyProphecy(refusedSrc)
    expect(refusedRep.all_proven).toBe(false)
    expect(refusedRep.functions[0]?.status).toBe('Refused')
  })
})
