import {expect, test} from 'bun:test'
import {divBy, fn, forall, nat, proveRule, rule, when} from '../core/dsl.ts'
import {
  NEW_FILE_CACHE_RESET_PREAMBLE,
  leanProject,
  shardLeanItems,
  shardedLeanProject,
  toLean,
} from './emit.ts'
import {
  HANDOFF_ASSUMPTIONS_SCHEMA,
  STANDARD_PERMITTED_AXIOMS,
  auditHandoffAxioms,
  challengeSha256,
  comparatorJsonSha256,
  emitFactObligation,
  finalizeHandoffAssumptionLedger,
  specSha256,
  stripHandoffImports,
  verifyFactProof,
} from './handoff.ts'

function handshakeRule() {
  const pairs = fn(1, 'x => x * (x - 1) / 2', {
    lean: 'pairs',
    facts: f => ({
      'pairs 0 = 0': f(0).eq(0),
      'pairs (x + 1) = pairs x + x': forall(x => f(x.plus(1)).eq(f(x).plus(x))),
      '2 * pairs x = x * (x - 1)': forall(x => f(x).times(2).eq(x.mul(x.minus(1)))),
    }),
  })
  return rule('handshakes')
    .inputs({})
    .state({people: 0, shakes: 0})
    .fns({pairs, half: divBy(2)})
    .step(({people, shakes}) => ({people: people.plus(1), shakes: shakes.plus(people)}))
}

test('emitFactObligation pins custom fn facts in GdpHandoffSpec, Challenge.lean, and comparator.json', () => {
  const r = handshakeRule()
  const defs = 'def pairs : Nat → Nat\n  | 0 => 0\n  | n + 1 => pairs n + n'
  const bundle = emitFactObligation('handshakes', r.machine, {defs})

  expect(bundle.schema).toBe('gdp-wired/lean-handoff/v1')
  expect(bundle.importModule).toBe('Kernel')
  expect(bundle.fns).toEqual(['pairs'])
  expect(bundle.obligations.map(o => o.factName)).toEqual([
    'pairs: pairs 0 = 0',
    'pairs: pairs (x + 1) = pairs x + x',
    'pairs: 2 * pairs x = x * (x - 1)',
  ])
  expect(bundle.specLean).toContain('namespace GdpHandoffSpec')
  expect(bundle.specLean).toContain('def handshakes_fact_2_prop : Prop := ∀ (k : Nat), (2 * ((pairs) k)) = (k * (k - 1))')
  // Determinism: regenerating from a fresh rule with fresh forall gensyms produces the exact same hashes.
  const regen = emitFactObligation('handshakes', handshakeRule().machine, {defs})
  expect(specSha256(regen)).toBe(specSha256(bundle))
  expect(challengeSha256(regen)).toBe(challengeSha256(bundle))
  expect(comparatorJsonSha256(regen)).toBe(comparatorJsonSha256(bundle))

  expect(bundle.proofStubLean).toContain('theorem handshakes_fact_2 : GdpHandoffSpec.handshakes_fact_2_prop := by')
  expect(bundle.verifierLean).toContain('theorem verified_handshakes_fact_2 : GdpHandoffSpec.handshakes_fact_2_prop := handshakes_fact_2')
  expect(bundle.verifierLean).toContain('set_option pp.fullNames true in\n#print axioms verified_handshakes_handoff_facts')

  // Canonical Challenge.lean + comparator.json for Lean 4.37.1 `lake comparator`
  expect(bundle.challengeLean).toContain('import Spec')
  expect(bundle.challengeLean).toContain('theorem verified_handshakes_fact_2 : GdpHandoffSpec.handshakes_fact_2_prop := sorry')
  expect(bundle.challengeLean).toContain('theorem verified_handshakes_handoff_facts')
  expect(bundle.comparatorConfig).toEqual({
    challenge_module: 'Challenge',
    solution_module: 'Verifier',
    theorem_names: [
      'verified_handshakes_fact_0',
      'verified_handshakes_fact_1',
      'verified_handshakes_fact_2',
      'verified_handshakes_handoff_facts',
    ],
    permitted_axioms: [...STANDARD_PERMITTED_AXIOMS],
    enable_nanoda: false,
  })
  expect(JSON.parse(bundle.comparatorJson)).toEqual(bundle.comparatorConfig)
  expect(bundle.assumptionLedger.schema).toBe(HANDOFF_ASSUMPTIONS_SCHEMA)
  expect(bundle.assumptionLedger.standardAxiomsOnly).toBe(true)
  expect(bundle.assumptionLedger.noExternalAxioms).toBe(true)
  expect(bundle.assumptionLedger.verdictAssumes).toEqual([])
  expect(specSha256(bundle)).toMatch(/^[a-f0-9]{64}$/)
})

test('emitFactObligation refuses functions without .lean definitions and machines without custom facts', () => {
  const opaque = fn(1, (x: number) => x * x, {
    facts: f => ({'sq(x) >= x': forall(x => f(x).atLeast(x))}),
  })
  const r1 = rule('nolean').inputs({x: nat}).state({s: 0}).fns({opaque}).step(({x, opaque}) => ({s: opaque(x)}))
  expect(() => emitFactObligation('nolean', r1.machine)).toThrow(/no \.lean definition/)

  const r2 = rule('plain').inputs({x: nat}).state({s: 0}).fns({half: divBy(2)}).step(({x, half}) => ({s: half(x)}))
  expect(() => emitFactObligation('plain', r2.machine)).toThrow(/no unproved function facts/)
})

test('emitFactObligation switches to Sets when multi-key pfacts are present', () => {
  const mono = fn(1, (x: number) => x * x, {
    lean: 'sq',
    facts: f => ({
      'monotone': forall((a, b) => a.atMost(b).implies(f(a).atMost(f(b)))),
    }),
  })
  const r = rule('mono').inputs({x: nat}).state({s: 0}).fns({mono}).step(({x, mono}) => ({s: mono(x)}))
  const bundle = emitFactObligation('mono', r.machine, {defs: 'def sq (x : Nat) : Nat := x * x'})
  expect(bundle.importModule).toBe('Sets')
  expect(bundle.obligations[0]!.multiKey).toBe(true)
  expect(bundle.specLean).toContain('def mono_handoff_pfacts : List (MLaw × List Nat)')
  expect(bundle.verifierLean).toContain('verified_mono_handoff_pfacts')
  expect(bundle.challengeLean).toContain('theorem verified_mono_handoff_pfacts')
  expect(bundle.comparatorConfig.theorem_names).toContain('verified_mono_handoff_pfacts')
})

test('PaperLib / cslib externalLibs and @[megatheorem] populate comparator.json and 1:1 assumption ledger fail-closed', () => {
  const r = handshakeRule()
  const defs = 'def pairs : Nat → Nat\n  | 0 => 0\n  | n + 1 => pairs n + n'
  const bundle = emitFactObligation('handshakes', r.machine, {
    defs,
    externalLibs: [
      {name: 'PaperLib', git: 'https://github.com/google-deepmind/formal-papers', rev: 'v1.0.0'},
      'cslib',
      'cslib-frontier',
    ],
    megatheorems: [
      {
        name: 'PaperLib.Combinatorics.handshake_formula',
        library: 'PaperLib',
        citation: 'arXiv:2601.00001',
        kind: 'megatheorem',
      },
    ],
    externalAxioms: ['Cslib.Frontier.extra_bound'],
  })

  expect(bundle.specLean).toContain('import PaperLib')
  expect(bundle.specLean).toContain('import Cslib')
  expect(bundle.specLean).toContain('import CslibFrontier')
  expect(bundle.comparatorConfig.permitted_axioms).toEqual([
    'propext',
    'Quot.sound',
    'Classical.choice',
    'PaperLib.Combinatorics.handshake_formula',
    'Cslib.Frontier.extra_bound',
  ])
  expect(bundle.assumptionLedger.noExternalAxioms).toBe(false)
  expect(bundle.assumptionLedger.standardAxiomsOnly).toBe(false)
  expect(bundle.assumptionLedger.verdictAssumes).toEqual([
    'lean:external-lib:PaperLib (rev=v1.0.0, git=https://github.com/google-deepmind/formal-papers)',
    'lean:external-lib:cslib',
    'lean:external-lib:cslib-frontier',
    'lean:megatheorem:PaperLib.Combinatorics.handshake_formula (library=PaperLib, citation=arXiv:2601.00001)',
    'lean:external-axiom:Cslib.Frontier.extra_bound',
  ])

  // Finalizing observed axioms tracks which external axioms were actually used.
  const fin = finalizeHandoffAssumptionLedger(bundle.assumptionLedger, {
    verified_handshakes_fact_0: ['propext', 'PaperLib.Combinatorics.handshake_formula'],
  })
  expect(fin.usedExternalAxioms).toEqual(['PaperLib.Combinatorics.handshake_formula'])
  expect(fin.standardAxiomsOnly).toBe(false)
  const usedEntry = fin.ledger.entries.find(e => e.name === 'PaperLib.Combinatorics.handshake_formula')
  const unusedEntry = fin.ledger.entries.find(e => e.name === 'Cslib.Frontier.extra_bound')
  expect(usedEntry?.used).toBe(true)
  expect(unusedEntry?.used).toBe(false)

  // Fail-closed: NEVER permit sorryAx, sorry, admit, Lean.ofReduceBool, Lean.trustCompiler, or native_decide axioms.
  for (const forbidden of ['sorryAx', 'Foo.sorryAx', 'sorry', 'Lean.ofReduceBool', 'Lean.trustCompiler', 'foo._native_decide.ax_1']) {
    expect(() => emitFactObligation('handshakes', r.machine, {
      defs,
      megatheorems: [{name: forbidden}],
    })).toThrow(/forbidden/i)
    expect(() => emitFactObligation('handshakes', r.machine, {
      defs,
      externalAxioms: [forbidden],
    })).toThrow(/forbidden/i)
  }
})

test('auditHandoffAxioms enforces exact theorem coverage, permitted megatheorems, and fail-closed rejections', () => {
  const req = ['verified_a', 'verified_b']
  const ok = `'verified_a' depends on axioms: [propext, Classical.choice, Quot.sound]\n'verified_b' does not depend on any axioms`
  expect(auditHandoffAxioms(ok, req)).toEqual({
    verified_a: ['propext', 'Classical.choice', 'Quot.sound'],
    verified_b: [],
  })

  // Explicitly permitted megatheorem axiom is accepted only when listed; unlisted axioms still fail closed.
  const withMega = `'verified_a' depends on axioms: [propext, PaperLib.BigThm]\n'verified_b' does not depend on any axioms`
  expect(() => auditHandoffAxioms(withMega, req)).toThrow(/forbidden or undeclared/i)
  expect(auditHandoffAxioms(withMega, req, {permittedAxioms: ['PaperLib.BigThm']})).toEqual({
    verified_a: ['propext', 'PaperLib.BigThm'],
    verified_b: [],
  })
  // Even if caller tries to permit sorryAx, auditHandoffAxioms refuses fail-closed!
  expect(() => auditHandoffAxioms(ok, req, {permittedAxioms: ['sorryAx']})).toThrow(/forbidden/i)

  for (const bad of [
    '',
    `'verified_a' depends on axioms: [propext]`,
    `'verified_a' depends on axioms: [propext, sorryAx]\n'verified_b' does not depend on any axioms`,
    `'verified_a' depends on axioms: [Evil.propext]\n'verified_b' does not depend on any axioms`,
    `'verified_a' depends on axioms: [Lean.ofReduceBool]\n'verified_b' does not depend on any axioms`,
    `Verifier.lean:1:0: warning: declaration uses 'sorry'\n${ok}`,
    `Verifier.lean:1:0: warning: declaration uses \`sorry\`\n${ok}`,
    `${ok}\n'extra' does not depend on any axioms`,
  ]) {
    expect(() => auditHandoffAxioms(bad, req)).toThrow()
  }
})

test('verifyFactProof refuses empty/oversized/mismatched/invalid-option inputs before invoking Lean', async () => {
  const r = handshakeRule()
  const defs = 'def pairs : Nat → Nat\n  | 0 => 0\n  | n + 1 => pairs n + n'

  const empty = await verifyFactProof('handshakes', r.machine, '   ', {defs})
  expect(empty).toMatchObject({kind: 'refused', reason: 'proof'})

  const mismatch = await verifyFactProof('handshakes', r.machine, 'import Spec\n', {
    defs,
    expectedSpecSha256: '0'.repeat(64),
  })
  expect(mismatch).toMatchObject({kind: 'refused', reason: 'spec-mismatch'})

  const compMismatch = await verifyFactProof('handshakes', r.machine, 'import Spec\n', {
    defs,
    expectedComparatorSha256: 'f'.repeat(64),
  })
  expect(compMismatch).toMatchObject({kind: 'refused', reason: 'spec-mismatch'})

  const badMs = await verifyFactProof('handshakes', r.machine, 'import Spec\n', {defs, leanMs: 0})
  expect(badMs).toMatchObject({kind: 'refused', reason: 'unsupported'})

  const badChecker = await verifyFactProof('handshakes', r.machine, 'import Spec\n', {
    defs,
    extraCheckers: [{name: '', binary: ''}],
  })
  expect(badChecker).toMatchObject({kind: 'refused', reason: 'unsupported'})
})

test('toLean embeds verified factsProof cleanly, supports new_file cache reset, and leanProject/shardedLeanProject emit PaperLib + lakefile.toml', () => {
  const r = handshakeRule()
  const eq = r.law('shakes equals pairs of people', ({people, shakes, pairs}) => shakes.eq(pairs(people)))
  expect(proveRule(r, [eq])).toMatchObject({proven: true, checked: true})

  const defs = 'def pairs : Nat → Nat\n  | 0 => 0\n  | n + 1 => pairs n + n'
  const proof = `import Spec
open Kern Cert

theorem handshakes_fact_0 : GdpHandoffSpec.handshakes_fact_0_prop := rfl
theorem handshakes_fact_1 : GdpHandoffSpec.handshakes_fact_1_prop := fun _ => rfl
theorem handshakes_fact_2 : GdpHandoffSpec.handshakes_fact_2_prop := by
  intro x
  induction x with
  | zero => rfl
  | succ n ih =>
    simp only [pairs]
    cases n with
    | zero => rfl
    | succ m =>
      have : 2 * (pairs (m + 1) + (m + 1)) = 2 * pairs (m + 1) + 2 * (m + 1) := by omega
      rw [this, ih]
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h1, h2]
      exact (Nat.mul_add_one (m + 1) (m + 1)).symm ▸ by
        have : (m + 1) * m + 2 * (m + 1) = (m + 1 + 1) * (m + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m + 1) m, Nat.mul_add, Nat.mul_one]
          omega
        exact this
`
  expect(stripHandoffImports(proof)).not.toContain('import Spec')
  const file = toLean([{id: 'handshakes', machine: r.machine, laws: [eq], lean: {defs, factsProof: proof}}])
  expect(file).toContain('namespace GdpHandoffSpec')
  expect(file).toContain('theorem handshakes_fact_2 : GdpHandoffSpec.handshakes_fact_2_prop')
  expect(file).toContain('have hplain := handshakes_fact_2; unfold GdpHandoffSpec.handshakes_fact_2_prop at hplain')
  expect(file).toContain('#print axioms handshakes_facts_hold')
  // Below threshold, cacheReset stays off by default.
  expect(file).not.toContain('elab "new_file"')

  // Opt-in `cacheReset: true` emits `import Lean`, `new_file` preamble, and section-wrapped resets.
  const cachedFile = toLean(
    [{id: 'handshakes', machine: r.machine, laws: [eq], lean: {defs, factsProof: proof}}],
    {cacheReset: true},
  )
  expect(cachedFile).toContain('import Lean')
  expect(cachedFile).toContain('gdp_new_file_handshakes')
  expect(cachedFile).toContain('section\nnew_file\n')
  expect(cachedFile).toContain('auxLemmasExt.setState')
  expect(cachedFile).toContain('Match.matcherExt')
  expect(cachedFile).toContain('gdpMatcherExt.setState')
  expect(cachedFile).toContain('gdpSparseCasesOnCacheExt.setState')
  expect(cachedFile).toContain('log := .unlogged')
  expect(NEW_FILE_CACHE_RESET_PREAMBLE).toContain('gdp_new_file_default')

  // `leanProject` supports externalLibs, megatheorems, comparator.json, and lakefile.toml.
  const bundle = emitFactObligation('handshakes', r.machine, {
    defs,
    externalLibs: [{name: 'PaperLib', git: 'https://github.com/google-deepmind/formal-papers', rev: 'main'}],
    megatheorems: [{name: 'PaperLib.DemoThm', library: 'PaperLib'}],
  })
  const proj = leanProject(file, {
    name: 'HandshakesProof',
    lakefileFormat: 'toml',
    externalLibs: [{name: 'PaperLib', git: 'https://github.com/google-deepmind/formal-papers', rev: 'main'}],
    megatheorems: [{name: 'PaperLib.DemoThm', library: 'PaperLib'}],
    comparator: bundle.comparatorConfig,
    challengeLean: bundle.challengeLean,
  })
  expect(proj['lakefile.toml']).toContain('[[require]]')
  expect(proj['lakefile.toml']).toContain('name = "PaperLib"')
  expect(proj['comparator.json']).toBeDefined()
  expect(proj['Challenge.lean']).toBe(bundle.challengeLean)
  expect(proj['assumptions.json']).toBeDefined()
  expect(JSON.parse(proj['assumptions.json']!).verdictAssumes).toContain('lean:megatheorem:PaperLib.DemoThm (library=PaperLib)')

  // Multi-target Lake sharding (`shardLeanItems` + `shardedLeanProject`)
  const capRule = (name: string) => {
    const m = rule(name)
      .params({cap: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({cap, c, s}) => ({s: when(s.plus(c).atMost(cap), s.plus(c), s)}))
    const l = m.law('bounded', ({s, cap}) => s.atMost(cap))
    return {id: name, machine: m.machine, laws: [l]}
  }
  const corpus = shardLeanItems(
    [capRule('billing_a'), capRule('billing_b'), capRule('quota_a')],
    {
      shardPrefix: 'Trees',
      maxItemsPerShard: 1,
      groupBySuite: item => item.id.split('_')[0]!,
      parallelJobs: 4,
      tstack: 400000,
      defaultLeanOptions: {autoImplicit: false, maxHeartbeats: 4000000},
      cacheReset: {threshold: 1, chunkSize: 1},
    },
  )
  expect(corpus.shards.map(s => s.name)).toEqual(['Trees_billing_0', 'Trees_billing_1', 'Trees_quota_0'])
  expect(corpus.umbrellaName).toBe('TreesAll')
  expect(corpus.umbrellaSource).toContain('import Trees_billing_0')
  expect(corpus.umbrellaSource).toContain('import Trees_quota_0')
  expect(corpus.project['lakefile.toml']).toContain('weakLeanArgs = ["-j4"]')
  expect(corpus.project['lakefile.toml']).toContain('weakLeanArgs = ["--tstack=400000"]')
  expect(corpus.project['lakefile.toml']).toContain('defaultTargets = ["s0_Trees_billing_0", "s1_Trees_billing_1", "s2_Trees_quota_0", "TreesAll"]')
  expect(corpus.project['lakefile.toml']).toContain('name = "GdpKernelLib"')
  expect(corpus.project['Trees_billing_0.lean']).toContain('gdp_new_file_billing_a')
  expect(corpus.project['Trees_quota_0.lean']).toContain('gdp_new_file_quota_a')
  const manifest = JSON.parse(corpus.project['shards.json']!)
  expect(manifest.totalShards).toBe(3)
  expect(manifest.totalTheorems).toBeGreaterThanOrEqual(3)

  // shardedLeanProject refuses colliding shard names
  expect(() => shardedLeanProject([{name: 'Kernel', source: ''}])).toThrow(/collides/)
})
