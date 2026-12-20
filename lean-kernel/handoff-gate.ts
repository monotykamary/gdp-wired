// Real Lean 4.37.1 + leanchecker --fresh gate for statement-pinned Lean handoff.
// Run on supercomputer (where Lean 4.37.1 is installed) with pinned Node or Bun.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {divBy, fn, forall, nat, proveRule, rule} from '../core/dsl.ts'
import {leanProject, toLean} from './emit.ts'
import {emitFactObligation, specSha256, verifyFactProof} from './handoff.ts'
import {gate} from './axiom-audit.ts'

const defs = `def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => pairs n + n`

const pairs = fn(1, 'x => x * (x - 1) / 2', {
  lean: 'pairs',
  facts: f => ({
    'pairs 0 = 0': f(0).eq(0),
    'pairs (x + 1) = pairs x + x': forall(x => f(x.plus(1)).eq(f(x).plus(x))),
    '2 * pairs x = x * (x - 1)': forall(x => f(x).times(2).eq(x.mul(x.minus(1)))),
  }),
})

const handshakes = rule('handshakes')
  .inputs({})
  .state({people: 0, shakes: 0})
  .fns({pairs, half: divBy(2)})
  .step(({people, shakes}) => ({people: people.plus(1), shakes: shakes.plus(people)}))

const validProof = `import Spec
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
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub1]
      rw [hsub2] at ih
      have h2 : 2 * (pairs (m + 1) + (m + 1)) = 2 * pairs (m + 1) + 2 * (m + 1) := by omega
      rw [h2, ih]
      have hl : (m + 1) * m = m * m + m := by
        rw [Nat.add_mul, Nat.one_mul]
      have hr : (m + 1 + 1) * (m + 1) = m * m + 3 * m + 2 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
`

// 1. Valid nonlinear inductive proof passes Lean 4.37.1 + pp.fullNames axiom audit + leanchecker --fresh.
const bundle = emitFactObligation('handshakes', handshakes.machine, {defs})
const ok = await verifyFactProof('handshakes', handshakes.machine, validProof, {
  defs,
  expectedSpecSha256: specSha256(bundle),
})
assert.equal(ok.kind, 'lean-discharged', JSON.stringify(ok))
assert.equal(ok.verdict, 'discharged in Lean, not by the kernel')
assert.equal(ok.receipt.leanchecker, true)
assert.match(ok.receipt.oleanSha256, /^[a-f0-9]{64}$/)
assert.deepEqual(ok.receipt.dischargedFns, ['pairs'])

// 2. Adversarial: weakened theorem statement in Proof.lean is rejected by Verifier.lean.
const weakened = validProof.replace(
  'theorem handshakes_fact_2 : GdpHandoffSpec.handshakes_fact_2_prop := by',
  'theorem handshakes_fact_2 : True := trivial\n/-',
) + '\n-/'
const rWeak = await verifyFactProof('handshakes', handshakes.machine, weakened, {defs})
assert.equal(rWeak.kind, 'refused', JSON.stringify(rWeak))
assert.equal(rWeak.reason, 'proof', JSON.stringify(rWeak))

// 3. Adversarial: local shadowing of prop name cannot fool GdpHandoffSpec.* in Verifier.lean.
const shadowedProp = `import Spec
open Kern Cert
def handshakes_fact_0_prop : Prop := True
def handshakes_fact_1_prop : Prop := True
def handshakes_fact_2_prop : Prop := True
theorem handshakes_fact_0 : handshakes_fact_0_prop := trivial
theorem handshakes_fact_1 : handshakes_fact_1_prop := trivial
theorem handshakes_fact_2 : handshakes_fact_2_prop := trivial
`
const rShadow = await verifyFactProof('handshakes', handshakes.machine, shadowedProp, {defs})
assert.equal(rShadow.kind, 'refused', JSON.stringify(rShadow))
assert.equal(rShadow.reason, 'proof', JSON.stringify(rShadow))

// 4. Adversarial: custom axiom / shadowed `propext` inside namespace is rejected by pp.fullNames axiom audit.
const evilAxiom = `import Spec
open Kern Cert
namespace Evil
axiom propext : GdpHandoffSpec.handshakes_fact_2_prop
end Evil
theorem handshakes_fact_0 : GdpHandoffSpec.handshakes_fact_0_prop := rfl
theorem handshakes_fact_1 : GdpHandoffSpec.handshakes_fact_1_prop := fun _ => rfl
theorem handshakes_fact_2 : GdpHandoffSpec.handshakes_fact_2_prop := Evil.propext
`
const rAxiom = await verifyFactProof('handshakes', handshakes.machine, evilAxiom, {defs})
assert.equal(rAxiom.kind, 'refused', JSON.stringify(rAxiom))
assert.equal(rAxiom.reason, 'axioms', JSON.stringify(rAxiom))

// 5. Adversarial: `sorry` is rejected.
const withSorry = validProof.replace(/induction x[\s\S]*$/, 'sorry\n')
const rSorry = await verifyFactProof('handshakes', handshakes.machine, withSorry, {defs})
assert.equal(rSorry.kind, 'refused', JSON.stringify(rSorry))
assert.equal(rSorry.reason, 'proof', JSON.stringify(rSorry))

// 6. Multi-key pfacts (Sets.lean path) also passes verifyFactProof + leanchecker --fresh.
const sq = fn(1, (x: number) => x * x, {
  lean: 'sq',
  facts: f => ({
    'monotone': forall((a, b) => a.atMost(b).implies(f(a).atMost(f(b)))),
  }),
})
const monoRule = rule('mono').inputs({x: nat}).state({s: 0}).fns({sq}).step(({x, sq}) => ({s: sq(x)}))
const sqDefs = 'def sq (x : Nat) : Nat := x * x'
const monoProof = `import Spec
open Kern Cert

theorem mono_fact_0 : GdpHandoffSpec.mono_fact_0_prop := by
  intro a b
  by_cases h : a ≤ b
  · exact Or.inr (Nat.mul_le_mul h h)
  · exact Or.inl h
`
const monoOk = await verifyFactProof('mono', monoRule.machine, monoProof, {defs: sqDefs})
assert.equal(monoOk.kind, 'lean-discharged', JSON.stringify(monoOk))
assert.equal(monoOk.receipt.leanchecker, true)

// 7. End-to-end toLean + leanProject + lake build + axiom gate + lake env leanchecker --fresh Proofs!
const eqLaw = handshakes.law('shakes equals pairs of people', ({people, shakes, pairs}) => shakes.eq(pairs(people)))
const verdict = proveRule(handshakes, [eqLaw])
assert.equal(verdict.proven && verdict.checked, true)
const file = toLean([{id: 'handshakes', machine: handshakes.machine, laws: [eqLaw], lean: {defs, factsProof: validProof}}])
const project = leanProject(file)
const tmp = mkdtempSync(join(tmpdir(), 'gdp-handoff-e2e-'))
try {
  for (const [name, content] of Object.entries(project)) writeFileSync(join(tmp, name), content)
  const out = execFileSync('lake', ['build'], {cwd: tmp, encoding: 'utf8', maxBuffer: 8 * 1024 * 1024})
  const errors = gate(out, [project['Proofs.lean']!], false)
  assert.deepEqual(errors, [], `axiom gate errors: ${errors.join('; ')}`)
  execFileSync('lake', ['env', 'leanchecker', '--fresh', 'Proofs'], {cwd: tmp, encoding: 'utf8'})
} finally {
  rmSync(tmp, {recursive: true, force: true})
}

console.log(JSON.stringify({
  ok: true,
  singleKey: ok.receipt,
  multiKey: monoOk.receipt,
  adversarialRejected: ['weakened', 'shadowedProp', 'evilAxiom', 'sorry'],
  e2eToLeanLeanchecker: true,
}, null, 2))
