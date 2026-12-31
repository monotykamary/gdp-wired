// The conformance cases (core/conformance.ts) for Lean: each term and condition through the exporters' printer
// (lean-terms.ts), with the reference's value and truth, as `example`s Lean decides with its own evalE and evalC. The
// flag is the variable ?f, decided first, as Progress.lean's inlining reads it. Usage:
//   bun conformance.ts [cases] > Conformance.lean && lean Conformance.lean
// With --nonterm, the nontermination certificates instead (core/conformance.ts's recurCases: found, tampered, forged),
// each as `checkRecur loop recur = b` with b kernel.ts's checkRecur's answer, for NonTerm.lean's checkRecur to compute:
//   bun conformance.ts --nonterm [loops] > NonTermConformance.lean && lean NonTermConformance.lean
// With --kind, the k-induction certificates (core/conformance.ts's kindCases: found, and the tampered twins Lean's
// KInd states), each machine through emit.ts's smachineToLean with its KInd and `checkKInd … = b`, b kernel.ts's answer:
//   bun conformance.ts --kind [machines] > KindConformance.lean && lean KindConformance.lean
// With --rationals, the rational cases (core/conformance.ts's randomQCase): values, proven goals' trees, their tampered
// twins and models, each with kernel.ts's answer, for Rationals.lean to compute:
//   bun conformance.ts --rationals [cases] > RatConformance.lean && lean RatConformance.lean
// With --dag, the DAG / lemma-indexed refutation certificates (diamond, pebbling, column/cell/nonlinear, random CDCL,
// plus tampered twins), each as `dag_sound` / `checkDagGoal ... = b := by decide +kernel`, for DagCert.lean to compute:
//   bun conformance.ts --dag [cases] > DagConformance.lean && lean DagConformance.lean
import {CELLS, INIT, VARS, fairAnswer, fairCases, sumAnswer, sumCases, qgoals, qreference, qtampered, randomCase, randomQCase, recurCases, recurCasesCases, reference, reseed, ringCase, kindAnswer, kindCases} from '../core/conformance.ts'
import type {C, E} from '../core/machine.ts'
import {seeded} from '../core/machine.ts'
import type {Measure, Termination} from '../core/data.ts'
import {kInductionStart, kInductionSteps, livenessParts, sumMachine} from '../kernel/kernel.ts'
import type {Goal, Loop, QGoal, Recur} from '../kernel/kernel.ts'
import {canon, checkQTree, checkRecur} from '../kernel/kernel.ts'
import {type DagCert, type DagCertNode, checkDagGoal, treeToDagCert} from '../kernel/dag-cert.ts'
import {growCdclDag} from '../kernel/cdcl.ts'
import {clock, grow} from '../kernel/prove.ts'
import {growQ} from '../kernel/qprove.ts'
import {type Rat, q} from '../core/q.ts'
import {type Lin, k} from '../core/solver.ts'
import {type LeafTamper, qCondLean, qTermLean, qTreeLean, ratLean} from './qlean.ts'
import {cmachineToLean, countedToLean, dagGoalToLean, encodeCounted, encodeDagCert, toLean, recurCasesLean, recurLean, seedStepProof, smachineToLean} from './emit.ts'
import {lemmaCutFixture} from './lemma-cases.ts'
import {checkCounted, checkCountedLaws, lemmaPath, type LemmaCut} from '../kernel/kernel.ts'
import {countedProof, toyCounted} from './count-examples.ts'
import {leanTerms} from './lean-terms.ts'

// The same concrete conditional certificates used by kernel/lemma-cut.test.ts, through the production printer.
if (process.argv.includes('--lemma-cuts')) {
  const f = lemmaCutFixture(), g = {...f.goal, counts: []}
  const cert = {insts: [], tree: f.tree, lemmas: [f.entry]}
  if (!checkCounted(g, cert)) throw new Error('conditional fixture does not check')
  const out = [countedToLean('conditional', g, cert), countedToLean('legacy', g, {insts: [], tree: f.legacy})]
  const enc = encodeCounted('conditional_cases', f.goal, cert, ['a', 'b', 'c'], [])
  out.push(`def conditional_cases_goal : CGoal := ⟨${enc.hyps}, []⟩`)
  const mutants: {name: string, lemmas: LemmaCut[]}[] = [
    {name: 'opposite condition', lemmas: [{...f.entry, when: [f.flip(f.c)]}]},
    {name: 'non-refuting proof', lemmas: [{...f.entry, tree: {leaf: []}}]},
    {name: 'different slice', lemmas: [{...f.entry, slice: [0, 3]}]},
    {name: 'out-of-range slice', lemmas: [{...f.entry, slice: [0, 40]}]},
  ]
  for (const c of mutants) {
    const expected = checkCounted(g, {...cert, lemmas: c.lemmas})
    if (expected) throw new Error(`mutant accepted: ${c.name}`)
    out.push(`-- ${c.name}: TypeScript ${expected}\nexample : checkCounted conditional_cases_goal [] ${enc.tab} (${enc.tree}) ${enc.lemmaList(c.lemmas)} = ${expected} := by decide +kernel`)
  }
  // Repeated atoms remain separate input rows, exactly as Lean's list path does.
  const duplicatePath = new Map([[canon(f.a), {lin: f.a, holds: false}], [canon(f.c), {lin: f.c, holds: true}], ['@0', {lin: f.c, holds: true}]])
  const duplicate = {...f.entry, when: [f.c, f.c], tree: f.leaf({...f.goal, hyps: f.hyps.slice(0, 2)}, duplicatePath, [f.ab, f.b, f.flip(f.a)])}
  const duplicateCert = {...cert, lemmas: [duplicate]}
  if (!checkCounted(g, duplicateCert)) throw new Error('duplicate-condition certificate')
  out.push(countedToLean('duplicate_conditions', g, duplicateCert))
  const unconditional = {...f.entry, when: [], tree: f.leaf({...f.goal, hyps: f.hyps.slice(0, 2)}, new Map([[canon(f.a), {lin: f.a, holds: false}]]), [f.ab, f.b, f.flip(f.a)])}
  const rootCert = {insts: [], lemmas: [unconditional], tree: f.leaf(f.goal, lemmaPath([unconditional], new Map()), [f.a, f.flip(f.a)])}
  if (!checkCounted(g, rootCert)) throw new Error('unconditional certificate')
  out.push(countedToLean('unconditional_cut', g, rootCert))
  // Exercise CCert and CEntry export, including the actual machine freshness guards with nonempty lemmas.
  const toy = toyCounted(), original = countedProof(toy.m, toy.laws, toy.instances, toy.certs)
  const inactive: LemmaCut = {when: [k(1)], cut: {}, slice: [], tree: {leaf: [{kind: 'input', index: 0}]}}
  const certs = Object.fromEntries(Object.entries(original).map(([name, c]) => [name, {...c, lemmas: [inactive]}]))
  if (!checkCountedLaws(toy.m, toy.laws, {instances: toy.instances, certs})) throw new Error('machine lemma certificate')
  if (process.argv.includes('--public')) {
    console.log(toLean([
      {id: 'public_conditional', countedGoal: g, certificate: cert},
      {id: 'public_counted_machine', countedMachine: toy.m, laws: toy.laws, proof: {instances: toy.instances, certs}},
    ], {native: false}))
    process.exit(0)
  }
  const tampers = ['size', '?chosen', 'a#'].map(wit => ({what: `captured witness ${wit}`, certs: Object.fromEntries(Object.entries(certs).map(([name, c]) => [name, {...c, insts: c.insts.map((i, j) => j === 0 ? {...i, wit} : i)}]))}))
  for (const t of tampers) if (checkCountedLaws(toy.m, toy.laws, {instances: toy.instances, certs: t.certs})) throw new Error(t.what)
  out.push(cmachineToLean('machine_cuts', toy.m, toy.laws, {instances: toy.instances, certs}, tampers))
  const above = {...cert, tree: f.tree.yes}
  const aboveEnc = encodeCounted('above', f.goal, above, ['a', 'b', 'c'], [])
  const expectedAbove = checkCounted(g, above)
  if (expectedAbove) throw new Error('cut accepted above its condition')
  out.push(`-- cut cited above its decision: TypeScript ${expectedAbove}\nexample : checkCounted conditional_cases_goal [] ${aboveEnc.tab} (${aboveEnc.tree}) ${aboveEnc.lemmas} = ${expectedAbove} := by decide +kernel`)
  console.log(`import QAlpha\nopen Kern Cert\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n${out.join('\n\n')}`)
  process.exit(0)
}

reseed(Number(process.env.FUZZ_SEED ?? 4242))
if (process.argv.includes('--dag')) {
  const count0 = Number(process.argv.filter(a => !a.startsWith('--'))[2] ?? 12)
  const V = (name: string): E => ({op: 'var', name}), K = (value: number): E => ({op: 'const', value})
  const le = (a: E, b: E): C => ({op: '<=', a, b}), or = (...xs: C[]): C => ({op: 'or', xs})
  const diamond = (stages: number): Goal => {
    const hyps: C[] = [or(le(V('a0'), K(0)), le(V('b0'), K(0)))]
    for (let i = 0; i < stages; i++) {
      hyps.push(or(le(K(1), V(`a${i}`)), le(V(`a${i + 1}`), K(0)), le(V(`b${i + 1}`), K(0))))
      hyps.push(or(le(K(1), V(`b${i}`)), le(V(`a${i + 1}`), K(0)), le(V(`b${i + 1}`), K(0))))
    }
    hyps.push(le(K(1), V(`a${stages}`)), le(K(1), V(`b${stages}`)))
    return {name: `diamond_${stages}`, hyps}
  }
  const pebbling = (stages: number): Goal => {
    const hyps: C[] = [or(le(V('la0'), K(0)), le(V('lb0'), K(0))), or(le(V('ra0'), K(0)), le(V('rb0'), K(0)))]
    for (let i = 0; i < stages; i++) {
      for (const p of [V(`la${i}`), V(`lb${i}`)]) for (const q0 of [V(`ra${i}`), V(`rb${i}`)]) {
        hyps.push(or(le(K(1), p), le(K(1), q0), le(V(`la${i + 1}`), K(0)), le(V(`lb${i + 1}`), K(0))))
        hyps.push(or(le(K(1), p), le(K(1), q0), le(V(`ra${i + 1}`), K(0)), le(V(`rb${i + 1}`), K(0))))
      }
    }
    hyps.push(le(K(1), V(`la${stages}`)), le(K(1), V(`lb${stages}`)))
    return {name: `pebbling_${stages}`, hyps}
  }
  const dagTampers = (dag: DagCert): {what: string, dag: DagCert}[] => {
    const out: {what: string, dag: DagCert}[] = []
    const lastResIdx = dag.nodes.findLastIndex(n => n.kind === 'res')
    if (lastResIdx >= 0) {
      const r = dag.nodes[lastResIdx] as Extract<DagCertNode, {kind: 'res'}>
      const oob = structuredClone(dag); oob.nodes[lastResIdx] = {...r, yes: dag.nodes.length + 5}; out.push({what: 'out-of-bounds parent', dag: oob})
      const cyc = structuredClone(dag); cyc.nodes[lastResIdx] = {...r, yes: lastResIdx}; out.push({what: 'self-reference cycle', dag: cyc})
      const swap = structuredClone(dag); swap.nodes[lastResIdx] = {...r, yes: r.no, no: r.yes}; out.push({what: 'swapped yes/no parents', dag: swap})
      const constPiv = structuredClone(dag); constPiv.nodes[lastResIdx] = {...r, pivot: {1: 0}}; out.push({what: 'constant pivot', dag: constPiv})
      const shiftPiv = structuredClone(dag); shiftPiv.nodes[lastResIdx] = {...r, pivot: {...r.pivot, 1: (r.pivot['1'] ?? 0) + 1}}; out.push({what: 'shifted pivot constant', dag: shiftPiv})
    }
    const leaf2Idx = dag.nodes.findIndex(n => n.kind === 'leaf' && n.leaf.length >= 2)
    if (leaf2Idx >= 0) {
      const d = structuredClone(dag)
      ;(d.nodes[leaf2Idx] as Extract<DagCertNode, {kind: 'leaf'}>).leaf.pop()
      out.push({what: 'leaf last step dropped', dag: d})
    }
    if (dag.nodes.length > 1) out.push({what: 'truncated before empty clause', dag: {nodes: dag.nodes.slice(0, -1)}})
    out.push({what: 'empty node list', dag: {nodes: []}})
    return out
  }
  const cases: {id: string, goal: Goal, dag: DagCert}[] = []
  for (const g of [diamond(3), pebbling(6), pebbling(18)]) {
    const res = growCdclDag(g, new Map(), {nodes: 0, until: clock() + 30_000}, {dagCert: 'always'})
    if (!('dagCert' in res) || !checkDagGoal(g, res.dagCert)) throw new Error(`${g.name}: failed to prove with DagCert`)
    cases.push({id: g.name, goal: g, dag: res.dagCert})
  }
  // Choice / cell / nonlinear cases via treeToDagCert
  const P = (a: E, b: E): E => ({op: 'prod', a, b}), S = (a: E, b: E): E => ({op: 'add', a, b})
  const extraGoals: Goal[] = [
    {name: 'dag_min_choice', hyps: [le({op: 'min', a: V('x'), b: V('y')}, V('z')), {op: 'not', x: le({op: 'min', a: V('x'), b: V('y')}, S(V('z'), K(1)))}]},
    {name: 'dag_cell_eq', hyps: [{op: '=', a: V('i'), b: V('j')}, {op: 'not', x: le({op: 'get', map: 'M', key: V('i')}, {op: 'get', map: 'M', key: V('j')})}]},
    {name: 'dag_cubes', hyps: [le(P(P(V('a'), V('a')), V('a')), P(P(V('b'), V('b')), V('b'))), {op: 'not', x: le(V('a'), V('b'))}]},
  ]
  for (const g of extraGoals) {
    const r = grow(g)
    if (!('tree' in r)) throw new Error(`${g.name}: stuck`)
    const dag = treeToDagCert(r.tree)
    if (!checkDagGoal(g, dag)) throw new Error(`${g.name}: treeToDagCert failed`)
    cases.push({id: g.name, goal: g, dag})
  }
  // Random CDCL DagCert cases
  const rand = seeded(Number(process.env.FUZZ_SEED ?? 4242))
  const rvars = ['x', 'y', 'z', 'w'] as const
  const rterm = (d: number): E => {
    const r = rand(d <= 0 ? 2 : 7)
    if (r === 0) return V(rvars[rand(4)]!)
    if (r === 1) return K(rand(4))
    if (r === 2) return {op: 'add', a: rterm(d - 1), b: rterm(d - 1)}
    if (r === 3) return {op: 'sub', a: rterm(d - 1), b: rterm(d - 1)}
    if (r === 4) return {op: 'min', a: rterm(d - 1), b: rterm(d - 1)}
    if (r === 5) return {op: 'max', a: rterm(d - 1), b: rterm(d - 1)}
    return {op: 'get', map: 'M', key: rterm(d - 1)}
  }
  const rcmp = (d: number): C => {
    const r = rand(6)
    if (r === 3) return {op: 'not', x: rcmp(d)}
    if (r >= 4 && d > 0) return {op: rand(2) ? 'and' : 'or', xs: [rcmp(d - 1), rcmp(d - 1)]}
    return {op: (['<', '<=', '='] as const)[rand(3)]!, a: rterm(d), b: rterm(d)}
  }
  let added = 0
  for (let i = 0; i < count0 * 8 && added < count0; i++) {
    const g: Goal = {name: `dag_rand_${added}`, hyps: Array.from({length: 4 + rand(3)}, () => rcmp(rand(2)))}
    const res = growCdclDag(g, new Map(), {nodes: 0, until: clock() + 3_000}, {dagCert: 'always'})
    if ('dagCert' in res && checkDagGoal(g, res.dagCert)) {
      cases.push({id: g.name, goal: g, dag: res.dagCert})
      added++
    }
  }
  const out: string[] = [], theorems: string[] = [], tally: Record<string, number> = {}
  for (const c of cases) {
    const tampers = dagTampers(c.dag).filter(t => !checkDagGoal(c.goal, t.dag))
    tally['proven: true'] = (tally['proven: true'] ?? 0) + 1
    for (const t of tampers) tally[`${t.what}: false`] = (tally[`${t.what}: false`] ?? 0) + 1
    out.push(dagGoalToLean(c.id, c.goal, c.dag, tampers))
    theorems.push(c.id)
  }
  // Tautological resolvent on a satisfiable goal MUST compute to false.
  const satGoal: Goal = {name: 'dag_taut_sat', hyps: [le(V('x'), K(5))]}
  const tautDag: DagCert = {
    nodes: [
      {kind: 'leaf', lits: [{lin: {x: 1}, holds: true}, {lin: {y: 1}, holds: true}, {lin: {y: 1}, holds: false}], leaf: [{kind: 'input', index: 1}, {kind: 'input', index: 2}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}]},
      {kind: 'leaf', lits: [{lin: {x: 1}, holds: false}, {lin: {y: 1}, holds: false}, {lin: {y: 1}, holds: true}], leaf: [{kind: 'input', index: 1}, {kind: 'input', index: 2}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}]},
      {kind: 'res', yes: 0, no: 1, pivot: {x: 1}},
    ],
  }
  if (checkDagGoal(satGoal, tautDag)) throw new Error('tautology wrongly accepted')
  const tautEnc = encodeDagCert({name: 'dag_taut_sat', goal: satGoal, dag: tautDag})
  out.push(`-- TAMPERED: tautological resolvent on satisfiable goal\ndef dag_taut_sat_goal : Goal := ⟨${tautEnc.tab},\n  ${tautEnc.hyps}⟩\ndef dag_taut_sat_dag : DagCert := ${tautEnc.dag}\nexample : checkDagGoal dag_taut_sat_goal dag_taut_sat_dag = false := by decide +kernel`)
  tally['tautological resolvent: false'] = 1
  // Constant literal smuggled into leaf lits MUST compute to false.
  const constLitGoal: Goal = {name: 'dag_const_lit', hyps: [le(V('x'), K(0)), le(K(1), V('x'))]}
  const constLitDag: DagCert = {nodes: [{kind: 'leaf', lits: [{lin: {1: 1}, holds: true}], leaf: [{kind: 'input', index: 0}]}]}
  if (checkDagGoal(constLitGoal, constLitDag)) throw new Error('constant literal wrongly accepted')
  const constEnc = encodeDagCert({name: 'dag_const_lit', goal: constLitGoal, dag: constLitDag})
  out.push(`-- TAMPERED: constant literal smuggled into leaf lits\ndef dag_const_lit_goal : Goal := ⟨${constEnc.tab},\n  ${constEnc.hyps}⟩\ndef dag_const_lit_dag : DagCert := ${constEnc.dag}\nexample : checkDagGoal dag_const_lit_goal dag_const_lit_dag = false := by decide +kernel`)
  tally['constant literal: false'] = 1
  console.log(`import DagCert
open Kern Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ${cases.length} DagCert conformance cases (${Object.entries(tally).map(([w, n]) => `${w} ${n}`).join('; ')}):
each theorem uses DagCert.lean's dag_sound via decide +kernel, and every tampered twin computes to false. -/

${out.join('\n\n')}

${theorems.map(t => `#print axioms ${t}`).join('\n')}`)
  process.exit(0)
}
const nonterm = process.argv.includes('--nonterm'), rationals = process.argv.includes('--rationals'), kind = process.argv.includes('--kind')
// With --sums, the sums certificates (core/conformance.ts's sumCases: found, and their tampered twins), each twin as
// `checkSums twin covers && checkSMachine twin.plain proof = b`, b kernel.ts's answer; with --fair, the strong fairness
// certificates (fairCases), each twin's step laws checked against the found proof:
//   bun conformance.ts --sums [cases] > SumConformance.lean && lean SumConformance.lean
//   bun conformance.ts --fair [cases] > FairConformance.lean && lean FairConformance.lean
if (process.argv.includes('--sums') || process.argv.includes('--fair')) {
  const sums = process.argv.includes('--sums'), count0 = Number(process.argv.filter(a => !a.startsWith('--'))[2] ?? 8), out: string[] = [], tally: Record<string, number> = {}
  const note = (what: string, b: boolean) => { tally[`${what}: ${b}`] = (tally[`${what}: ${b}`] ?? 0) + 1 }
  if (sums) sumCases(count0).forEach((c, i) => {
    const plain = sumMachine(c.m).machine
    seedStepProof(plain, c.laws, [], {proven: true, checked: true, nodes: 0, leaves: 0, proof: {laws: c.proof, instances: {}, trees: {}}})
    const sumTampers = c.tampers.map(t => ({...t, expect: sumAnswer(t.m, c.laws, c.proof, t.covers, t.coverLaws)}))
    note('found', sumAnswer(c.m, c.laws, c.proof)); for (const t of sumTampers) note(t.what, t.expect)
    out.push(smachineToLean(`sum${i}`, c.m, c.laws, {sumTampers, coverTrees: c.proof.trees, noFacts: true}))
  })
  else fairCases(count0).forEach((c, i) => {
    const {stay, cover, helps} = livenessParts(c.m, c.l)
    seedStepProof(c.m, c.laws, [stay, cover, ...helps], {proven: true, checked: true, nodes: 0, leaves: 0, proof: c.proof!})
    const liveTampers = c.tampers.map(t => ({...t, expect: fairAnswer(c.m, c.laws, t.l, c.proof)}))
    note('found', fairAnswer(c.m, c.laws, c.l, c.proof)); for (const t of liveTampers) note(t.what, t.expect)
    out.push(smachineToLean(`fair${i}`, c.m, c.laws, {liveness: [c.l], liveTampers, noFacts: true}))
  })
  console.log(`import ${sums ? 'Sums' : 'Live'}
open Kern Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ${count0} ${sums ? 'machines with sums over a map\'s keys from core/conformance.ts\'s sumCases' : 'liveness claims under strong fairness from core/conformance.ts\'s fairCases'} (${Object.entries(tally).map(([w, n]) => `${w} ${n}`).join('; ')}):
the found certificates check, and Lean computes kernel.ts's answer on each tampered twin. -/

${out.join('\n\n')}`)
  process.exit(0)
}
if (kind) {
  const count0 = Number(process.argv.filter(a => !a.startsWith('--'))[2] ?? 12), out: string[] = [], tally: Record<string, number> = {}
  kindCases(count0).forEach((c, i) => {
    const found = kindAnswer(c, c)
    seedStepProof(c.m, c.laws, kInductionSteps(c.m, c.kl), {proven: true, checked: true, nodes: 0, leaves: 0, proof: c.proof})
    const tampers = c.tampers.flatMap(t => (t.lean ? [{what: t.what, ...t.lean, expect: kindAnswer(c, t)}] : []))
    for (const t of [{what: 'found', expect: found}, ...tampers]) tally[`${t.what.replace(/\d+/g, 'k')}: ${t.expect}`] = (tally[`${t.what.replace(/\d+/g, 'k')}: ${t.expect}`] ?? 0) + 1
    if (!found) throw new Error(`${c.m.name}: kernel.ts refuses the certificate found`)
    out.push(smachineToLean(`kind${i}`, c.m, c.laws, {kind: {kl: c.kl, start: {goal: c.start, tree: c.proof.trees[c.start.name]!, inst: {}}, tampers}, noFacts: true}))
    // A twin kernel.ts accepts (the law read stricter, still true) goes to Lean as a certificate of its own: its goals
    // built from its law, the trees the same.
    c.tampers.forEach((t, j) => {
      if (t.lean || !kindAnswer(c, t) || t.kl.k !== c.kl.k) return
      seedStepProof(c.m, c.laws, kInductionSteps(c.m, t.kl), {proven: true, checked: true, nodes: 0, leaves: 0, proof: t.proof})
      const start = kInductionStart(c.m, t.kl, {})
      out.push(`-- ${t.what}: accepted by kernel.ts\n${smachineToLean(`kind${i}t${j}`, c.m, c.laws, {kind: {kl: t.kl, start: {goal: start, tree: t.proof.trees[start.name]!, inst: {}}}, noFacts: true})}`)
      tally[`${t.what.replace(/\d+/g, 'k')}: true`] = (tally[`${t.what.replace(/\d+/g, 'k')}: true`] ?? 0) + 1
    })
  })
  console.log(`import KInd
open Kern Cert

/-! ${count0} machines with k-inductive laws from core/conformance.ts's kindCases (${Object.entries(tally).map(([w, n]) => `${w} ${n}`).join('; ')}):
each certificate's check, KInd.lean's checkKInd, computes kernel.ts's answer. -/

${out.join('\n\n')}`)
  process.exit(0)
}
if (rationals) {
  // Rationals: each case's term and condition through Q.evalE and Q.evalC; each proven goal's tree (kernel.ts's answer
  // true), its tampered twins (the kernel's answer false), and its leaves written wrong for Lean alone (a claimed row's
  // coefficient sign flipped, a claimed row not among the leaf's, a row claimed strict that isn't), each computed to
  // false; and each model the search found, every hypothesis true at it in Lean too.
  const ix = (x: string) => VARS.indexOf(x as typeof VARS[number])
  const envOf = (at: Record<string, Rat>) => `(fun i => [${VARS.map(x => ratLean(at[x] ?? q(0))).join(', ')}].getD i 0)`
  const hypsOf = (g: QGoal) => `[${g.hyps.map(h => qCondLean(h, ix)).join(', ')}]`
  const key = (lin: Lin) => canon(Object.fromEntries(Object.entries(lin).filter(([, c]) => c !== 0)))
  const inLeaf = (r: {lin: Lin}, leaf: {lin: Lin}[]) => leaf.some(l => key(l.lin) === key(r.lin))
  const tampers: [string, LeafTamper][] = [
    ['a claimed row with a coefficient sign flipped', (rows, leaf) => {
      for (const [i, r] of rows.entries()) {
        const x = Object.keys(r.lin).find(n => n !== '1' && r.lin[n] !== 0)
        if (!x) continue
        const t = {lin: {...r.lin, [x]: -r.lin[x]!}, strict: r.strict}
        if (!inLeaf(t, leaf)) return rows.map((s, j) => (j === i ? t : s))
      }
      return undefined
    }],
    ['a claimed row not among the leaf\'s', (rows, leaf) => {
      const t = {lin: {...rows[0]!.lin, 1: (rows[0]!.lin['1'] ?? 0) + 1}, strict: rows[0]!.strict}
      return inLeaf(t, leaf) ? undefined : [t, ...rows.slice(1)]
    }],
    ['a row claimed strict that is not', (rows, leaf) => {
      const i = rows.findIndex(r => !r.strict && !leaf.some(l => l.strict && key(l.lin) === key(r.lin)))
      return i < 0 ? undefined : rows.map((s, j) => (j === i ? {...s, strict: true} : s))
    }],
  ]
  const out: string[] = [], tally: Record<string, number> = {}
  const count = (w: string) => { tally[w] = (tally[w] ?? 0) + 1 }
  const count0 = Number(process.argv.filter(a => !a.startsWith('--'))[2] ?? 60)
  for (let i = 0; i < count0; i++) {
    const k = randomQCase(1 + (i % 3)), ref = qreference(k), env = envOf(k.env)
    out.push(`example : Q.evalE ${env} (${qTermLean(k.t, ix)}) = ${ratLean(ref.value)} := by decide +kernel`)
    out.push(`example : Q.evalC ${env} (${qCondLean(k.c, ix)}) = ${ref.holds} := by decide +kernel`)
    count('values')
    const goals = qgoals(k)
    for (const g of goals.proven) {
      const r = growQ(g)
      if (!('tree' in r)) throw new Error(`case ${i}: ${g.name} not proven`)
      out.push(`example : Q.checkGoal ${hypsOf(g)} ${qTreeLean(g, r.tree, ix)} = ${checkQTree(g, r.tree)} := by decide +kernel`)
      count(`proven: ${checkQTree(g, r.tree)}`)
      for (const t of qtampered(r.tree)) {
        out.push(`-- ${t.what}\nexample : Q.checkGoal ${hypsOf(g)} ${qTreeLean(g, t.tree, ix)} = ${checkQTree(g, t.tree)} := by decide +kernel`)
        count(`${t.what}: ${checkQTree(g, t.tree)}`)
      }
      for (const [what, f] of tampers) {
        let applied = false
        const text = qTreeLean(g, r.tree, ix, new Map(), (rows, leaf) => { const t = f(rows, leaf); if (t) applied = true; return t })
        if (!applied) continue
        out.push(`-- ${what}\nexample : Q.checkGoal ${hypsOf(g)} ${text} = false := by decide +kernel`)
        count(`${what}: false`)
      }
    }
    for (const g of goals.models) {
      const r = growQ(g)
      if ('tree' in r || !r.rational) throw new Error(`case ${i}: ${g.name} has no model`)
      out.push(`example : ${hypsOf(g)}.all (Q.evalC ${envOf(r.rational)}) = true := by decide +kernel`)
      count('models')
    }
  }
  console.log(`import Rationals
open Cert Kern

/-! ${out.length} rational conformance cases from core/conformance.ts (${Object.entries(tally).map(([w, n]) => `${w} ${n}`).join('; ')}):
Rationals.lean's evalE, evalC and checkGoal compute kernel.ts's answers. -/

${out.join('\n')}`)
  process.exit(0)
}
// With --rings, the rings of functions core/data.ts takes by well-founded recursion (core/conformance.ts's ringCase), each
// as one `mutual` block with `termination_by` the measures it found (Data.lean's Lx where they have several
// components), for Lean to check the decrease of every call again:
//   bun conformance.ts --rings [cases] > RingConformance.lean && lean RingConformance.lean
if (process.argv.includes('--rings')) {
  const n = Number(process.argv.filter(a => !a.startsWith('--'))[2] ?? 24), out: string[] = [], tally: Record<string, number> = {}
  const comp = (ps: string[], c: Measure['comps'][number]) => {
    const pos = [...c.coef.flatMap((k, i) => (k > 0 ? [`${k} * ${ps[i]}`] : [])), ...(c.c > 0 ? [String(c.c)] : [])], neg = [...c.coef.flatMap((k, i) => (k < 0 ? [`${-k} * ${ps[i]}`] : [])), ...(c.c < 0 ? [String(-c.c)] : [])]
    const sum = (ts: string[]) => (ts.length ? ts.join(' + ') : '0')
    return neg.length ? `(${sum(pos)} - (${sum(neg)}))` : `(${sum(pos)})`
  }
  for (let i = 0; i < n; i++) {
    const r = ringCase()
    let ts: (Termination | undefined)[]
    try { ts = r.fns.map(f => (void f.fn.ring, f.fn.termination)) } catch { tally[`${r.family}: refused`] = (tally[`${r.family}: refused`] ?? 0) + 1; continue }
    if (!ts.every(t => t)) { tally[`${r.family}: structural`] = (tally[`${r.family}: structural`] ?? 0) + 1; continue }
    const mOf = (j: number) => { const f = r.fns[j]!.fn, m = ts[j]!.measure, ps = f.params.map(q => q.name); return m.comps.length === 1 ? comp(ps, m.comps[0]!) : `Lx.mk [${m.comps.map(c => comp(ps, c)).join(', ')}]` }
    out.push(`-- ${r.name}: ${ts.map(t => t!.text).join('; ')}\nnamespace ${r.name}\n${r.lean(mOf(0), mOf(1))}\nend ${r.name}`)
    tally[`${r.family}: taken`] = (tally[`${r.family}: taken`] ?? 0) + 1
  }
  console.log(`import Data
open Kern
set_option linter.unusedSimpArgs false

/-! ${out.length} rings of functions core/data.ts took by well-founded recursion (core/conformance.ts's ringCase; ${Object.entries(tally).map(([w, k]) => `${w} ${k}`).join('; ')}): Lean checks each call's decrease again under the measures found. -/

${out.join('\n\n')}`)
  process.exit(0)
}
const count = Number(process.argv.filter(a => !a.startsWith('--'))[2] ?? (nonterm ? 40 : 400))
if (nonterm) {
  const out: string[] = [], tally: Record<string, number> = {}
  const found = new Map<Loop, Recur>()
  const all = recurCases(count)
  all.forEach((k, i) => {
    if (k.what === 'found') found.set(k.loop, k.recur)
    let ts = false
    try { ts = checkRecur(k.loop, k.recur) } catch { ts = false }
    const {loop, recur} = recurLean(`case ${i}`, k.loop, found.get(k.loop) ?? k.recur)
    out.push(`-- ${k.loop.name}: ${k.what}\nexample : checkRecur ${loop} ${recur(k.recur)} = ${ts} := by decide +kernel`)
    tally[`${k.what}: ${ts}`] = (tally[`${k.what}: ${ts}`] ?? 0) + 1
  })
  // (the same certificates closed by cases, and their tampered twins: NonTerm.lean's checkRecurCases)
  recurCasesCases(all).forEach((k, i) => {
    let ts = false
    try { ts = checkRecur(k.loop, k.cases) } catch { ts = false }
    const {loop, recur} = recurCasesLean(`cases ${i}`, k.loop)
    out.push(`-- ${k.loop.name}: ${k.what}\nexample : checkRecurCases ${loop} ${recur(k.cases)} = ${ts} := by decide +kernel`)
    tally[`${k.what}: ${ts}`] = (tally[`${k.what}: ${ts}`] ?? 0) + 1
  })
  console.log(`import NonTerm
open Kern

/-! ${out.length} nontermination certificates from core/conformance.ts's recurCases (${Object.entries(tally).map(([w, n]) => `${w} ${n}`).join('; ')}): NonTerm.lean's checkRecur
computes kernel.ts's answer on each. -/

${out.join('\n\n')}`)
  process.exit(0)
}
const vars = [...VARS, '?f'], maps = ['M']
const {e, c} = leanTerms(vars, maps, 'conformance')
const lines: string[] = []
for (let i = 0; i < count; i++) {
  const k = randomCase(1 + (i % 3))
  const ref = reference(k)
  const fv = ref.flag ? 1 : 0
  const env = `(fun i => [${[...VARS.map(v => k.input[v]!), fv].join(', ')}].getD i 0)`
  const cells = `(fun m key => if m = 0 then [${k.cells.join(', ')}].getD key ${INIT} else 0)`
  lines.push(`example : evalE ${env} ${cells} (${e(k.t)}) = ${ref.value} := by decide`)
  lines.push(`example : evalC ${env} ${cells} (${c(k.c)}) = ${ref.holds} := by decide`)
  lines.push(`example : evalC ${env} ${cells} (${c(k.f)}) = ${ref.flag} := by decide`)
}
void CELLS
console.log(`import Kernel
open Kern

/-! ${count} conformance cases from core/conformance.ts: Lean's evalE and evalC give the TypeScript reference's values. -/

${lines.join('\n')}`)
