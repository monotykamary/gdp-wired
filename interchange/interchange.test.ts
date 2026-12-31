// The interchange format: certificates of each kind written and read back to the same objects, checked by the kernel
// through the standalone checker (in this process and as the bundled CLI in another), refused when tampered or outside
// the format, and their goals' trees checked by the second checker (python3) where it is installed.
import {expect, test} from 'bun:test'
import {mkdtempSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {type E, type Law, type Machine, atMost, get, ite, min, n, plus, x} from '../core/machine.ts'
import {type Fold, type Goal, type Loop, type QGoal, type Tree, canon, check, foldObligations, leafConstraints, loopObligations, termColumn} from '../kernel/kernel.ts'
import {type DagCert, type DagCertNode, checkDagGoal, treeToDagCert} from '../kernel/dag-cert.ts'
import {growCdclDag} from '../kernel/cdcl.ts'
import {type Lin, solve} from '../core/solver.ts'
import {clock, grow, proveLaws, proveStepLaws} from '../kernel/prove.ts'
import {growQ} from '../kernel/qprove.ts'
import {kindCases, recurRegressions, reseed} from '../core/conformance.ts'
import {q} from '../core/q.ts'
import {type Certificate, type Document, FormatError, decE, decLin, encE, encLin, fromInterchange, toInterchange} from './format.ts'
import {checkDocument, decidedBy, goalsOf} from './check.ts'

const cap: Machine = {name: 'cap', params: ['cap'], inputs: ['amt', 'k'], state: {used: n(0)}, maps: {M: 0},
  step: {state: {used: ite(atMost(plus(x('used'), x('amt')), x('cap')), plus(x('used'), x('amt')), x('used'))}, maps: {M: {key: x('k'), value: min(plus(get('M', x('k')), x('amt')), x('cap'))}}}}
const capLaws: Law[] = [{name: 'under', holds: atMost(x('used'), x('cap'))}, {name: 'cell', forall: 'j', holds: atMost(get('M', x('j')), x('cap'))}]
const budget: Machine = {name: 'budget', params: ['b', 'm'], inputs: ['c'], state: {s: n(0)}, step: {state: {s: ite({op: '<', a: x('s'), b: x('b')}, plus(x('s'), min(x('c'), x('m'))), x('s'))}}}
const trees = (goals: {name: string}[]) => Object.fromEntries(goals.map(g => { const o = grow(g as never); if (!('tree' in o)) throw new Error(`${g.name}: stuck`); return [g.name, o.tree] }))

function certificates(): Certificate[] {
  const env = process.env as Record<string, string | undefined>, was = env.GDP_CERT
  env.GDP_CERT = 'usual'
  const laws = proveLaws(cap, capLaws)
  const steps = proveStepLaws(cap, capLaws, [{name: 'used grows', then: atMost(x('used'), x("used'"))}])
  const twice = proveStepLaws(budget, [], [{name: 'two spend at most 2m', steps: 2, then: atMost(x("s'"), plus(x('s'), {op: 'mul', k: 2, a: x('m')}))}])
  // a tree that splits on a term column (min(a, b) ≤ 1 or not), each leaf's derivation found by the solver: the
  // document names the column by its term
  const cg: Goal = {name: 'a column', hyps: [atMost(n(1), min(x('a'), x('b'))), atMost(x('a'), n(0))]}
  const split: Lin = {[termColumn(min(x('a'), x('b')))]: 1, 1: -1}
  const leafAt = (holds: boolean): Tree => { const v = solve(leafConstraints(cg, new Map([[canon(split), {lin: split, holds}]]))); if (v.kind !== 'refuted') throw new Error('not refuted'); return {leaf: v.steps} }
  const colTree: Tree = {split, yes: leafAt(true), no: leafAt(false)}
  // (the cyclic certificate, made whatever the run's GDP_CERT: anything but usual)
  env.GDP_CERT = 'cyclic'
  const cyc = (proveLaws(cap, capLaws).proof as {cyclic?: import('../kernel/cyclic.ts').Cyclic} | undefined)?.cyclic
  if (was === undefined) delete env.GDP_CERT; else env.GDP_CERT = was
  const loop: Loop = {name: 'down', params: ['p'], inputs: [], state: {i: x('p')}, while: {op: '<', a: n(0), b: x('i')}, body: {i: {op: 'sub', a: x('i'), b: n(1)}}}
  const fold: Fold = {name: 'size', params: [], inputs: [], leaf: {s: n(1)}, node: {s: plus(plus(x('l_s'), x('r_s')), n(1))}}
  const foldLaws: Law[] = [{name: 'positive', holds: atMost(n(1), x('s'))}]
  reseed(7)
  const kc = kindCases(1)[0]!, rc = recurRegressions()[0]!
  const qg: QGoal = {name: 'q', hyps: [{op: '<=', a: {op: 'var', name: 'a'}, b: {op: 'const', q: q(1, 3)}}, {op: '<', a: {op: 'const', q: q(1, 2)}, b: {op: 'var', name: 'a'}}]}
  const qt = growQ(qg)
  if (!laws.proof || !steps.proof || !twice.proof || !cyc || !('tree' in qt)) throw new Error('a proof not made')
  return [
    {kind: 'laws', machine: cap, laws: capLaws, proof: {instances: laws.proof.instances, trees: laws.proof.trees}},
    {kind: 'stepLaws', machine: cap, laws: capLaws, stepLaws: [{name: 'used grows', then: atMost(x('used'), x("used'"))}], proof: steps.proof},
    {kind: 'stepLaws', machine: budget, laws: [], stepLaws: [{name: 'two spend at most 2m', steps: 2, then: atMost(x("s'"), plus(x('s'), {op: 'mul', k: 2, a: x('m')}))}], proof: twice.proof},
    {kind: 'cyclic', cyclic: cyc},
    {kind: 'loop', loop, laws: [], rank: x('i'), trees: trees(loopObligations(loop, [], x('i')))},
    {kind: 'fold', fold, laws: foldLaws, trees: trees(foldObligations(fold, foldLaws))},
    {kind: 'kInduction', machine: kc.m, laws: kc.laws, kInduction: kc.kl, proof: kc.proof},
    {kind: 'recur', loop: rc.loop, recur: rc.recur},
    {kind: 'qgoals', goals: [{goal: qg, tree: qt.tree}]},
    {kind: 'goals', goals: [{goal: cg, tree: colTree}]},
    {kind: 'goals', goals: [{goal: {name: 'g', hyps: [atMost(x('a'), n(2)), atMost(n(3), x('a'))]}, tree: trees([{name: 'g', hyps: [atMost(x('a'), n(2)), atMost(n(3), x('a'))]} as never]).g!}]},
  ]
}
const certs = certificates()
const docs = certs.map(c => JSON.parse(JSON.stringify(toInterchange(c))) as Document)

test('interchange 1.1 explicitly refuses tuple terms and tuple-keyed cells', () => {
  const tup: E = {op: 'tup', a: n(2), b: n(3)}, proj: E = {op: 'proj', k: 1, a: tup}
  for (const e of [tup, proj, get('M', tup), get('M', proj)]) {
    expect(() => encE(e)).toThrow(/tuple terms are not supported/)
    expect(() => decE(e)).toThrow(/tuple terms are not supported/)
  }
  expect(() => encLin({'M[⟨a:1|b:1⟩]': 1}, {terms: [], index: new Map()})).toThrow(/tuple-keyed cells are not supported/)
  expect(() => decLin([null, [1, {cell: 'M', key: [null, [1, '⟨a|b⟩']]}]], {read: []})).toThrow(/tuple-keyed cells are not supported/)
})

test('each certificate reads back to itself, and the kernel accepts it', () => {
  for (const [i, c] of certs.entries()) {
    expect(fromInterchange(docs[i])).toEqual(c)
    const r = checkDocument(docs[i])
    expect([c.kind, r.malformed, r.accepted]).toEqual([c.kind, undefined, true])
  }
})

test('tampered, a document is refused', () => {
  const t = (i: number, f: (d: Record<string, unknown>) => void) => { const d = JSON.parse(JSON.stringify(docs[i])) as Record<string, unknown>; f(d); return checkDocument(d).accepted }
  expect(t(0, d => { (d.laws as {holds: {b: unknown}}[])[0]!.holds.b = {op: 'const', value: 3} })).toBe(false) // a law changed
  expect(t(0, d => { (d.machine as {state: unknown[][]}).state[0]![1] = {op: 'const', value: 5} })).toBe(false) // the start changed
  expect(t(7, d => { (d.recur as {start: unknown[][]}).start = [['p', 0]] })).toBe(false) // a start whose stem ends outside the set
  const leaf = (x: unknown): {leaf: unknown[]} | undefined => (Array.isArray(x) ? x.map(leaf).find(Boolean) : x && typeof x === 'object' ? ('leaf' in x && Array.isArray((x as {leaf: unknown[]}).leaf) && (x as {leaf: unknown[]}).leaf.length > 1 ? x as {leaf: unknown[]} : Object.values(x).map(leaf).find(Boolean)) : undefined)
  for (const i of certs.keys()) expect([i, t(i, d => { leaf(d)?.leaf.pop() })]).toEqual([i, false]) // a derivation cut short
})

test('outside the format, a document is refused with where', () => {
  const bad = (f: (d: Record<string, unknown>) => void) => { const d = JSON.parse(JSON.stringify(docs[0])) as Record<string, unknown>; f(d); try { fromInterchange(d); return 'read' } catch (e) { return e instanceof FormatError ? 'refused' : 'threw' } }
  expect(bad(d => { d.version = '2.0' })).toBe('refused')
  expect(bad(d => { d.extra = 1 })).toBe('refused')
  expect(bad(d => { (d.machine as Record<string, unknown>).params = ['0'] })).toBe('refused') // a name a JavaScript object reorders
  expect(bad(d => { (d.machine as {state: unknown[]}).state.push(['used', {op: 'const', value: 0}]) })).toBe('refused') // a name twice
  expect(bad(d => { (d.machine as {state: unknown[][]}).state[0]![1] = {op: 'const', value: 0.5} })).toBe('refused') // not a natural
  expect(bad(d => { (d.machine as {state: unknown[][]}).state[0]![1] = {op: 'const', value: -1} })).toBe('refused')
  const withCols = docs.find(d => d.columns)!
  const noCols = JSON.parse(JSON.stringify(withCols)) as Record<string, unknown>
  delete noCols.columns
  expect(checkDocument(noCols).malformed).toContain('column')
})

test('another process (the bundled CLI, or the source) gives the same answers, and the second checker the same per goal', () => {
  const dir = mkdtempSync(join(tmpdir(), 'gdp-ix-'))
  const files = docs.map((d, i) => { const f = join(dir, `${i}.json`); writeFileSync(f, JSON.stringify(d)); return f })
  const r = Bun.spawnSync(['bun', join(import.meta.dir, 'cli.ts'), '--json', ...files], {stdout: 'pipe'})
  expect((JSON.parse(r.stdout.toString()) as {report: {accepted: boolean}}[]).map(o => o.report.accepted)).toEqual(docs.map(() => true))
  const py = Bun.which('python3')
  if (!py) return
  for (const [i, c] of certs.entries()) {
    const g = goalsOf(c)
    if (g.kind !== 'goals' || !g.goals.length) continue
    const f = join(dir, `g${i}.json`)
    writeFileSync(f, JSON.stringify(toInterchange(g)))
    const out = Bun.spawnSync([py, join(import.meta.dir, 'py', 'check.py'), '--json', f], {stdout: 'pipe'})
    expect((JSON.parse(out.stdout.toString()) as [string, boolean][]).map(p => p[1])).toEqual(g.goals.map(x => check(x.goal, x.tree)))
  }
})

test('1.1: a strong liveness keeps its fairness and levels (written at 1.1, accepted), its tampered levels refused, and a 1.0 document with them refused', async () => {
  const {fairCases, fairAnswer} = await import('../core/conformance.ts')
  reseed(11)
  for (const f of fairCases(3)) {
    const doc = toInterchange({kind: 'liveness', machine: f.m, laws: f.laws, liveness: f.l, proof: f.proof!})
    expect(doc.version).toBe('1.1')
    expect((doc.liveness as {fairness?: string}).fairness).toBe('strong')
    expect(checkDocument(JSON.parse(JSON.stringify(doc))).accepted).toBe(fairAnswer(f.m, f.laws, f.l, f.proof))
    for (const t of f.tampers) {
      const twin = toInterchange({kind: 'liveness', machine: f.m, laws: f.laws, liveness: t.l, proof: f.proof!})
      expect(checkDocument(JSON.parse(JSON.stringify(twin))).accepted, t.what).toBe(fairAnswer(f.m, f.laws, t.l, f.proof))
    }
    expect(checkDocument({...JSON.parse(JSON.stringify(doc)), version: '1.0'}).malformed).toContain('1.1')
  }
  // (every other document stays 1.0)
  expect(docs.every(d => d.version === '1.0')).toBe(true)
})

test('1.1: a measure part reading a fold function keeps its fold (written at 1.1), and a 1.0 document with one is refused', () => {
  const c: Certificate = {kind: 'termination', functions: ['size'], text: 'size(t) by sizeOf(t)', measures: [{comps: [{coef: [0], c: 1, fold: {fn: 'sizeOf', of: 0}}]}], obligations: []}
  const doc = JSON.parse(JSON.stringify(toInterchange(c))) as Document
  expect(doc.version).toBe('1.1')
  expect(fromInterchange(doc)).toEqual(c)
  expect(checkDocument(doc).malformed).toBeUndefined()
  expect(checkDocument({...doc, version: '1.0'}).malformed).toContain('1.1')
  const plain = JSON.parse(JSON.stringify(toInterchange({...c, measures: [{comps: [{coef: [1], c: 0}]}]}))) as Document
  expect(plain.version).toBe('1.0')
})

// A document whose names every object has (constructor, toString, valueOf, hasOwnProperty; __proto__ is no name of the
// format): the certificates the kernel accepted while it read a map's frame through the prototype (a map constructor
// before a step was the key itself), each of a false claim (s <= constructor[s + 1] after a step, every cell 0;
// constructor'[k] = k of a map no step writes), refused; a true one, its names all such, accepted and read back alike.
test('names every object has: false claims refused, true ones accepted', () => {
  const cell = {op: 'get', map: 'constructor', key: {op: 'add', a: {op: 'var', name: 's'}, b: {op: 'const', value: 1}}}
  const counter = {format: 'gdp-wired-interchange', version: '1.0', kind: 'laws', machine: {name: 'counter', params: [], inputs: [], state: [['s', {op: 'const', value: 0}]], maps: [['constructor', 0]],
    step: {state: [['s', {op: 'add', a: {op: 'var', name: 's'}, b: {op: 'const', value: 1}}]], maps: [['constructor', {key: {op: 'const', value: 0}, value: {op: 'const', value: 0}}]]}},
  laws: [{name: 'L', holds: {op: '<=', a: {op: 'var', name: 's'}, b: cell}}],
  proof: {instances: [['L', []]], trees: [['L @start', {leaf: [['input', 0]]}], ['L @step', {split: [2, [1, 's']], yes: {leaf: [['input', 0], ['input', 3], ['combine', 0, 1, 1, 1]]}, no: {leaf: [['input', 2]]}}]]}}
  const still = {format: 'gdp-wired-interchange', version: '1.0', kind: 'stepLaws', machine: {name: 'still', params: [], inputs: [], state: [['s', {op: 'const', value: 0}]], maps: [['constructor', 0]], step: {state: [['s', {op: 'var', name: 's'}]]}},
    laws: [], stepLaws: [{name: 'frame', then: {op: '=', a: {op: 'get', map: "constructor'", key: {op: 'var', name: 'k'}}, b: {op: 'var', name: 'k'}}, forall: 'k'}],
    proof: {laws: {instances: [], trees: []}, instances: [], perStep: [['frame', []]], trees: [['frame @step law', {leaf: [['input', 0]]}]]}}
  for (const doc of [counter, still]) { const r = checkDocument(doc); expect(r.malformed).toBeUndefined(); expect(r.accepted).toBe(false) }
  // cap's laws, its params, inputs and state named so: accepted, and its goals' trees (goalsOf) too.
  const names: Record<string, string> = {cap: 'constructor', amt: 'toString', k: 'valueOf', used: 'hasOwnProperty'}
    const proven = proveLaws(cap, capLaws)
  const doc = JSON.parse(JSON.stringify(toInterchange({kind: 'laws', machine: cap, laws: capLaws, proof: proven.proof!})), (key, val: unknown) => (typeof val === 'string' && Object.hasOwn(names, val) && key !== 'kind' ? names[val]! : val))
  const r = checkDocument(doc)
  expect(r.malformed).toBeUndefined()
  expect(r.accepted).toBe(true)
  expect(checkDocument(toInterchange(goalsOf(fromInterchange(doc)))).accepted).toBe(true)
})

test('1.2: dagGoals round-trips, enforces version gating, checks pebbling-18 + columns + nonlinear, and matches CLI and Python', () => {
  const V = (name: string): E => ({op: 'var', name}), K = (value: number): E => ({op: 'const', value})
  const le = (a: E, b: E): import('../core/machine.ts').C => ({op: '<=', a, b})
  const or = (...xs: import('../core/machine.ts').C[]): import('../core/machine.ts').C => ({op: 'or', xs})
  const P = (a: E, b: E): E => ({op: 'prod', a, b})

  const pebbling = (stages: number): Goal => {
    const hyps: import('../core/machine.ts').C[] = [or(le(V('la0'), K(0)), le(V('lb0'), K(0))), or(le(V('ra0'), K(0)), le(V('rb0'), K(0)))]
    for (let i = 0; i < stages; i++) for (const p of [V(`la${i}`), V(`lb${i}`)]) for (const q0 of [V(`ra${i}`), V(`rb${i}`)]) {
      hyps.push(or(le(K(1), p), le(K(1), q0), le(V(`la${i + 1}`), K(0)), le(V(`lb${i + 1}`), K(0))))
      hyps.push(or(le(K(1), p), le(K(1), q0), le(V(`ra${i + 1}`), K(0)), le(V(`rb${i + 1}`), K(0))))
    }
    hyps.push(le(K(1), V(`la${stages}`)), le(K(1), V(`lb${stages}`)))
    return {name: `pebbling-${stages}`, hyps}
  }

  const g18 = pebbling(18)
  const out18 = growCdclDag(g18, new Map(), {nodes: 0, until: clock() + 30_000}, {dagCert: 'always'})
  expect('dagCert' in out18).toBe(true)
  if (!('dagCert' in out18)) throw new Error('pebbling-18 not proved')

  // Column-bearing + nonlinear DagCerts
  const cg: Goal = {name: 'dag column', hyps: [atMost(n(1), min(x('a'), x('b'))), atMost(x('a'), n(0))]}
  const split: Lin = {[termColumn(min(x('a'), x('b')))]: 1, 1: -1}
  const leafAt = (holds: boolean): Tree => { const v = solve(leafConstraints(cg, new Map([[canon(split), {lin: split, holds}]]))); if (v.kind !== 'refuted') throw new Error('not refuted'); return {leaf: v.steps} }
  const colDag: DagCert = treeToDagCert({split, yes: leafAt(true), no: leafAt(false)})
  const cubesGoal: Goal = {name: 'dag cubes', hyps: [le(P(P(V('a'), V('a')), V('a')), P(P(V('b'), V('b')), V('b'))), {op: 'not', x: le(V('a'), V('b'))}]}
  const cubesTree = grow(cubesGoal)
  if (!('tree' in cubesTree)) throw new Error('cubes stuck')
  const cubesDag = treeToDagCert(cubesTree.tree)

  const cert18: Certificate = {kind: 'dagGoals', goals: [{goal: g18, dag: out18.dagCert}]}
  const certCol: Certificate = {kind: 'dagGoals', goals: [{goal: cg, dag: colDag}, {goal: cubesGoal, dag: cubesDag}]}
  const doc18 = JSON.parse(JSON.stringify(toInterchange(cert18, {producer: 'test'}))) as Document
  const docCol = JSON.parse(JSON.stringify(toInterchange(certCol))) as Document

  expect(doc18.version).toBe('1.2')
  expect(docCol.version).toBe('1.2')
  expect(docCol.columns?.length).toBeGreaterThan(0)
  expect(decidedBy.dagGoals).toBe('dag-cert.ts checkDagGoal')
  expect(fromInterchange(doc18)).toEqual(cert18)
  expect(fromInterchange(docCol)).toEqual(certCol)
  expect(goalsOf(cert18)).toEqual(cert18)

  const r18 = checkDocument(doc18), rCol = checkDocument(docCol)
  expect([r18.kind, r18.malformed, r18.accepted]).toEqual(['dagGoals', undefined, true])
  expect([rCol.kind, rCol.malformed, rCol.accepted]).toEqual(['dagGoals', undefined, true])

  // Version gating: 1.0 and 1.1 refuse dagGoals; 1.2 accepts 1.0/1.1 documents!
  expect(checkDocument({...doc18, version: '1.0'}).malformed).toContain('1.2')
  expect(checkDocument({...doc18, version: '1.1'}).malformed).toContain('1.2')
  expect(checkDocument({...docs[0]!, version: '1.2'}).accepted).toBe(true)

  // Missing columns refused
  const noCols = JSON.parse(JSON.stringify(docCol)) as Record<string, unknown>
  delete noCols.columns
  expect(checkDocument(noCols).malformed).toContain('column')

  // Extra field rejected by format / sameJson guard
  expect(checkDocument({...doc18, extra: 1}).malformed).toContain('extra')

  // Tampered twins of pebbling-18 (well-formed, accepted: false)
  const clone = (d: Document) => JSON.parse(JSON.stringify(d)) as {goals: {dag: {nodes: Record<string, unknown>[]}}[]} & Document
  const lastIdx = doc18.goals ? (doc18.goals as {dag: {nodes: unknown[]}}[])[0]!.dag.nodes.length - 1 : 0
  const tampers: [string, Document][] = [
    ['shifted pivot constant', (() => { const d = clone(doc18); const nd = d.goals[0]!.dag.nodes[lastIdx]!; (nd.pivot as (number | null)[])[0] = ((nd.pivot as (number | null)[])[0] ?? 0) + 1; return d })()],
    ['swapped yes/no parents', (() => { const d = clone(doc18); const nd = d.goals[0]!.dag.nodes[lastIdx]!; [nd.yes, nd.no] = [nd.no, nd.yes]; return d })()],
    ['self-reference cycle', (() => { const d = clone(doc18); const nd = d.goals[0]!.dag.nodes[lastIdx]!; nd.yes = lastIdx; return d })()],
    ['out-of-bounds parent', (() => { const d = clone(doc18); const nd = d.goals[0]!.dag.nodes[lastIdx]!; nd.yes = lastIdx + 10; return d })()],
    ['truncated nodes', (() => { const d = clone(doc18); d.goals[0]!.dag.nodes.pop(); return d })()],
    ['empty nodes', (() => { const d = clone(doc18); d.goals[0]!.dag.nodes = []; return d })()],
    ['dropped last leaf step', (() => { const d = clone(docCol); const nd = d.goals[0]!.dag.nodes.find(n0 => n0.kind === 'leaf' && (n0.leaf as unknown[]).length >= 2)!; (nd.leaf as unknown[]).pop(); return d })()],
  ]
  for (const [what, twin] of tampers) {
    const tr = checkDocument(twin)
    expect([what, tr.malformed, tr.accepted]).toEqual([what, undefined, false])
  }

  // CLI and Python check.py cross-checker parity on valid + tampered v1.2 documents
  const dir = mkdtempSync(join(tmpdir(), 'gdp-ix-dag-'))
  const allDocs: [string, Document, boolean][] = [
    ['pebbling18.json', doc18, true],
    ['col.json', docCol, true],
    ...tampers.map(([_w, d], i): [string, Document, boolean] => [`tamper${i}.json`, d, false]),
  ]
  const paths = allDocs.map(([name, d]) => { const f = join(dir, name); writeFileSync(f, JSON.stringify(d)); return f })
  const cli = Bun.spawnSync(['bun', join(import.meta.dir, 'cli.ts'), '--json', ...paths], {stdout: 'pipe'})
  expect(cli.exitCode).toBe(1)
  const cliReports = JSON.parse(cli.stdout.toString()) as {report: {accepted: boolean}}[]
  expect(cliReports.map(o => o.report.accepted)).toEqual(allDocs.map(x => x[2]))

  const py = Bun.which('python3')
  if (py) {
    for (let i = 0; i < allDocs.length; i++) {
      const out = Bun.spawnSync([py, join(import.meta.dir, 'py', 'check.py'), '--json', paths[i]!], {stdout: 'pipe'})
      expect(out.exitCode, allDocs[i]![0]).toBe(allDocs[i]![2] ? 0 : 1)
      const pairs = JSON.parse(out.stdout.toString()) as [string, boolean][]
      const parsedCert = fromInterchange(allDocs[i]![1]) as Extract<Certificate, {kind: 'dagGoals'}>
      expect(pairs.map(p => p[1]), allDocs[i]![0]).toEqual(parsedCert.goals.map(g => checkDagGoal(g.goal, g.dag)))
    }
  }
  void (0 as unknown as DagCertNode)
}, 60_000)

test('1.2: capture.ts preloaded captures checkDagGoal as a valid v1.2 dagGoals document with identity ok', () => {
  const dir = mkdtempSync(join(tmpdir(), 'gdp-ix-cap-dag-'))
  const script = join(dir, 'run.ts')
  writeFileSync(script, `
    import {checkDagGoal} from ${JSON.stringify(join(import.meta.dir, '..', 'kernel', 'dag-cert.ts'))}
    const g = {name: 'cap_dag', hyps: [{op: '<=', a: {op: 'var', name: 'x'}, b: {op: 'const', value: 0}}, {op: '<=', a: {op: 'const', value: 1}, b: {op: 'var', name: 'x'}}]}
    const dag = {nodes: [{kind: 'leaf', lits: [], leaf: [{kind: 'input', index: 0}, {kind: 'input', index: 1}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}]}]}
    if (!checkDagGoal(g as never, dag as never)) process.exit(2)
  `)
  const capDir = join(dir, 'out')
  const r = Bun.spawnSync(['bun', '--preload', join(import.meta.dir, 'capture.ts'), script], {
    env: {...process.env, NODE_ENV: 'production', GDP_CAPTURE: capDir},
    stdout: 'pipe',
    stderr: 'pipe',
  })
  expect(r.exitCode, r.stderr.toString()).toBe(0)
  const fs = require('node:fs') as typeof import('node:fs')
  const files = fs.readdirSync(capDir)
  const summaryFile = files.find(f => f.endsWith('.summary'))!
  const summary = JSON.parse(fs.readFileSync(join(capDir, summaryFile), 'utf8')) as {written: Record<string, number>, identity: {ok: number, failed: number}}
  expect(summary.written.dagGoals).toBe(1)
  expect(summary.identity).toEqual({ok: 1, failed: 0})
  const docFile = files.find(f => f.endsWith('-dagGoals.json'))!
  const doc = JSON.parse(fs.readFileSync(join(capDir, docFile), 'utf8')) as Document
  expect(doc.version).toBe('1.2')
  expect(doc.kind).toBe('dagGoals')
  expect(checkDocument(doc).accepted).toBe(true)
})
