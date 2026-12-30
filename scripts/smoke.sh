#!/bin/sh
# The published package as a user gets it: the tarball (bun pm pack, as CI packs it) installed with npm into an empty
# project, the README's budget example run under plain Node, and a TypeScript consumer type-checked against the
# declarations; then gdp-wired-cli (packages/cli) installed alone beside it, checking supported TypeScript laws and
# refusing unchecked Python source laws. A TypeScript certificate is checked by `npx gdp-wired-check`.
# Usage: sh scripts/smoke.sh [tarball cli-tarball]  (packs both when none is given)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tarball=${1:-} clitarball=${2:-}
if [ -z "$tarball" ]; then
  (cd "$root" && bun scripts/build.ts >/dev/null && bun pm pack --destination "$work/pack" >/dev/null)
  tarball=$(ls "$work"/pack/*.tgz)
fi
if [ -z "$clitarball" ]; then
  (cd "$root/packages/cli" && bun pm pack --destination "$work/pack-cli" >/dev/null)
  clitarball=$(ls "$work"/pack-cli/*.tgz)
fi
cd "$work"
printf '{"name":"smoke","private":true,"type":"module"}\n' > package.json
npm install --no-audit --no-fund --silent "$tarball" "typescript@$(node -p "require('$root/package.json').devDependencies.typescript")" \
  "@gdp-ts/core@$(node -p "require('$root/package.json').devDependencies['@gdp-ts/core']")"
cat > smoke.mjs <<'JS'
import {decimal, everyKey, fn, forall, machineAssumptions, min, minimizeRun, nat, proveRule, recur, rule, variant, when} from 'gdp-wired'
import {conformTrace} from 'gdp-wired/trace'
import {interpret, searchAsync} from 'gdp-wired/machine'
import {minimizeRunDetailed} from 'gdp-wired/minimize'
import {emitFactObligation, leanProject, toLean} from 'gdp-wired/lean'
import {specSha256, verifyFactProof} from 'gdp-wired/lean-handoff'
import {proveEquivalent, checkEquivalent, emitEquivalentLean} from 'gdp-wired/polyregular'
const bits = {code: 'function a(xs: boolean[]) { return xs.flatMap(() => xs).map(x => !x) }\n' +
  'function b(xs: boolean[]) { return xs.map(x => !x).flatMap((_, i, ys) => ys) }'}
const lhs = {source: bits, entry: 'a'}, rhs = {source: bits, entry: 'b'}
const certificate = JSON.stringify(proveEquivalent(lhs, rhs))
const replay = checkEquivalent(lhs, rhs, certificate)
if (replay?.kind !== 'equivalent' || replay.translation !== 'unchecked' || checkEquivalent(rhs, lhs, certificate) ||
    !emitEquivalentLean(lhs, rhs, certificate).includes('theorem sourceResult')) throw new Error('polyregular replay failed')
import {lift} from 'gdp-wired/lift'
if (typeof lift !== 'function') throw new Error('gdp-wired/lift: missing product entry point')
const budget = rule('budget').params({b: nat, m: nat}).inputs({c: nat}).state({s: 0})
  .step(({c, s, b, m}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
const boundedLaw = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))
const v = proveRule(budget, [boundedLaw])
if (!v.proven || !v.checked) throw new Error(`not proven: ${JSON.stringify(v)}`)
const uncapped = budget.step(({c, s, b}) => ({s: when(s.lt(b), s.plus(c), s)}))
const probe = await searchAsync(uncapped.machine, boundedLaw)
if (probe.run?.trace.length !== 1 || (probe.backend === 'cpu' && !probe.fallbackReason)) throw new Error(JSON.stringify(probe))
console.log('counterexample search', probe.backend, probe.fallbackReason ?? '')
const minRun = minimizeRun(uncapped, boundedLaw, {params: {b: 1, m: 0}, trace: [{c: 0}, {c: 0}, {c: 2}, {c: 0}]})
const minDet = minimizeRunDetailed(uncapped, boundedLaw, [{c: 0}, {c: 2}], {params: {b: 1, m: 0}})
if (minRun.trace.length !== 1 || !minDet.minimal || minDet.to !== 1) throw new Error(`minimizeRun: unexpected result ${JSON.stringify({minRun, minDet})}`)
const run = budget.compiled(), params = budget.encodeParams({b: 100, m: 30})
let st = run.init(params)
for (const c of [50, 40, 70, 20]) st = run.step(params, st, budget.encodeInput({c}))
if (st.scalars.s !== 110) throw new Error(`compiled spend ${st.scalars.s}, not 110`)
const tr = conformTrace(budget, [JSON.stringify({params: {b: 100, m: 30}}), JSON.stringify({input: {c: 50}, state: {s: 30}}), JSON.stringify({input: {c: 40}, state: {s: 60}})].join('\n'), {laws: [boundedLaw]})
if (!tr.ok || tr.steps !== 2) throw new Error(`gdp-wired/trace: ${JSON.stringify(tr)}`)
if (typeof interpret !== 'function') throw new Error('gdp-wired/machine has no interpret')
const lean = toLean([{id: 'budget', machine: budget.machine, laws: [budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))]}])
if (!lean.includes('theorem law0') || !lean.includes('ρ «s» ≤ (ρ «b» + ρ «m»)')) throw new Error('gdp-wired/lean: no readable statement')
const project = leanProject(lean)
if (!project['lakefile.lean'] || !project['Kernel.lean'] || !project['Sets.lean'] || !project['Proofs.lean']) throw new Error('gdp-wired/lean: an incomplete project')
// A set of names: a request carries a set, and only names in it are ever held.
const club = rule('club').inputs({op: nat}).maps({Member: 0}).carries('Invited')
  .flags(({Invited}) => ({bits: everyKey(k => Invited.at(k).atMost(1))})).assume(({bits}) => bits)
  .step(({op, Invited, Member}) => ({Member: Member.each(k => when(op.eq(1), Invited.at(k), Member.at(k)))}))
const sets = toLean([{id: 'club', machine: club.machine, laws: [club.law('members are a set', ({Member}) => ({forall: k => Member.at(k).atMost(1)}))]}])
if (!sets.includes('import Sets') || !sets.includes('cyc_qmachine_sound')) throw new Error('gdp-wired/lean: a machine with sets not through its cyclic certificate')
const usualSets = toLean([{id: 'club', machine: club.machine, laws: [club.law('members are a set', ({Member}) => ({forall: k => Member.at(k).atMost(1)}))]}], {cyclic: false})
if (!usualSets.includes('smachine_sound')) throw new Error('gdp-wired/lean: a machine with sets not through smachine_sound with cyclic: false')
// gdp-ts's proofs minted by a proven gate: a one-time token is redeemed once.
const {defineProof, name} = await import('@gdp-ts/core')
const {gate} = await import('gdp-wired/gdp')
const tokens = rule('tokens').inputs({op: nat, token: nat}).maps({Used: 0})
  .flags(({op, token, Used}) => ({redeem: op.eq(1).and(Used.at(token).eq(0))}))
  .step(({token, redeem, Used}) => ({Used: Used.bump(token, redeem)}))
const redeemed = gate(defineProof('Redeemed'), tokens, 'redeem', {laws: [tokens.law('used at most once', ({Used}) => ({forall: k => Used.at(k).atMost(1)}))]})
const minted = name(7, t => [redeemed.request({op: 1, token: 7}, t)?.kind, redeemed.request({op: 1, token: 7}, t)])
if (minted[0] !== 'Redeemed' || minted[1] !== null) throw new Error(`gdp-wired/gdp: minted ${JSON.stringify(minted)}`)
// A recurrence and its lemma, read at a variant's case: the wait is at most 64.
const delay = recur('delay', {zero: 1, next: (_, d) => min(d.times(2), 64)}, {'at most 64': (_, d) => d.atMost(64)})
const Pay = variant({card: {amount: nat}, cash: {}})
const waits = rule('waits').inputs({pay: Pay, n: nat}).state({w: 0}).fns({delay})
  .step(({pay, n, delay}) => ({w: pay.match({card: c => min(c.amount, delay(n)), cash: () => 0})}))
const wv = proveRule(waits, [waits.law('the wait is at most 64', ({w}) => w.atMost(64))])
if (!wv.proven || !wv.checked) throw new Error(`recur: not proven: ${JSON.stringify(wv)}`)
const wr = waits.compiled(), w = wr.step({}, wr.init({}), waits.encodeInput({pay: {tag: 'card', amount: 100}, n: 3}))
if (w.scalars.w !== 8) throw new Error(`recur: compiled wait ${w.scalars.w}, not 8`)
if (!toLean([{id: 'waits', machine: waits.machine, laws: []}]).includes('def Recur.delay')) throw new Error('gdp-wired/lean: no recurrence defined')
// The Effect front end loads with effect absent: nothing in the package imports it (the code read brings it).
let effectThere = true
try { await import('effect') } catch { effectThere = false }
if (effectThere) throw new Error('effect is installed here: the smoke runs without it')
const fx = await import('gdp-wired/effect')
if (typeof fx.extractEffect !== 'function' || typeof fx.conforms !== 'function' || typeof fx.fromSchema !== 'function' || typeof fx.workflowRule !== 'function') throw new Error('gdp-wired/effect: an export is missing')
const fxWf = await import('gdp-wired/effect-workflow')
if (typeof fxWf.workflowRule !== 'function' || typeof fxWf.proveCrashReplayEquivalence !== 'function' || typeof fxWf.auditWorkflowSourceDeterminism !== 'function' || typeof fxWf.createWorkflowShield !== 'function') throw new Error('gdp-wired/effect-workflow: an export is missing')
// The Python front end loads and refuses, never throws, where no Python runs (python3 is needed only to extract).
const pyx = await import('gdp-wired/extract-py')
const noPy = pyx.extractPython('absent.py', {entry: 'X', python: 'gdp-no-such-python'})
if (noPy.ok || !/python3 is needed to extract Python/.test(noPy.refusals[0]?.what ?? '')) throw new Error(`gdp-wired/extract-py without Python: ${JSON.stringify(noPy)}`)
// The C front end refuses, never throws, where no clang runs (clang is needed only to extract).
const cx = await import('gdp-wired/extract-c')
const noC = cx.extractC('absent.c', {entry: 'X', clang: 'gdp-no-such-clang'})
if (noC.ok || !/clang is needed to extract C/.test(noC.refusals[0]?.what ?? '')) throw new Error(`gdp-wired/extract-c without clang: ${JSON.stringify(noC)}`)
const cppx = await import('gdp-wired/extract-cpp')
const noCpp = cppx.extractCpp('absent.cpp', {entry: 'X', clang: 'gdp-no-such-clang'})
if (noCpp.ok || !/clang is needed to extract C\+\+/.test(noCpp.refusals[0]?.what ?? '')) throw new Error(`gdp-wired/extract-cpp without clang: ${JSON.stringify(noCpp)}`)
// The JVM front ends refuse, never throw, where no JDK runs (a JDK is needed only to extract).
const jx = await import('gdp-wired/extract-java')
const noJdk = jx.extractJava('absent.java', {entry: 'X', javaHome: '/gdp-no-such-jdk'})
if (noJdk.ok || !/JDK 17 or later is needed/.test(noJdk.refusals[0]?.what ?? '')) throw new Error(`gdp-wired/extract-java without a JDK: ${JSON.stringify(noJdk)}`)
const kx = await import('gdp-wired/extract-kotlin')
const noKt = kx.extractKotlin('absent.kt', {entry: 'X', kotlinHome: '/gdp-no-such-kotlin'})
if (noKt.ok || !/kotlinc .* is needed to extract Kotlin/.test(noKt.refusals[0]?.what ?? '')) throw new Error(`gdp-wired/extract-kotlin without kotlinc: ${JSON.stringify(noKt)}`)
// The Go front end refuses, never throws, where no Go runs or the package isn't there (its reader is built beside it).
const gox = await import('gdp-wired/extract-go')
const noGo = gox.extractGo('absent-package', {})
if (noGo.ok || !/Go reader didn't run|go is needed|no such file or directory/.test(noGo.refusals[0]?.what ?? '')) throw new Error(`gdp-wired/extract-go: ${JSON.stringify(noGo)}`)
const swx = await import('gdp-wired/extract-swift')
const noSw = swx.extractSwift('absent.swift', {entry: 'X', swift: 'gdp-no-such-swift'})
if (noSw.ok || !noSw.refusals.length) throw new Error(`gdp-wired/extract-swift without swift: ${JSON.stringify(noSw)}`)
const rsx = await import('gdp-wired/extract-rs')
const noRs = rsx.extractRust('absent-crate', {entry: 'X', cargo: 'gdp-no-such-cargo'})
if (noRs.ok || !noRs.refusals.length) throw new Error(`gdp-wired/extract-rs without cargo: ${JSON.stringify(noRs)}`)
// The TLA+/Everystate, browser, and worker subpaths load with everystate absent (zero runtime deps).
let everystateThere = true
try { await import('everystate') } catch { everystateThere = false }
if (everystateThere) throw new Error('everystate is installed here: the smoke runs without it')
const tla = await import('gdp-wired/tla')
const emitted = tla.toTla(budget, {params: {b: 5, m: 2}, laws: [budget.law('within', ({s, b, m}) => s.atMost(b.plus(m)))], enumStyle: 'strings', stepLawMode: 'auto'})
if (!emitted.tla.includes('MODULE budget')) throw new Error('gdp-wired/tla: failed to emit TLA+')
const eth = rule('eth').inputs({spend: decimal(18)}).decimals(18, {left: '10'})
  .assume(({spend}) => spend.atLeast(0))
  .step(({spend, left}) => ({left: when(spend.atMost(left), left.minus(spend), left)}))
const ethV = proveRule(eth, [eth.law('solvent', ({left}) => left.atLeast(0))])
if (!ethV.proven || !ethV.checked) throw new Error(`decimal(18): not proven: ${JSON.stringify(ethV)}`)
const ethRun = eth.compiled(), ethSt = ethRun.step(eth.encodeParams({}), ethRun.init(eth.encodeParams({})), eth.encodeInput({spend: '0.000000000000000001'}))
if (eth.decode(ethSt).left !== '9.999999999999999999') throw new Error(`decimal(18): wrong balance ${eth.decode(ethSt).left}`)
const browserCore = await import('gdp-wired/browser')
const workerCore = await import('gdp-wired/worker')
const asyncVerdict = await workerCore.proveMachineAsync(budget, [budget.law('within', ({s, b, m}) => s.atMost(b.plus(m)))])
if (!asyncVerdict.proven || !asyncVerdict.checked || typeof browserCore.rule !== 'function' || typeof browserCore.machineAssumptions !== 'function') throw new Error('gdp-wired/browser or /worker failed')
const ledger = machineAssumptions(budget.machine, {lean: {mode: 'decide +kernel', leanchecker: true}})
if (ledger.schema !== 'gdp-wired/assumptions/v1' || !ledger.noHiddenHypotheses) throw new Error(`machineAssumptions: ${JSON.stringify(ledger)}`)
const sq = fn(1, (x) => x * x, {lean: 'sq', facts: f => ({'sq(x) >= x': forall(x => f(x).atLeast(x))})})
const sqRule = rule('sq').inputs({x: nat}).state({s: 0}).fns({sq}).step(({x, sq}) => ({s: sq(x)}))
const handoffBundle = emitFactObligation('sq', sqRule.machine, {defs: 'def sq (x : Nat) : Nat := x * x'})
if (!handoffBundle.specLean.includes('GdpHandoffSpec') || !/^[a-f0-9]{64}$/.test(specSha256(handoffBundle))) throw new Error('gdp-wired/lean-handoff: invalid bundle')
const refusedEmpty = await verifyFactProof('sq', sqRule.machine, ' ', {defs: 'def sq (x : Nat) : Nat := x * x'})
if (refusedEmpty.kind !== 'refused' || refusedEmpty.reason !== 'proof') throw new Error(`gdp-wired/lean-handoff: expected refusal, got ${JSON.stringify(refusedEmpty)}`)
console.log(`node ${process.version}: proven, kernel accepts; compiled spend 110; Lean project of ${Object.keys(project).length} files; a gate minted once; a recurrence's lemma used`)
JS
node smoke.mjs
cat > copy.ts <<'TS'
export function a(xs: boolean[]) { return xs.flatMap(() => xs) }
export function b(xs: boolean[]) { return xs.flatMap(() => xs).toReversed() }
TS
node_modules/.bin/gdp-wired-polyregular prove copy.ts#a copy.ts#b > copy.json
node_modules/.bin/gdp-wired-polyregular check copy.ts#a copy.ts#b copy.json > verdict.json
node -e "const v = require('./verdict.json'); if (v.kind !== 'different' || v.translation !== 'unchecked') process.exit(1)"
node_modules/.bin/gdp-wired-polyregular lean copy.ts#a copy.ts#b copy.json > Result.lean
grep -q 'theorem sourceResult' Result.lean
# The installed Node CLI consumes only data. The tiny fixture uses hand-built
# constant-contradiction certificates, never invariant discovery or search.
mkdir "$work/lift-input"
bun "$root/lean-kernel/lift/pipeline-fixture.ts" prepare "$work/lift-input"
node node_modules/gdp-wired/dist/core/cli.js lift "$work/lift-input/capture" "$work/lift-input/source.json" \
  --out "$work/lift-output" --emit-only --json > lift.json
node --input-type=module - "$work/lift-output" <<'JS'
import {createHash} from 'node:crypto'
import {readFileSync} from 'node:fs'
import {join} from 'node:path'
const directory = process.argv[2], m = JSON.parse(readFileSync('lift.json', 'utf8'))
if (m.status !== 'EMITTED_NOT_CHECKED' || m.leanExecuted !== false || m.allSizesProven !== false ||
    m.sourceProjection.sourceTheorems.length !== 1) throw new Error('packaged lift made an invalid acceptance claim')
for (const file of ['StructuralWeakening', 'TypedSource', 'InvariantSimulation', 'SemanticSums', 'RadixSumTransport']) {
  if (!m.files[file + '.lean']) throw new Error('packaged lift missing promoted module: ' + file)
}
for (const [file, expected] of Object.entries(m.files)) {
  const actual = createHash('sha256').update(readFileSync(join(directory, file))).digest('hex')
  if (actual !== expected) throw new Error('packaged lift file hash mismatch: ' + file)
}
console.log(`node ${process.version}: packaged lift emitted ${Object.keys(m.files).length} hash-bound files; no source acceptance claimed`)
JS
# The CLI, as npx runs it: a TypeScript class with one law stated in a comment (proven) and one broken (exit 1).
cat > wallet.ts <<'TS'
export class Wallet {
  balance = 0
  // gdp: law a debit never overdraws: balance >= 0
  debit(x: number): boolean { if (x <= 0) throw new Error('positive'); if (x > this.balance) return false; this.balance -= x; return true }
  credit(x: number): void { if (x <= 0) throw new Error('positive'); this.balance += x }
}
TS
npx --no-install gdp-wired check wallet.ts --no-propose > cli.log || { cat cli.log; echo 'gdp-wired check: a proven law exits non-zero'; exit 1; }
grep -q 'proven   a debit never overdraws' cli.log || { cat cli.log; exit 1; }
sed 's|^  credit(x|  // gdp: law a credit adds one more: balance == old(balance) + x + 1\
  credit(x|' wallet.ts > wallet2.ts
code=0
npx --no-install gdp-wired check wallet2.ts --no-propose > cli.log || code=$?
[ "$code" -eq 1 ] || { cat cli.log; echo "gdp-wired check: a broken law exits $code, expected 1"; exit 1; }
grep -q 'broken   a credit adds one more' cli.log || { cat cli.log; exit 1; }
echo "gdp-wired check: a proven law exits 0, a broken one 1"
cat > consumer.ts <<'TS'
import {bool, decimal, forall, fun, machineAssumptions, type AssumptionLedger, minimizeRun, minimizeRunDetailed, type MinimizeOptions, type Minimized, nat, proveRule, proveSteps, record, recur, rule, variant, type Verdict, yes} from 'gdp-wired'
import {minimizeRun as minimizeSubpath} from 'gdp-wired/minimize'
import type {Machine} from 'gdp-wired/machine'
import {check} from 'gdp-wired/kernel'
import {type FactObligationBundle, type LeanItem, emitFactObligation, toLean} from 'gdp-wired/lean'
import {proveEquivalent, type Target} from 'gdp-wired/polyregular'
const target: Target = {source: {code: ''}, entry: 'a'}
proveEquivalent(target, target)
import {type FactHandoffVerdict, specSha256, verifyFactProof} from 'gdp-wired/lean-handoff'
import {lift, type LiftManifest} from 'gdp-wired/lift'
const liftAPI: (capsule: string, source: string, out: string) => LiftManifest = lift
import {product} from 'gdp-wired/compose'
import {type Mint, guard} from 'gdp-wired/gdp'
import {defineProof} from '@gdp-ts/core'
import {type EffectOptions, type Service, extractEffect} from 'gdp-wired/effect'
import {type RuleLogic, assignAction, enqueueAction, ifAction, raiseAction, runToEvents, serializeState, toLogic} from 'gdp-wired/xstate'
import {type TraceResult, conformTrace, formatTraceResult, parseTraceJsonl} from 'gdp-wired/trace'
import {type PyOptions, extractPython} from 'gdp-wired/extract-py'
import {type GoOptions, extractGo} from 'gdp-wired/extract-go'
import {type EverystateHook, toTla} from 'gdp-wired/tla'
import {type GdpWorkerClient, proveMachineAsync} from 'gdp-wired/worker'
import {proveRule as proveBrowserRule} from 'gdp-wired/browser'
const goRead: (dir: string, o: GoOptions) => boolean = (dir, o) => extractGo(dir, o).ok
const pyRead: (file: string, o: PyOptions) => boolean = (file, o) => extractPython(file, o).ok
const effectRead: (code: string, o: EffectOptions) => boolean = (code, o) => extractEffect(code, o).ok
const shortRead: boolean = extractEffect('./limiter.ts').ok && extractPython('limiter.py').ok && extractGo('p/limiter.go').ok
const service: Service<{take: (n: number) => unknown}> | undefined = undefined
const caps = rule('caps').params({d: nat}).inputs({day: nat}).maps({Day: 0})
  .step(({day, Day}) => ({Day: Day.bump(day, Day.at(day).lt(1))}))
const v: Verdict = proveRule(caps, [caps.law('at most one a day', ({Day}) => forall(k => Day.at(k).atMost(1)))])
const s: Verdict = proveSteps(caps, [], [caps.stepLaw('never down', ({Day}, after) => forall(k => Day.at(k).atMost(after.Day.at(k))))])
const m: Machine = caps.machine
const items: LeanItem[] = [{id: 'caps', machine: product(m, m), laws: []}]
const text: string = toLean(items)
const access = fun('access').inputs({cleared: bool}).returns(({cleared}) => ({permit: cleared}))
const mint: Mint<'CanRead', {cleared: boolean}> = guard(defineProof('CanRead'), access, 'permit', {laws: [access.law('only cleared', (_, out) => out.permit, (_, {cleared}) => cleared)]})
const pay = fun('pay').inputs({p: variant({card: {amount: nat}, cash: {}}), who: record({limit: nat})})
  .returns(({p, who}) => ({ok: p.match({card: c => c.amount.atMost(who.limit), cash: () => p.is('cash')})}))
const ok: boolean = pay.run({p: {tag: 'card', amount: 3}, who: {limit: 5}}).ok
const steps = recur('steps', {zero: 0, next: (_, y) => y.plus(1)}, {'at most x': (x, y) => y.atMost(x)})
const tlaSpec = toTla(caps, {params: {d: 2}, enumStyle: 'strings', guardActions: true, stepLawMode: 'auto'})
const d18 = fun('d18').inputs({a: decimal(18), w: decimal(18, {repr: 'bigint'})}).returns(({a, w}) => ({a, w}))
const d18Out: {a: string, w: bigint} = d18.run({a: '1', w: 1n})
const evHook: EverystateHook | undefined = undefined
const workerClient: GdpWorkerClient | undefined = undefined
const minOpts: MinimizeOptions = {ms: 1000}
const minDetail: Minimized<{params: Record<string, number>, trace: Record<string, unknown>[]}> = minimizeRunDetailed(caps, caps.law('at most one a day', ({Day}) => forall(k => Day.at(k).atMost(1))), {params: {d: 1}, trace: []}, minOpts)
const capsLogic: RuleLogic = toLogic(caps, {params: {d: 2}})
const capsEvents = runToEvents(caps, {params: {d: 2}, trace: [{day: 0}]})
const capsKey: string = serializeState(capsLogic.getInitialSnapshot())
const traceCheck: TraceResult = conformTrace(caps, JSON.stringify({params: {d: 2}}) + '\n' + JSON.stringify({input: {day: 0}}))
const traceMsg: string = formatTraceResult(traceCheck)
const parsedTrace = parseTraceJsonl(JSON.stringify({input: {day: 0}}))
const xstateEffects = enqueueAction(ifAction(() => yes, [assignAction(() => ({})), raiseAction('GO')]))
const assumptionLedger: AssumptionLedger = machineAssumptions(m)
const handoffFn: (id: string, m: Machine) => FactObligationBundle = emitFactObligation
const handoffCheck: (id: string, m: Machine, proof: string) => Promise<FactHandoffVerdict> = verifyFactProof
const handoffHash: (b: FactObligationBundle) => string = specSha256
export {v, s, m, check, text, mint, ok, steps, effectRead, service, pyRead, goRead, liftAPI, minimizeRun, minimizeSubpath, minDetail, capsLogic, capsEvents, capsKey, traceCheck, traceMsg, parsedTrace, xstateEffects, tlaSpec, d18Out, evHook, workerClient, proveMachineAsync, proveBrowserRule, assumptionLedger, handoffFn, handoffCheck, handoffHash}
TS
printf '{"compilerOptions":{"strict":true,"noEmit":true,"module":"nodenext","moduleResolution":"nodenext","target":"es2022","lib":["es2022"],"types":[],"skipLibCheck":false},"files":["consumer.ts"]}\n' > tsconfig.json
npx tsc -p tsconfig.json
echo "typescript consumer: declarations resolve and type-check"
# gdp-wired-cli, installed with nothing else (its typescript comes with it): a supported TypeScript law proven
# (exit 0), a broken one (exit 1), and foreign source laws refused as unchecked (exit 2, no certificate).
mkdir "$work/cli" && cd "$work/cli"
printf '{"name":"smoke-cli","private":true,"type":"module"}\n' > package.json
npm install --no-audit --no-fund --silent "$tarball" "$clitarball"
cp "$work/wallet.ts" "$work/wallet2.ts" .
npx --no-install gdp-wired-cli check wallet.ts --no-propose > cli.log || { cat cli.log; echo 'gdp-wired-cli check: a supported proven law exits non-zero'; exit 1; }
grep -q 'proven   a debit never overdraws' cli.log || { cat cli.log; exit 1; }
code=0
npx --no-install gdp-wired-cli check wallet2.ts --no-propose > cli.log || code=$?
[ "$code" -eq 1 ] || { cat cli.log; echo "gdp-wired-cli check: a broken law exits $code, expected 1"; exit 1; }
grep -q 'broken   a credit adds one more' cli.log || { cat cli.log; exit 1; }
echo "gdp-wired-cli check: a supported proven law exits 0, a broken one 1"
cat > meter.py <<'PY'
class Meter:
    def __init__(self, cap: int):
        self.cap = cap
        self.used = 0

    # gdp: law never past the cap: used <= cap or used == 0
    def take(self, n: int) -> bool:
        if n <= 0 or self.used + n > self.cap:
            return False
        self.used += n
        return True
PY
sed 's|^    # gdp: law never past the cap.*|    # gdp: law a take always counts: used == old(used) + n|' meter.py > meter2.py
# Native replay now supports this Python law: require the actual source proof.
npx --no-install gdp-wired-cli check meter.py --no-propose --json > python-checked.json || { cat python-checked.json; exit 1; }
node --input-type=module - <<'JS'
import {readFileSync} from 'node:fs'
const result = JSON.parse(readFileSync('python-checked.json', 'utf8'))
const law = result.rules?.[0]?.laws?.[0]
if (result.exit !== 0 || result.rules?.length !== 1 || !result.rules[0].ok || result.rules[0].laws?.length !== 1 ||
    law?.name !== 'never past the cap' || law.verdict !== 'proven' || !['sampled', 'exhaustive'].includes(law.translation) || !(law.translationChecks > 0)) {
  throw new Error(`gdp-wired-cli check: Python source proof was not checked: ${JSON.stringify(result)}`)
}
JS
# Preserve the fail-closed controls by explicitly disabling source replay.
cat > gdp.toml <<'TOML'
[check]
lawCrossCheck = false
TOML
for file in meter.py meter2.py; do
  code=0
  npx --no-install gdp-wired-cli check "$file" --no-propose --json --cert unchecked-certs > cli.json || code=$?
  [ "$code" -eq 2 ] || { cat cli.json; echo "gdp-wired-cli check: unchecked $file exits $code, expected 2"; exit 1; }
  node --input-type=module - "$file" cli.json <<'JS'
import {existsSync, readFileSync, readdirSync} from 'node:fs'
const [file, path] = process.argv.slice(2)
const result = JSON.parse(readFileSync(path, 'utf8'))
const expected = file === 'meter.py'
  ? {name: 'never past the cap', kernelProven: true}
  : {name: 'a take always counts', kernelProven: false}
const law = result.rules?.[0]?.laws?.[0]
if (result.exit !== 2 || result.rules?.length !== 1 || !result.rules[0].ok || result.rules[0].laws?.length !== 1 ||
    law?.name !== expected.name || law.verdict !== 'unknown' || law.translation !== 'unchecked' ||
    law.kernelProven !== expected.kernelProven || law.cert !== undefined || law.run !== undefined || law.replayed !== undefined) {
  throw new Error(`gdp-wired-cli check: incorrect unchecked source result for ${file}: ${JSON.stringify(result)}`)
}
if (existsSync('unchecked-certs') && readdirSync('unchecked-certs').length) {
  throw new Error('gdp-wired-cli check: unchecked source emitted a certificate')
}
JS
done
rm gdp.toml
echo "gdp-wired-cli check: explicitly unchecked Python laws exit 2, preserve model verdicts, and emit no source certificate"
# gdp-wired-check, the standalone checker (gdp-wired's second bin): the proven law's certificate (--cert) accepted
# under plain node, and refused once a derivation's multiplier is raised.
npx --no-install gdp-wired-cli check wallet.ts --no-propose --cert certs > cli.log || { cat cli.log; exit 1; }
cert=$(ls certs/*.json | head -1)
npx --no-install gdp-wired-check "$cert" > check.log || { cat check.log; echo 'gdp-wired-check: the CLI'"'"'s certificate refused'; exit 1; }
grep -q ': accepted (' check.log || { cat check.log; exit 1; }
node -e 'const fs=require("fs"),d=JSON.parse(fs.readFileSync(process.argv[1],"utf8"));const go=x=>Array.isArray(x)?x.some(go):x&&typeof x==="object"?(Array.isArray(x.leaf)&&x.leaf.some(s=>Array.isArray(s)&&s[0]==="combine"&&(s[3]++,true)))||Object.entries(x).some(([k,y])=>k!=="meta"&&go(y)):false;if(!go(d))process.exit(3);fs.writeFileSync("bad.json",JSON.stringify(d))' "$cert"
if npx --no-install gdp-wired-check bad.json > check.log; then cat check.log; echo 'gdp-wired-check: a tampered certificate accepted'; exit 1; fi
grep -q 'bad.json: refused' check.log || { cat check.log; exit 1; }
echo "gdp-wired-check: the CLI's certificate accepted, its tampered twin refused"
