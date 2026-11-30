// The CLI on a small file in each language: preserve mathematical verdicts, but only native-validated source laws
// may be proven or broken. Restored native law journals can establish sampled source proofs or replayed breaks;
// unsupported source checks remain unknown, unchecked, or errors rather than inheriting model verdicts.
// Each is skipped where its toolchain isn't installed (the suite's cli-<lang> jobs install them).
import {expect, setDefaultTimeout, test} from 'bun:test'

// (each test runs the CLI end to end: a loaded VM takes past bun's 5 s, so every test gets the 180 s the long ones have)
setDefaultTimeout(180_000)
import {execFileSync, spawnSync} from 'node:child_process'
import {mkdirSync, mkdtempSync, readFileSync as readAdv, realpathSync, symlinkSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {dirname} from 'node:path'
import {pathToFileURL} from 'node:url'
import {check, colors, scoped} from './cli.ts'
import {lawsIn, parse} from './laws.ts'

// Native rule replay alone is not a source-law journal; successful sampled source proofs need actual law checks.
type SourceLaw = Awaited<ReturnType<typeof check>>['rules'][number]['laws'][number]
const unchecked = (law: SourceLaw, kernelProven?: boolean) => {
  expect(law).toMatchObject({verdict: 'unknown', translation: 'unchecked', ...(kernelProven === undefined ? {} : {kernelProven})})
  expect(law.run).toBeUndefined()
  expect(law.replayed).toBeUndefined()
  expect(law.cert).toBeUndefined()
}
const sampledProof = (law: SourceLaw, certificate = false) => {
  expect(law).toMatchObject({verdict: 'proven', translation: 'sampled'})
  expect(law.translationChecks).toBeGreaterThan(0)
  expect(law.run).toBeUndefined()
  expect(law.replayed).toBeUndefined()
  if (certificate) expect(law.cert).toBeDefined()
  else expect(law.cert).toBeUndefined()
}
const sampledProofs = (laws: SourceLaw[], certificate = false) => {
  expect(laws.length).toBeGreaterThan(0)
  for (const law of laws) sampledProof(law, certificate)
}
// A sampled break carries a counterexample run; these frontends do not expose a separate replay receipt.
const sampledBreak = (law: SourceLaw) => {
  expect(law).toMatchObject({verdict: 'broken', translation: 'sampled'})
  expect(law.run!.length).toBeGreaterThan(0)
  expect(law.replayed).toBeUndefined()
  expect(law.cert).toBeUndefined()
}
// These explicitly classified model proofs lack a native source interpretation.
const modelLaws = (laws: SourceLaw[]) => {
  expect(laws.length).toBeGreaterThan(0)
  for (const law of laws) unchecked(law, true)
}

const has = (cmd: string, ...a: string[]) => { try { execFileSync(cmd, a, {stdio: 'ignore'}); return true } catch { return false } }
const javac = process.env.JAVA_HOME ? `${process.env.JAVA_HOME}/bin/javac` : 'javac'
// The JVM front ends need a JDK 17 or later, Kotlin's also kotlinc 2.4 (the compiler its reader is built against): an
// older or other toolchain, which the reader refuses saying so, is skipped here saying so.
const jvmWhy = (kt: boolean): string | undefined => {
  let v = ''
  try { v = execFileSync('sh', ['-c', '"$0" -version 2>&1', javac], {encoding: 'utf8'}) } catch { return 'no javac' }
  const m = /javac (\d+)(?:\.(\d+))?/.exec(v), major = m ? (m[1] === '1' ? Number(m[2]) : Number(m[1])) : 0
  if (major < 17) return `${v.trim()}: a JDK 17 or later is needed`
  if (!kt) return undefined
  let home = process.env.KOTLIN_HOME
  if (!home) { try { home = dirname(dirname(realpathSync(execFileSync('sh', ['-c', 'command -v kotlinc'], {encoding: 'utf8'}).trim()))) } catch { return 'no kotlinc' } }
  let kv: string | undefined
  for (const f of [`${home}/build.txt`, `${home}/libexec/build.txt`]) { try { kv = readAdv(f, 'utf8').trim(); break } catch { /* not there */ } }
  return kv !== undefined && !kv.startsWith('2.4.') ? `kotlinc ${kv}: the Kotlin reader is built against kotlinc 2.4.21` : undefined
}
const jvm = (lang: string, kt: boolean) => () => { const why = jvmWhy(kt); if (why) console.warn(`${lang} skipped: ${why}`); return !why }
const TOOLS: Record<string, () => boolean> = {
  python: () => has('python3', '--version'), ruby: () => has('ruby', '-e', 'require "prism"'), elixir: () => has('elixir', '-e', ':ok'),
  java: jvm('java', false), kotlin: jvm('kotlin', true),
  go: () => has('go', 'version'), rust: () => has('cargo', '--version'), swift: () => has(process.env.GDP_SWIFT ?? 'swift', '--version'), c: () => has('clang', '--version'), cpp: () => has('clang++', '--version'), ts: () => true,
  effect: () => true, xstate: () => true,
}
// The case's files (the first the one checked), written to a fresh directory (its node_modules, where the code imports a
// package, this repository's: effect 4.x, xstate 5.x).
const files = (fs: Record<string, string>, modules = false): string => {
  const dir = mkdtempSync(`${tmpdir()}/gdp-clicase-`)
  for (const [f, text] of Object.entries(fs)) { mkdirSync(`${dir}/${f}`.replace(/\/[^/]*$/, ''), {recursive: true}); writeFileSync(`${dir}/${f}`, text) }
  if (modules) symlinkSync(new URL('../node_modules', import.meta.url).pathname, `${dir}/node_modules`)
  return dir
}
const CASES: Record<string, {files: Record<string, string>, target?: string, modules?: boolean}> = {
  python: {files: {'limiter.py': `
def gdp_law(text):
    return lambda f: f


class Limiter:
    def __init__(self, limit: int):
        self.limit = limit
        self.used = 0

    # gdp: law a counted hit adds its cost: result implies used == old(used) + cost
    @gdp_law("every hit counts: used == old(used) + cost")
    def hit(self, cost: int) -> bool:
        if cost <= 0 or self.used + cost > self.limit:
            return False
        self.used += cost
        return True
`}},
  ruby: {files: {'limiter.rb': `
class Limiter
  def initialize(limit)
    @limit = limit
    @count = 0
  end

  # gdp: law a hit counts at most one: @count <= old(@count) + 1
  # gdp: law every hit counts: @count == old(@count) + 1
  def hit
    return false if @count >= @limit
    @count += 1
    true
  end
end
`}},
  elixir: {files: {'counter.ex': `
defmodule Counter do
  use GenServer
  @type t :: %{count: non_neg_integer, limit: non_neg_integer}
  def init({limit}), do: {:ok, %{count: 0, limit: limit}}
  # gdp: law a hit counts at most one: count <= old(count) + 1
  @gdp_law "every hit counts: count == old(count) + 1"
  def handle_call(:hit, _from, %{count: c, limit: l} = s) when c >= l, do: {:reply, :full, s}
  def handle_call(:hit, _from, s), do: {:reply, :ok, %{s | count: s.count + 1}}
end
`}},
  java: {files: {'demo/Limiter.java': `package demo;

@interface GdpLaw { String value(); }

public class Limiter {
  private final int limit;
  private int count;
  public Limiter(int limit) { this.limit = limit; }
  // gdp: law a hit counts at most one: count <= old(count) + 1
  @GdpLaw("every hit counts: this.count == old(this.count) + 1")
  public boolean hit() {
    if (count >= limit) return false;
    count++;
    return true;
  }
}
`}},
  kotlin: {files: {'Limiter.kt': `package demo

annotation class GdpLaw(val value: String)

class Limiter(private val limit: Int) {
    private var count = 0
    // gdp: law a hit counts at most one: count <= old(count) + 1
    @GdpLaw("every hit counts: count == old(count) + 1")
    fun hit(): Boolean {
        if (count >= limit) return false
        count += 1
        return true
    }
}
`}},
  go: {files: {'p/limiter.go': `package p

type Limiter struct{ count, limit int }

// gdp: law a hit counts at most one: count <= old(count) + 1
// gdp: law every hit counts: l.count == old(l.count) + 1
func (l *Limiter) Hit() bool {
	if l.count >= l.limit {
		return false
	}
	l.count++
	return true
}

func (l *Limiter) SetLimit(n int) {
	if n >= 0 {
		l.limit = n
	}
}
`, 'go.mod': 'module example.com/clicase\n\ngo 1.22\n'}, target: 'p'},
  rust: {files: {'src/lib.rs': `
pub struct Limiter { count: u32, limit: u32 }

impl Limiter {
    pub fn new(limit: u32) -> Self { Self { count: 0, limit } }
    #[doc = "gdp: law a hit counts at most one: self.count <= old(self.count) + 1"]
    /// gdp: law every hit counts: count == old(count) + 1
    pub fn hit(&mut self) -> bool {
        if self.count >= self.limit { return false; }
        self.count += 1;
        true
    }
}
`, 'Cargo.toml': '[package]\nname = "clicase"\nversion = "0.1.0"\nedition = "2021"\npublish = false\n\n[lib]\npath = "src/lib.rs"\n'}, target: '.'},
  swift: {files: {'limiter.swift': `
final class Limiter {
  private var count = 0
  let limit: Int
  init(limit: Int) { self.limit = limit }

  // gdp: law a hit counts at most one: count <= old(count) + 1
  // gdp: law every hit counts: count == old(count) + 1
  func hit() -> Bool {
    if count >= limit { return false }
    count += 1
    return true
  }
}
`}},
  c: {files: {'lim.c': `
struct lim { int count; int limit; };

// gdp: law a hit counts at most one: count <= old(count) + 1
// gdp: law every hit counts: l->count == old(l->count) + 1
int hit(struct lim *l) {
  if (l->count >= l->limit) return 0;
  l->count++;
  return 1;
}

void set_limit(struct lim *l, int n) { if (n >= 0 && n < 1000) l->limit = n; }
`}},
  cpp: {files: {'lim.cpp': `
class Lim {
 public:
  explicit Lim(int limit) : limit_(limit) {}
  // gdp: law a hit counts at most one: count_ <= old(count_) + 1
  // gdp: law every hit counts: this->count_ == old(this->count_) + 1
  bool hit() {
    if (count_ >= limit_) return false;
    count_++;
    return true;
  }
 private:
  int limit_;
  int count_ = 0;
};
`}},
  ts: {files: {'limiter.ts': `
export class Limiter {
  private count = 0
  constructor(private readonly limit: number) {}
  // gdp: law a hit counts at most one: this.count <= old(this.count) + 1
  // gdp: law every hit counts: count == old(count) + 1
  hit(): boolean {
    if (this.count >= this.limit) return false
    this.count++
    return true
  }
}
`}},
  // An Effect service: its Refs the state, atomic Ref.modify method, the laws above its make effect.
  effect: {modules: true, files: {'limiter.ts': `
import {Effect, Ref} from 'effect'

// gdp: law a hit counts at most one: count <= old(count) + 1
// gdp: law every hit counts: count == old(count) + 1
export const make = (limit: number) => Effect.gen(function* () {
  const count = yield* Ref.make(0)
  const hit = Effect.fn('hit')(function* () {
    return yield* Ref.modify(count, c => c >= limit ? [false, c] as const : [true, c + 1] as const)
  })
  return {hit}
})
`}},
  // An XState machine: its context the state, `value` its state, `event` the event; xstate from the file's project.
  xstate: {modules: true, files: {'counter.ts': `
import {assign, setup} from 'xstate'

// gdp: law a hit counts at most one: count <= old(count) + 1
// gdp: law every hit counts: count == old(count) + 1
// gdp: law it stays open: value == "open"
export const counter = setup({
  types: {} as {context: {count: number, limit: number}},
  guards: {room: ({context}) => context.count < context.limit},
}).createMachine({
  context: {count: 0, limit: 3},
  initial: 'open',
  states: {open: {on: {hit: {guard: 'room', actions: assign({count: ({context}) => context.count + 1})}}}},
})
`}},
}

for (const [lang, c] of Object.entries(CASES)) {
  (TOOLS[lang]!() ? test : test.skip)(`${lang}: source law verdicts require native journal evidence`, async () => {
    const target = `${files(c.files, c.modules)}/${c.target ?? Object.keys(c.files)[0]}`
    const {rules, exit} = await check([target], {ms: 5000, propose: false, check: {runs: 30, depth: 6, states: 60}})
    const r = rules.find(x => x.ok) ?? rules[0]!
    if (!r.ok) throw new Error(`refused: ${JSON.stringify(r.refusals)}`)
    const by = (n: string) => r.laws.find(l => l.name === n) ?? (() => { throw new Error(`no law ${n}: ${JSON.stringify(r.laws)}`) })()
    const positive = by(lang === 'python' ? 'a counted hit adds its cost' : 'a hit counts at most one')
    const broken = by('every hit counts')
    if (lang === 'ts') {
      expect(positive.verdict).toBe('proven')
      expect(broken.verdict).toBe('broken')
      expect(broken.run!.length).toBeGreaterThan(0)
      expect(broken.run!.at(-1)!).toMatch(/hit/i)
      expect(exit).toBe(1)
    } else {
      // The native frontends (including Effect services) retain source-law samples; XState is still model-only.
      if (lang === 'xstate') {
        unchecked(positive, true)
        unchecked(broken, false)
        unchecked(by('it stays open'), true)
        expect(exit).toBe(2)
      } else {
        sampledProof(positive)
        sampledBreak(broken)
        expect(broken.run!.at(-1)!).toMatch(/hit/i)
        expect(exit).toBe(1)
      }
    }
    // (every law stated in the code is reported, each once at least: none dropped by any language's reader)
    const stated = Object.entries(c.files).flatMap(([f, text]) => lawsIn(text, f.split('/').pop()!).map(l => l.where))
    const told = new Set(rules.flatMap(x => x.laws.map(l => l.where)))
    expect(stated.filter(w => !told.has(w))).toEqual([])
  }, 300_000)
}

// `check .` in the crate: the target is printed as `.`, not as its absolute path.
;(TOOLS.rust!() ? test : test.skip)('rust: check . in the crate prints the target as ., not its absolute path', async () => {
  const d = files(CASES.rust!.files), was = process.cwd()
  process.chdir(d)
  try { const {rules} = await check(['.'], {ms: 2000, propose: false, check: {runs: 10, depth: 4, states: 20}}); expect(rules[0]!.file).toBe('.') } finally { process.chdir(was) }
}, 300_000)

// One way in: each front end called the short way (a file: URL and nothing else: the entry inferred, effect and xstate
// from the file's project; Go and Rust given a file of the package or crate) reads the rule its call as it was reads
// (the path or the code, the entry named, the module given), on the same cases.
type Read = {ok: boolean, source?: string, rule?: {machine: unknown}, refusals: unknown[]}
const url = (p: string) => pathToFileURL(p)
const WAYS: Record<string, (d: string) => Promise<[Read, Read]>> = {
  python: async d => { const {extractPython: f} = await import('./extract-py.ts'); return [f(`${d}/limiter.py`, {entry: 'Limiter'}), f(url(`${d}/limiter.py`))] },
  ruby: async d => { const {extractRuby: f} = await import('./extract-rb.ts'); return [f(`${d}/limiter.rb`, {entry: 'Limiter'}), f(url(`${d}/limiter.rb`))] },
  elixir: async d => { const {extractElixir: f} = await import('./extract-ex.ts'); return [f(`${d}/counter.ex`, {entry: 'Counter'}), f(url(`${d}/counter.ex`))] },
  java: async d => { const {extractJava: f} = await import('./extract-jvm.ts'); return [f(`${d}/demo/Limiter.java`, {entry: 'Limiter'}), f(url(`${d}/demo/Limiter.java`))] },
  kotlin: async d => { const {extractKotlin: f} = await import('./extract-jvm.ts'); return [f(`${d}/Limiter.kt`, {entry: 'Limiter'}), f(url(`${d}/Limiter.kt`))] },
  go: async d => { const {extractGo: f} = await import('./extract-go.ts'); return [f(`${d}/p`, {entry: 'Limiter'}), f(url(`${d}/p/limiter.go`))] },
  // (Rust, the entry named: every pub fn of its impl read, `new` too, so the methods are named with it)
  rust: async d => { const {extractRust: f} = await import('./extract-rs.ts'); return [f(d, {entry: 'Limiter', methods: ['hit']}), f(url(`${d}/src/lib.rs`))] },
  swift: async d => { const {extractSwift: f} = await import('./extract-swift.ts'); return [f(`${d}/limiter.swift`, {entry: 'Limiter'}), f(url(`${d}/limiter.swift`))] },
  // (C: `methods`, the name every front end has for the requests read; `functions` its old name)
  c: async d => { const {extractC: f} = await import('./extract-c.ts'); return [f(`${d}/lim.c`, {entry: 'lim', functions: ['hit', 'set_limit']}), f(url(`${d}/lim.c`), {methods: ['hit', 'set_limit']})] },
  cpp: async d => { const {extractCpp: f} = await import('./extract-c.ts'); return [f(`${d}/lim.cpp`, {entry: 'Lim'}), f(url(`${d}/lim.cpp`))] },
  ts: async d => { const {extract: f} = await import('./extract.ts'); return [f(readAdv(`${d}/limiter.ts`, 'utf8'), {file: `${d}/limiter.ts`, entry: 'Limiter'}), f(url(`${d}/limiter.ts`))] },
  effect: async d => { const {extractEffect: f} = await import('./effect.ts'), effect = await import('effect'); return [f(readAdv(`${d}/limiter.ts`, 'utf8'), {file: `${d}/limiter.ts`, entry: 'make', effect}), f(url(`${d}/limiter.ts`))] },
  xstate: async d => { const {extractXState: f} = await import('./extract.ts'), xstate = await import('xstate'); return [f(readAdv(`${d}/counter.ts`, 'utf8'), {file: `${d}/counter.ts`, entry: 'counter', xstate}), f(url(`${d}/counter.ts`))] },
}
for (const [lang, way] of Object.entries(WAYS)) {
  (TOOLS[lang]!() ? test : test.skip)(`${lang}: one way in, a URL and nothing else read the rule the call as it was reads`, async () => {
    const [was, now] = await way(files(CASES[lang]!.files, CASES[lang]!.modules))
    if (!was.ok) throw new Error(`refused: ${JSON.stringify(was.refusals)}`)
    expect(now.ok).toBe(true)
    expect(now.source).toBe(was.source)
    expect(JSON.stringify(now.rule!.machine)).toBe(JSON.stringify(was.rule!.machine))
  }, 600_000)
}

test('the forms a law is stated in, and the expression syntax', () => {
  const text = [
    '# gdp: law a: x <= 1', '// gdp: law b: x >= old(x)', '-- gdp: law c: not failed', '/* gdp: law d: x == 1 */',
    '@GdpLaw("e: x != \\"s\\"")', '@gdp.law("f: x < 2")', '@gdp_law "g: x > 0"', '#[doc = "gdp: law h: x <= y + 1"]',
    'x = 1  # not a law', '# gdp: skip',
  ].join('\n')
  expect(lawsIn(text, 'f').map(l => `${l.name}|${l.expr}|${l.line}`)).toEqual(['a|x <= 1|1', 'b|x >= old(x)|2', 'c|not failed|3', 'd|x == 1|4', 'e|x != "s"|5', 'f|x < 2|6', 'g|x > 0|7', 'h|x <= y + 1|8'])
  for (const e of ['a and b or not c', 'x <= y + 2 * z implies failed', 'forall k in m: m[k].spent <= m[k].limit', 'cache["hits:" + s] > 0', 'cache[f"hits:{s}"] > 0',
    'team.max_budget is not None', 'k not in m', 'mode == :closed', 'old(x) - 1 >= before.y', 'get_spend(...) >= 0', 'min(a, b) <= max(a, b)', 'x ≤ y ∧ ¬p → q', 'l->count == old(l->count) + 1']) expect(() => parse(e)).not.toThrow()
  expect(() => parse('x <= ')).toThrow()
  expect(() => parse('x <= 1.5')).toThrow(/whole/)
})

test('a law is known by its name, after.x and before.x are the view of a step, and what isn\'t read is refused', async () => {
  const dir = files({'w.ts': `
export class W {
  n = 0
  // gdp: law up: after.n >= before.n
  // gdp: law twice: n >= 0
  // gdp: law twice: n >= 1
  // gdp: law no expression
  // gdp: law a call with arguments: f(n) >= 0
  // gdp: law a key by a method: this.m.get(1) >= 0
  inc(): void { this.n++ }
}
`})
  const {rules, exit} = await check([`${dir}/w.ts`], {ms: 2000, propose: false})
  const v = Object.fromEntries(rules[0]!.laws.map(l => [`${l.name}@${l.where}`, `${l.verdict}: ${l.why ?? ''}`]))
  expect(v['up@w.ts:4']).toMatch(/^proven/)
  expect(v['twice@w.ts:5']).toMatch(/not read: a law of this name is stated twice/)
  expect(v['twice@w.ts:6']).toMatch(/not read: a law of this name is stated twice/)
  expect(v['no expression@w.ts:7']).toMatch(/not read: .*<name>: <expr>/)
  expect(v['a call with arguments@w.ts:8']).toMatch(/not read: no f/)
  expect(v['a key by a method@w.ts:9']).toMatch(/not read: no this\.m/)
  expect(v['a call with arguments@w.ts:8']).not.toMatch(/write the key/)
  expect(exit).toBe(2)
})

test('standalone scalar mode is explicit through CLI and gdp.toml', async () => {
  const source = `import type {Code} from './types';
const pick = (x: boolean | undefined) => x ? 8 : 2;
// gdp: law finite answer: result == 2 or result == 8
export function decide(n: Code, x: boolean | undefined) { return pick(x); }`
  const dir = files({'decision.ts': source, 'types.ts': 'export type Code = -3 | 9;'})
  const result = await check([`${dir}/decision.ts`], {entry: 'decide', mode: 'standalone', ms: 2000, propose: false})
  expect({exit: result.exit, rules: result.rules}).toMatchObject({exit: 0, rules: [{ok: true}]})
  expect(result.rules[0]!.laws.map(l => l.verdict)).toEqual(['proven'])
  expect(result.rules[0]!.names.find(n => n.code === 'result')?.none).toBeDefined()
  expect(result.rules[0]!.notes.join(' ')).toContain('declared numeric input domain n: -3, 9')
  const noMode = await check([`${dir}/decision.ts`], {entry: 'decide', ms: 2000, propose: false})
  expect(noMode.rules[0]!.ok).toBe(false)
  writeFileSync(`${dir}/gdp.toml`, '[rules.decide]\nmode = "standalone"\n')
  const configured = await check([`${dir}/decision.ts`], {entry: 'decide', ms: 2000, propose: false})
  expect(configured.rules[0]!.ok).toBe(true)
  const proc = spawnSync('bun', [new URL('./cli.ts', import.meta.url).pathname, 'check', `${dir}/decision.ts`, '--entry', 'decide', '--mode', 'standalone', '--no-propose', '--json'], {encoding: 'utf8'})
  expect(proc.status).toBe(0)
  expect(JSON.parse(proc.stdout).rules[0].ok).toBe(true)
})

test('disabled source replay is explicitly unchecked through the CLI API and TOML', async () => {
  const dir = files({'decision.ts': '// gdp: law identity: result == enabled\nexport function decide(enabled: boolean): boolean { return enabled; }'})
  const target = `${dir}/decision.ts`, common = {entry: 'decide', mode: 'standalone' as const, ms: 2000, propose: false}
  const api = await check([target], {...common, check: {runs: 0, states: 0, probes: false}})
  expect(api.exit).toBe(2)
  expect(api.rules[0]!.laws[0]).toMatchObject({verdict: 'unknown', translation: 'unchecked'})
  expect(api.rules[0]!.laws[0]!.why).toContain('unchecked')
  const disabledLaw = await check([target], {...common, check: {lawCrossCheck: false}})
  expect(disabledLaw.exit).toBe(2)
  expect(disabledLaw.rules[0]!.laws[0]).toMatchObject({verdict: 'unknown', translation: 'unchecked'})
  writeFileSync(`${dir}/gdp.toml`, '[check]\nruns = 0\nstates = 0\nprobes = false\n')
  const proc = spawnSync('bun', [new URL('./cli.ts', import.meta.url).pathname, 'check', target, '--entry', 'decide', '--mode', 'standalone', '--no-propose', '--json'], {encoding: 'utf8'})
  expect(proc.status).toBe(2)
  expect(JSON.parse(proc.stdout).rules[0].laws[0]).toMatchObject({verdict: 'unknown', translation: 'unchecked'})
})

test('standalone CLI reports exhaustive native source-law coverage by default', async () => {
  const dir = files({'decision.ts': '// gdp: law identity: result == enabled\nexport function decide(enabled: boolean): boolean { return enabled; }'})
  const result = await check([`${dir}/decision.ts`], {entry: 'decide', mode: 'standalone', ms: 2000, propose: false})
  expect(result.exit).toBe(0)
  expect(result.rules[0]!.laws[0]).toMatchObject({verdict: 'proven', translation: 'exhaustive'})
  expect(result.rules[0]!.laws[0]!.translationChecks).toBeGreaterThanOrEqual(2)
})

test('standalone CLI accounts for every annotated function in a file', async () => {
  const dir = files({'choices.ts': `
// gdp: law route controls permission: result.allowed implies route == "north"
export function permit(route: "north" | "south"): {allowed: boolean} { return {allowed: route === "north"}; }
// gdp: law release clears the result: release implies result is null
export function hold(release: boolean): "hold" | null { if (release) return null; return "hold"; }
`})
  const result = await check([`${dir}/choices.ts`], {mode: 'standalone', ms: 2000, propose: false})
  expect(result.exit).toBe(0)
  expect(result.rules).toHaveLength(2)
  expect(result.rules.every(r => r.ok)).toBe(true)
  expect(result.rules.flatMap(r => r.laws.map(l => l.verdict))).toEqual(['proven', 'proven'])
  // An explicit entry does not silently drop another function's stated laws.
  const partial = await check([`${dir}/choices.ts`], {entry: 'permit', mode: 'standalone', ms: 2000, propose: false})
  expect(partial.exit).toBe(2)
  expect(partial.rules.some(r => r.laws.some(l => l.verdict === 'not read'))).toBe(true)
})

test('gdp.toml, pyproject.toml\'s [tool.gdp] and package.json\'s "gdp": the options of every rule and of one', async () => {
  const {configFor, toml} = await import('./cli.ts')
  expect(toml('failures = "kept" # all\n[rules.H]\nmethods = ["a", \'b\']\nstores.c.attrs = {"d.e" = "None", n = 3}\n[rules."x.y"]\nstrict = true\n'))
    .toEqual({failures: 'kept', rules: {H: {methods: ['a', 'b'], stores: {c: {attrs: {'d.e': null, n: 3}}}}, 'x.y': {strict: true}}})
  expect(() => toml('x = [1,\n2]')).toThrow(/can't read/)
  const py = files({'pyproject.toml': '[project]\nname = "p"\ndeps = [\n  "a",\n]\n[tool.gdp]\nfailures = "kept"\n[tool.gdp.rules.H]\nmethods = ["hit"]\n[tool.other]\nx = 1\n', 'src/m.py': ''})
  expect(configFor(`${py}/src`)).toMatchObject({all: {failures: 'kept'}, rules: {H: {methods: ['hit']}}})
  const js = files({'package.json': '{"name": "p", "gdp": {"onError": "discard", "rules": {"W": {"methods": ["inc"]}}}}', 'src/w.ts': ''})
  expect(configFor(`${js}/src`)).toMatchObject({all: {onError: 'discard'}, rules: {W: {methods: ['inc']}}})
  // A missing native store cell is None, not the model's implicit zero.
  const cell = 'cache["hits:" + session]', before = `old(${cell})`
  const increment = `(${before} is None and ${cell} == 1) or (${before} is not None and ${cell} == ${before} + 1)`
  // (a rule's options from gdp.toml: SessionLimit's request and its kept failure)
  const source = `
class SessionLimit:
    def __init__(self, cache, limit: int):
        self.cache = cache
        self.limit = limit

    # gdp: law each hit counts one: ${increment}
    async def hit(self, session: str) -> None:
        key = f"hits:{session}"
        n = await self.cache.get(key)
        n = (n or 0) + 1
        await self.cache.set(key, n)
        if n > self.limit:
            raise RuntimeError("over the limit")
`
  const config = '[rules.SessionLimit]\nfailures = "kept"\n'
  const dir = files({'s.py': source, 'gdp.toml': config})
  if (!TOOLS.python!()) return
  const result = await check([`${dir}/s.py`], {ms: 3000, propose: false})
  expect(result.exit).toBe(0)
  sampledProofs(result.rules[0]!.laws)
  // The old expression must now be rejected by actual native evaluation, not
  // pass because a symbolic map supplied zero for a missing source value.
  const bad = files({'s.py': source.replace(increment, `${cell} == ${before} + 1`), 'gdp.toml': config})
  const refused = await check([`${bad}/s.py`], {ms: 3000, propose: false})
  expect(refused.exit).toBe(2)
  const law = refused.rules[0]!.laws[0]!
  expect(law).toMatchObject({verdict: 'not read', translation: 'error', kernelProven: true})
  expect(law.translationChecks).toBeGreaterThan(0)
  expect(law.translationWitness).toMatchObject({failed: true})
  expect(law.cert).toBeUndefined()
})

// The environment (core/system.ts's inEnv): a `gdp: env` comment over the class, or env in gdp.toml, runs every call at
// once at its isolation level; the same law proven atomic, broken under read committed by two calls' lost update.
test('gdp: env and gdp.toml\'s env: the law of every call at once', async () => {
  const code = (env: string) => `
${env}class SessionLimit:
    def __init__(self, cache, limit: int):
        self.cache = cache
        self.limit = limit

    # gdp: law each hit counts one: cache["hits:" + session] == old(cache["hits:" + session]) + 1
    async def hit(self, session: str) -> None:
        key = f"hits:{session}"
        n = await self.cache.get(key)
        n = (n or 0) + 1
        await self.cache.set(key, n)
        if n > self.limit:
            raise RuntimeError("over the limit")
`
  if (!TOOLS.python!()) return
  const tagged = files({'s.py': code('# gdp: env read committed, keys expire\n'), 'gdp.toml': '[rules.SessionLimit]\nfailures = "kept"\n'})
  const a = (await check([`${tagged}/s.py`], {ms: 5000, propose: false})).rules[0]!
  expect(a.env!.map(e => e.split(':')[0])).toEqual(['read committed', 'keys expire'])
  unchecked(a.laws[0]!, false)
  const toml = files({'s.py': code(''), 'gdp.toml': '[rules.SessionLimit]\nfailures = "kept"\nenv = "serializable"\n'})
  const b = (await check([`${toml}/s.py`], {ms: 5000, propose: false})).rules[0]!
  expect(b.env!.length).toBe(1)
  unchecked(b.laws[0]!, true)
  const bad = (await check([`${toml}/s.py`], {ms: 5000, propose: false, env: 'eventual'})).rules[0]!
  expect(bad.laws[0]!.verdict).toBe('not read')
})

// A call's flow and its leases (core/system.ts's inEnv): "at most one call between acquire and release" over a lock
// whose release checks no owner, refuted by the run where a lease runs out (keys expire) and is proven without
// expiry; an effect (a charge, gdp: effect) at most once per key, under each isolation level.
test('flows, leases and effects: at most one call between, keys that expire, a charge made once', async () => {
  if (!TOOLS.python!()) return
  const lock = files({'pkg/__init__.py': '', 'pkg/store.py': 'cache = None\n', 'pkg/lock.py': `from pkg.store import cache


class Locked(Exception):
    pass


# gdp: env keys expire, acquire then release
class Lock:
    # gdp: law one holder at a time: at most one call between acquire and release
    def __init__(self, key, timeout=32):
        self.key = f"lock:{key}"
        self.timeout = timeout

    def acquire(self):
        if not cache.set(self.key, value=True, timeout=self.timeout, nx=True):
            raise Locked

    def release(self):
        return cache.delete(self.key)
`, 'pkg/gdp.toml': '[rules.Lock]\nfailures = "kept"\nstores.cache = {}\ntypes = {key = "str"}\n', 'pyproject.toml': '[project]\nname = "x"\n'})
  const a = (await check([`${lock}/pkg/lock.py`], {ms: 8000, propose: false})).rules[0]!
  unchecked(a.laws[0]!, false)
  const b = (await check([`${lock}/pkg/lock.py`], {ms: 8000, propose: false, env: 'acquire then release'})).rules[0]!
  unchecked(b.laws[0]!, true)
  const pay = files({'pay.py': `class Payments:
    def __init__(self, cache, gateway):
        self.cache = cache
        self.gateway = gateway

    # gdp: law an order is charged at most once: at most one call between pay and pay
    def pay(self, order: str, amount: int) -> None:
        if self.cache.get(f"paid:{order}") is not None:
            return
        self.gateway.charge(order, amount)  # gdp: effect
        self.cache.set(f"paid:{order}", 1)
`, 'gdp.toml': '[rules.Payments]\nfailures = "kept"\nstores = {cache = {}, gateway = {}}\n'})
  for (const env of ['atomic', 'read committed', 'keys expire']) {
    const result = await check([`${pay}/pay.py`], {ms: 8000, propose: false, env})
    expect(result.exit).toBe(2)
    unchecked(result.rules[0]!.laws[0]!, env === 'atomic')
  }
})

// The adversarial round's Java shapes (research/langs/adversarial: j01, j03, j04, a dependency handed `this`): the CLI
// reports each rule refused and its law not read, never proven.
;(TOOLS.java!() ? test : test.skip)('the CLI refuses a dependency given the rule\'s state (the adversarial j01, j03, j04)', async () => {
  for (const id of ['j01', 'j03', 'j04']) {
    const src = readAdv(new URL(`../research/langs/adversarial/${id}/Meter.java`, import.meta.url).pathname, 'utf8')
    const dir = files({'Meter.java': src.replace(/^public class Meter \{/m, '// gdp: law n stays zero: n == 0\npublic class Meter {')})
    const {rules, exit} = await check([`${dir}/Meter.java`], {ms: 3000, propose: false, check: {runs: 30, depth: 6, states: 60}})
    expect(rules.length).toBe(1)
    expect(rules[0]!.ok).toBe(false)
    expect(rules[0]!.refusals.map(r => r.what).join('; ')).toMatch(/given the rule's state/)
    expect(rules[0]!.laws.every(l => l.verdict !== 'proven')).toBe(true)
    expect(exit).toBe(2)
  }
}, 180_000)

// Every constructor is a separate checked scope, including a constructor that breaks a stated law.
;(TOOLS.java!() ? test : test.skip)('Java constructor alternatives keep sampled proofs and broken starts', async () => {
  const dir = files({'Counter.java': `// gdp: law n nonnegative: n >= 0
public class Counter {
  private int n;
  public Counter() { n = 0; }
  public Counter(boolean negative) { n = -1; }
  public void tick() { n = 0; }
}`})
  const result = await check([`${dir}/Counter.java`], {ms: 3000, propose: false, check: {runs: 30, depth: 6, states: 60}})
  expect(result.rules.length).toBe(2)
  expect(new Set(result.rules.map(r => r.ctor))).toEqual(new Set(['()', '(boolean)']))
  for (const r of result.rules) {
    expect(r.entry).toBe('Counter')
    expect(r.ok).toBe(true)
    expect(r.checked).toContain('requests from the start')
    expect(r.laws.length).toBe(1)
  }
  // Each constructor's restored native journal has its own proof or initial-state counterexample.
  sampledProof(result.rules.find(r => r.ctor === '()')!.laws[0]!)
  const negative = result.rules.find(r => r.ctor === '(boolean)')!.laws[0]!
  sampledBreak(negative)
  expect(negative.run![0]).toContain('negative = true')
  expect(result.exit).toBe(1)
  const printed = spawnSync(process.execPath, [new URL('./cli.ts', import.meta.url).pathname, 'check', `${dir}/Counter.java`, '--json', '--no-propose', '--ms', '3000'], {encoding: 'utf8'})
  expect(printed.status).toBe(1)
  const json = JSON.parse(printed.stdout) as {rules: {ctor?: string}[]}
  expect(new Set(json.rules.map(r => r.ctor))).toEqual(new Set(['()', '(boolean)']))
  writeFileSync(`${dir}/gdp.toml`, '[rules.Counter]\nctor = "()"\n')
  const selected = await check([`${dir}/Counter.java`], {ms: 3000, propose: false})
  expect(selected.rules.length).toBe(1)
  sampledProofs(selected.rules[0]!.laws)
  expect(selected.exit).toBe(0)
})
;(TOOLS.java!() ? test : test.skip)('constructor variants retain their scopes with sampled native journals', async () => {
  const dir = files({'Counter.java': `// gdp: law n stays zero: n == 0
public class Counter {
  private int n;
  public Counter() { n = 0; }
  public Counter(boolean ignored) { n = 0; }
  public void tick() { n = 0; }
}`})
  const result = await check([`${dir}/Counter.java`], {ms: 3000, propose: false, cert: `${dir}/certs`})
  expect(result.rules.length).toBe(2)
  expect(new Set(result.rules.map(r => r.ctor))).toEqual(new Set(['()', '(boolean)']))
  expect(result.exit).toBe(0)
  for (const r of result.rules) sampledProofs(r.laws, true)
})
;(TOOLS.java!() ? test : test.skip)('a supported Java constructor never hides an unread constructor', async () => {
  const dir = files({'Counter.java': `// gdp: law n nonnegative: n >= 0
  public class Counter {
    private int n;
    public Counter() { n = 0; }
    public Counter(int[] values) { n = values.length; }
    public void tick() { n = 0; }
  }`})
  const result = await check([`${dir}/Counter.java`], {ms: 3000, propose: false})
  expect(result.rules.length).toBe(2)
  expect(result.rules.some(r => r.ok)).toBe(true)
  expect(result.rules.some(r => !r.ok)).toBe(true)
  expect(result.rules.every(r => r.laws.length === 1)).toBe(true)
  expect(result.rules.find(r => !r.ok)!.laws[0]!.verdict).toBe('not read')
  expect(result.exit).toBe(2)
})
;(TOOLS.swift!() ? test : test.skip)('Swift initializers each keep their own starts and class laws', async () => {
  const dir = files({'Meter.swift': `// gdp: law n nonnegative: n >= 0
struct Meter {
  var n: Int
  init() { n = 0 }
  init(negative: Bool) { n = -1 }
  mutating func tick() { n = 0 }
}`})
  const result = await check([`${dir}/Meter.swift`], {ms: 3000, propose: false, check: {runs: 30, depth: 6, states: 60}})
  expect(result.rules.length).toBe(2)
  expect(new Set(result.rules.map(r => r.ctor))).toEqual(new Set(['()', '(negative: Bool)']))
  for (const r of result.rules) { expect(r.ok).toBe(true); expect(r.checked).toContain('requests from the start') }
  sampledProof(result.rules.find(r => r.ctor === '()')!.laws[0]!)
  const negative = result.rules.find(r => r.ctor === '(negative: Bool)')!.laws[0]!
  sampledBreak(negative)
  expect(negative.run![0]).toContain('negative = true')
  expect(result.exit).toBe(1)
})

;(TOOLS.swift!() ? test : test.skip)('a supported Swift initializer never hides a failable alternative or its law', async () => {
  const dir = files({'Meter.swift': `// gdp: law n nonnegative: n >= 0
struct Meter {
  var n: Int
  init() { n = 0 }
  init?(valid: Bool) { if !valid { return nil }; n = 0 }
  mutating func tick() { n = 0 }
}`})
  const result = await check([`${dir}/Meter.swift`], {ms: 3000, propose: false})
  expect(new Set(result.rules.map(r => r.ctor))).toEqual(new Set(['()', '(valid: Bool)']))
  expect(result.rules.find(r => r.ctor === '()')!.ok).toBe(true)
  const refused = result.rules.find(r => r.ctor === '(valid: Bool)')!
  expect(refused.ok).toBe(false)
  expect(refused.refusals.map(r => r.what).join('; ')).toContain('failable initializer')
  expect(refused.laws[0]!.verdict).toBe('not read')
  expect(result.exit).toBe(2)
})

// Color: only on a terminal; piped, with --json, NO_COLOR (any value) or TERM=dumb plain; FORCE_COLOR on. Uncolored, the
// text is what it was, byte for byte (the colored text less its escapes).
test('color on a terminal only, NO_COLOR over a terminal, FORCE_COLOR on, and the same text without it', () => {
  expect(colors({}, true)).toBe(true)
  expect(colors({}, false)).toBe(false)
  expect(colors({NO_COLOR: ''}, true)).toBe(false)
  expect(colors({NO_COLOR: '1'}, true)).toBe(false)
  expect(colors({TERM: 'dumb'}, true)).toBe(false)
  expect(colors({FORCE_COLOR: '1'}, false)).toBe(true)
  expect(colors({FORCE_COLOR: '0'}, true)).toBe(true)
  expect(colors({FORCE_COLOR: '0', NO_COLOR: '1'}, true)).toBe(false)
  expect(colors({FORCE_COLOR: '1'}, true, true)).toBe(false)
  const dir = files({'wallet.ts': `export class Wallet {
  balance = 0
  // gdp: law a debit never overdraws: balance >= 0
  debit(x: number): boolean { if (x <= 0) throw new Error('positive'); if (x > this.balance) return false; this.balance -= x; return true }
  // gdp: law a credit adds one more: balance == old(balance) + x + 1
  credit(x: number): void { if (x <= 0) throw new Error('positive'); this.balance += x }
}
`})
  const env = Object.fromEntries(Object.entries(process.env).filter(([k]) => !['NO_COLOR', 'FORCE_COLOR'].includes(k)))
  const run = (more: Record<string, string>, ...flags: string[]) => spawnSync('bun', [new URL('./cli.ts', import.meta.url).pathname, 'check', `${dir}/wallet.ts`, '--no-propose', ...flags], {env: {...env, ...more}, encoding: 'utf8'})
  const piped = run({}), forced = run({FORCE_COLOR: '1'}), json = run({FORCE_COLOR: '1'}, '--json')
  expect(piped.status).toBe(1)
  expect(piped.stdout).not.toContain('\x1b[')
  expect(piped.stdout).toContain('    proven   a debit never overdraws  (wallet.ts:3)\n')
  expect(piped.stdout).toContain('    broken   a credit adds one more  (wallet.ts:5)\n')
  expect(piped.stdout).toContain('1 of 2 stated laws proven, 1 broken, 0 unknown, 0 not read\n')
  expect(forced.stdout).toContain('\x1b[32mproven\x1b[0m   a debit never overdraws  \x1b[2m(wallet.ts:3)\x1b[0m')
  expect(forced.stdout).toContain('\x1b[31mbroken\x1b[0m')
  expect(forced.stdout).toContain('\x1b[32m1\x1b[0m of 2 stated laws proven, \x1b[31m1\x1b[0m broken')
  expect(forced.stdout.split('\x1b').map((p, i) => (i ? p.replace(/^\[\d+m/, '') : p)).join('')).toBe(piped.stdout)
  expect(json.stdout).not.toContain('\x1b[')
}, 180_000)


// Two classes of one Python file with no bases (`class X:`), each its laws: a field named `state` read bare, a set read
// before the step (`k in old(s)`); a variant that breaks one comes back broken with its run.
;(TOOLS.python!() ? test : test.skip)('the CLI on two classes with no bases: their laws by class, a field named state, k in old(s)', async () => {
  const dir = files({'fate.py': `
from typing import Literal


class Fate:
    # gdp: law modal only after tries strikes: state != "modal" or fails >= tries

    def __init__(self, tries: int):
        if tries < 1:
            raise ValueError("tries")
        self.tries = tries
        self.state: Literal["queued", "placed", "modal"] = "queued"
        self.fails = 0
        self.vm = ""
        self.avoid: set[str] = set()

    def place(self, vm: str) -> None:
        if self.state == "queued":
            self.state = "placed"
            self.vm = vm

    # gdp: law one strike per VM: fails == old(fails) or vm not in old(avoid)
    def failed(self, vm: str) -> None:
        if self.state != "placed" or self.vm != vm:
            return
        self.state = "queued"
        if vm in self.avoid:
            return
        self.avoid.add(vm)
        self.fails += 1
        if self.fails >= self.tries:
            self.state = "modal"


class Counter:
    # gdp: law at most cap: n <= cap

    def __init__(self, cap: int):
        if cap < 0:
            raise ValueError("cap")
        self.cap = cap
        self.n = 0

    def hit(self) -> None:
        if self.n < self.cap:
            self.n += 1
`})
  const {rules, exit} = await check([`${dir}/fate.py`], {ms: 5000, propose: false})
  expect(rules.map(r => [r.entry, r.laws.map(l => [l.name, l.verdict])])).toEqual([
    ['Fate', [['modal only after tries strikes', 'proven'], ['one strike per VM', 'proven']]], ['Counter', [['at most cap', 'proven']]]])
  // Typed native set snapshots admit both scalar and membership laws, with real checks.
  sampledProofs(rules[0]!.laws)
  sampledProof(rules[1]!.laws[0]!)
  expect(exit).toBe(0)
  // (the strike charged whatever VM: the law about distinct VMs broken, with its run)
  writeFileSync(`${dir}/fate.py`, readAdv(`${dir}/fate.py`, 'utf8').replace('        if vm in self.avoid:\n            return\n', ''))
  const b = await check([`${dir}/fate.py`], {ms: 5000, propose: false})
  const law = b.rules[0]!.laws.find(l => l.name === 'one strike per VM')!
  sampledBreak(law)
  expect(law.run!.at(-1)).toContain('failed(')
  expect(b.exit).toBe(1)
}, 180_000)

;(TOOLS.python!() ? test : test.skip)('Python set laws refuse mixed Boolean and integer key semantics', async () => {
  // A constant positive key keeps the machine supported; an unconstrained int would be refused first.
  const source = `class IntSet:
    # gdp: law Integer membership is observed: 1 not in members
    def __init__(self):
        self.members: set[int] = set()

    def add(self) -> None:
        self.members.add(1)
`
  const dir = files({'sets.py': source})
  const options = {ms: 5000, propose: false, check: {runs: 4, depth: 2, states: 8}}
  const integer = await check([`${dir}/sets.py`], options)
  expect(integer.rules[0]!.ok).toBe(true)
  expect(integer.rules[0]!.refusals).toEqual([])
  sampledBreak(integer.rules[0]!.laws[0]!)
  expect(integer.exit).toBe(1)
  writeFileSync(`${dir}/sets.py`, source.replace('Integer membership is observed: 1 not in members', 'Boolean membership is not an integer key: true not in members'))
  const result = await check([`${dir}/sets.py`], options)
  const rule = result.rules.find(r => r.entry === 'IntSet')!
  expect(rule.ok).toBe(true)
  expect(rule.refusals).toEqual([])
  const law = rule.laws.find(l => l.name === 'Boolean membership is not an integer key')!
  expect(law.verdict).toBe('not read')
  expect(law.why).toBe('a cond where a number is read')
  expect(law.cert).toBeUndefined()
  expect(law.run).toBeUndefined()
  expect(law.translationChecks).toBeUndefined()
  expect(result.exit).toBe(2)
}, 30000)

// A law about an argument the code ignores (the bug is that it does): the argument kept in the rule, the law broken.
;(TOOLS.python!() ? test : test.skip)('the CLI on a law reading an argument the code ignores: broken, with its run', async () => {
  const dir = files({'waits.py': `
class Waits:
    def __init__(self):
        self.fails = 0

    # gdp: law a wait counts only where a start failed: fails == old(fails) or start_failed
    def waited(self, start_failed: bool) -> None:
        self.fails += 1
`})
  const {rules, exit} = await check([`${dir}/waits.py`], {ms: 5000, propose: false})
  // The restored journal admits this sampled break; this frontend exposes the run but no separate replay receipt.
  sampledBreak(rules[0]!.laws[0]!)
  expect(rules[0]!.laws[0]!.run!.at(-1)).toContain('start_failed=false')
  expect(exit).toBe(1)
}, 180_000)

// from = "any": a law proven only with an invariant the search finds holds from the start, not from every state the laws
// allow; stated beside it, the invariant makes the two one inductive set, proven from any state.
test('a sampled but unknown TypeScript invariant fails the CLI closed', async () => {
  const source = `// gdp: law b within 3: b <= 3
export class Mirror {
  a = 0;
  b = 0;
  hit(): void { if (this.a < 3) this.a += 1; this.b = this.a; }
}
`
  const dir = files({'mirror.ts': source}), target = `${dir}/mirror.ts`
  const result = await check([target], {ms: 5000, propose: false, from: 'any'})
  expect(result.rules[0]!.laws).toHaveLength(1)
  const law = result.rules[0]!.laws[0]!
  expect(law).toMatchObject({kind: 'law', verdict: 'unknown', translation: 'sampled'})
  expect(law.translationChecks).toBeGreaterThan(0)
  expect(law.run).toBeUndefined()
  expect(law.replayed).toBeUndefined()
  expect(law.cert).toBeUndefined()
  expect(result.exit).toBe(2)
  const printed = spawnSync(process.execPath, [new URL('./cli.ts', import.meta.url).pathname, 'check', target, '--from', 'any', '--json', '--no-propose', '--ms', '5000'], {encoding: 'utf8'})
  expect(printed.status).toBe(2)
  expect(JSON.parse(printed.stdout).exit).toBe(2)
  // Stating the required invariant closes the proof, rather than forcing every check to fail.
  writeFileSync(target, source.replace('export class', '// gdp: law a within 3: a <= 3\nexport class'))
  const complete = await check([target], {ms: 5000, propose: false, from: 'any'})
  sampledProofs(complete.rules[0]!.laws)
  expect(complete.exit).toBe(0)
}, 180_000)

const mirrorCode = (helper: boolean) => `
class Mirror:
    # gdp: law b within 3: b <= 3
${helper ? '    # gdp: law a within 3: a <= 3\n' : ''}
    def __init__(self):
        self.a = 0
        self.b = 0

    def hit(self) -> None:
        if self.a < 3:
            self.a += 1
        self.b = self.a
`
;(TOOLS.python!() ? test : test.skip)('the CLI from any state: a law needing an invariant refuted from a state alone, proven with it stated', async () => {
  const dir = files({'mirror.py': mirrorCode(false), 'gdp.toml': 'from = "any"\n'})
  const a = await check([`${dir}/mirror.py`], {ms: 5000, propose: false})
  // (true from the start, not inductive alone: unknown, the law it needs said)
  expect(a.rules[0]!.laws.map(l => l.verdict)).toEqual(['unknown'])
  // An unknown from=any law must still cause the CLI to fail closed.
  expect(a.exit).toBe(2)
  // The reachable proof has native samples, but is not an any-state proof.
  expect(a.rules[0]!.laws[0]).toMatchObject({verdict: 'unknown', translation: 'sampled'})
  expect(a.rules[0]!.laws[0]!.translationChecks).toBeGreaterThan(0)
  expect(a.rules[0]!.laws[0]!.run).toBeUndefined()
  expect(a.rules[0]!.laws[0]!.replayed).toBeUndefined()
  expect(a.rules[0]!.laws[0]!.cert).toBeUndefined()
  const reach = await check([`${dir}/mirror.py`], {ms: 5000, propose: false, from: 'reachable'})
  sampledProofs(reach.rules[0]!.laws)
  expect(reach.exit).toBe(0)
  writeFileSync(`${dir}/mirror.py`, mirrorCode(true))
  const b = await check([`${dir}/mirror.py`], {ms: 5000, propose: false})
  sampledProofs(b.rules[0]!.laws)
  expect(b.exit).toBe(0)
  expect(b.rules[0]!.laws.every(l => l.from === 'any')).toBe(true)
}, 180_000)

// Candidate verdicts cannot mask stated-law precedence, even when target order is reversed.
;(TOOLS.python!() ? test : test.skip)('the CLI prioritizes mixed stated verdicts over review-only candidates', async () => {
  const fixtures = new URL('../.github/fixtures/security-action/', import.meta.url).pathname
  const candidate = `${fixtures}candidate.ts`, broken = `${fixtures}stated-broken.ts`
  const source = readAdv(candidate, 'utf8')
  const unread = source.replace('  hit(', '  // gdp: law missing identity: value != old(value) implies administrator\n  hit(')
  expect(unread).not.toBe(source)
  const dir = files({'mirror.py': mirrorCode(false), 'not-read.ts': unread, 'gdp.toml': 'from = "any"\n'})
  const unknown = `${dir}/mirror.py`, notRead = `${dir}/not-read.ts`
  for (const row of [
    {targets: [unknown, candidate], verdicts: ['unknown'], exit: 2},
    {targets: [notRead, unknown, candidate], verdicts: ['not read', 'unknown'], exit: 2},
    {targets: [notRead, unknown, broken, candidate], verdicts: ['broken', 'not read', 'unknown'], exit: 2},
    {targets: [candidate, broken, unknown, notRead], verdicts: ['broken', 'not read', 'unknown'], exit: 2},
  ] satisfies {targets: string[], verdicts: ('broken' | 'not read' | 'unknown')[], exit: 0 | 1 | 2}[]) {
    const result = await check(row.targets, {ms: 5000, propose: false, security: true})
    expect(result.rules.every(r => r.ok)).toBe(true)
    expect(result.rules.flatMap(r => r.laws.map(l => l.verdict)).sort()).toEqual(row.verdicts)
    expect(result.exit).toBe(row.exit)
    const candidateOnly = result.rules.find(r => r.file.endsWith('/candidate.ts'))
    expect(candidateOnly?.laws).toEqual([])
    expect(candidateOnly?.security?.some(l => l.verdict === 'broken')).toBe(true)
    expect(result.rules.flatMap(r => r.security ?? []).every(l => l.review === 'required')).toBe(true)
  }
}, 180_000)

// Laws of "eventually" in the code's comments: `<from> leads to <to> by <rank> via [<cond> ->] <method>(<arg> = <value>)`,
// an episode of the class (a subclass whose requests gdp.toml names) where other requests would undo the progress.
;(TOOLS.python!() ? test : test.skip)('the CLI on laws of "eventually": proven with their rank and helpful requests, not where a step undoes it', async () => {
  const dir = files({'retry.py': `
from typing import Literal


class Retry:
    # gdp: law a waiting job ends: state == "waiting" leads to state != "waiting" by tries - fails via fail(boat = true)

    def __init__(self, tries: int):
        if tries < 1:
            raise ValueError("tries")
        self.tries = tries
        self.fails = 0
        self.state: Literal["waiting", "done", "gave_up"] = "waiting"

    def fail(self, boat: bool) -> None:
        if self.state != "waiting" or not boat:
            return
        self.fails += 1
        if self.fails >= self.tries:
            self.state = "gave_up"

    def finish(self) -> None:
        if self.state == "waiting":
            self.state = "done"


class Resettable(Retry):
    # gdp: law a job of a resettable kind ends: state == "waiting" leads to state != "waiting" by tries - fails via fail(boat = true)
    def reset(self) -> None:
        self.fails = 0
`})
  const {rules} = await check([`${dir}/retry.py`], {ms: 5000, propose: false})
  const v = Object.fromEntries(rules.flatMap(r => r.laws.map(l => [`${r.entry}: ${l.name}`, l.verdict])))
  expect(v['Retry: a waiting job ends']).toBe('unknown')
  unchecked(rules.find(r => r.entry === 'Retry')!.laws[0]!, true)
  expect(v['Resettable: a job of a resettable kind ends']).toBe('unknown')
}, 180_000)


// No law stated is dropped: a class that writes no state is read (its law a decision's); a law on a method is the
// class's even where a module function of its name comes later; one that no rule takes is reported not read, exit 2.
;(TOOLS.python!() ? test : test.skip)('the CLI accounts for every law: a stateless class, a later function of a method\'s name, a law no rule takes', async () => {
  const dir = files({'m.py': `
class Ok:
    def __init__(self):
        self.n = 0

    def hit(self) -> None:
        self.n += 1


class Gate:
    # gdp: law nothing but health answers without the token: health or token_ok or not result
    def allows(self, health: bool, token_ok: bool) -> bool:
        return health or token_ok


class Store:
    def __init__(self):
        self.n = 0

    # gdp: law a made tree was asked for: not result or ok
    def make_tree(self, ok: bool) -> bool:
        if ok:
            self.n += 1
        return ok


def make_tree(tid: str) -> dict:
    return {}


class Spin:
    def __init__(self):
        self.n = 0

    # gdp: law spins stop: n >= 0
    def spin(self) -> None:
        while self.n < 3:
            self.n += 1
`})
  const {rules, exit} = await check([`${dir}/m.py`], {ms: 5000, propose: false})
  const v = Object.fromEntries(rules.flatMap(r => r.laws.map(l => [l.name, [r.entry, l.verdict]])))
  expect(v['nothing but health answers without the token']).toEqual(['Gate', 'proven'])
  sampledProof(rules.find(r => r.entry === 'Gate')!.laws[0]!)
  expect(v['a made tree was asked for']).toEqual(['Store', 'proven'])
  sampledProofs(rules.find(r => r.entry === 'Store')!.laws)
  expect(v['spins stop']![1]).toBe('not read')
  const stated = lawsIn(readAdv(`${dir}/m.py`, 'utf8'), 'm.py').map(l => l.where), told = new Set(rules.flatMap(r => r.laws.map(l => l.where)))
  expect(stated.filter(w => !told.has(w))).toEqual([])
  expect(exit).toBe(2)
}, 180_000)

// A law right above a class statement is the class's (a contract's, a struct's), never its first member's; a type written
// like a call (Solidity's mapping(...)) declares a value, never a function, so it is never an entry; a function's own
// prototype or qualifiers still read as the function. (No toolchain: where each law sits, as the CLI reads it.)
test('a law above a class or contract is the class\'s; a type written like a call is never a function', () => {
  const dir = files({
    'Ledger.sol': `pragma solidity ^0.8.20;
/// gdp: law supply: sum(balances) == totalSupply
contract Ledger {
    mapping(address => uint256) public balances;
    /// gdp: law on a field: totalSupply >= 0
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;
    /// gdp: law never mints: totalSupply == old(totalSupply)
    function transfer(address to, uint256 amount) external { }
}
/// gdp: law down: count >= 0
contract Counter {
    uint256 public count;
    function down() external { count -= 1; }
}`,
    'fate.py': `# gdp: law above: self.n >= 0
@dataclass
class Fate:
    def hit(self) -> None:
        self.n += 1
    # gdp: law last of Fate: self.n <= 9
class Other:
    def go(self) -> None:
        pass
`,
    'Gate.java': `// gdp: law cap: n <= cap
public final class Gate {
    private int n;
    // gdp: law hit: n == old(n) + 1
    Gate(int cap) { this.cap = cap; }
    // gdp: law tick: n >= 0
    int tick(int k) const;
}`,
  })
  const at = (f: string) => scoped(`${dir}/${f}`).map(l => [l.name, l.cls ?? '', l.fn ?? ''])
  expect(at('Ledger.sol')).toEqual([['supply', 'Ledger', ''], ['on a field', 'Ledger', ''], ['never mints', 'Ledger', 'transfer'], ['down', 'Counter', '']])
  expect(at('fate.py')).toEqual([['above', 'Fate', ''], ['last of Fate', 'Fate', '']])
  expect(at('Gate.java')).toEqual([['cap', 'Gate', ''], ['hit', 'Gate', 'Gate'], ['tick', 'Gate', 'tick']])
})

// A start whose constructor arithmetic passes 2^53 - 1 is outside the rule's numbers, as a step past them is: left out of
// the check (and said so), not a refusal of the class.
;(TOOLS.python!() ? test : test.skip)('the CLI on a constructor whose arithmetic may pass 2^53: those starts left out, the class read', async () => {
  const dir = files({'t.py': `
class Tries:
    # gdp: law never past its tries: made <= max_tries or made == 0
    def __init__(self, max_tries: int, max_wait: int, t0: float):
        self.max_tries = max_tries
        self.deadline = t0 + max_wait
        self.made = 0

    def another(self, now: float) -> bool:
        return self.made < self.max_tries and now <= self.deadline

    def never_up(self) -> None:
        if self.made < self.max_tries:
            self.made += 1
`})
  const {rules} = await check([`${dir}/t.py`], {ms: 5000, propose: false})
  expect(rules[0]!.ok).toBe(true)
  sampledProof(rules[0]!.laws[0]!)
}, 180_000)

// What the code names, a law names the same: a field named failed (the keyword yields to it), a module's constant, a
// class found by its statement (never a word of a docstring); a sum it can't take is a law not read, never a crash.
;(TOOLS.python!() ? test : test.skip)('the CLI reads laws in the code\'s names: a field named failed, a module constant, a class not taken from prose; an integer sum read', async () => {
  const dir = files({'n.py': `
LIMIT = 3


class Creation:
    # gdp: law every start boat made no VM for is given back: refunded == failed
    # gdp: law at most LIMIT asks: asks <= LIMIT

    def __init__(self):
        self.failed = 0
        self.refunded = 0
        self.asks = 0

    def made(self, asked: int, got: int) -> None:
        """(the record holds what boat made)"""
        if self.asks < LIMIT:
            self.asks += 1
        if got < asked:
            self.failed += asked - got
            self.refunded += asked - got


class Pending:
    def __init__(self):
        self.pending: dict[str, int] = {}
        self.need = 0

    # gdp: law the need is the pending sum: need == sum(pending)
    def add(self, name: str, slots: int) -> None:
        if name in self.pending:
            return
        self.pending[name] = slots
        self.need += slots
`, 'gdp.toml': 'from = "any"\n'})
  const {rules} = await check([`${dir}/n.py`], {ms: 5000, propose: false})
  const v = Object.fromEntries(rules.flatMap(r => r.laws.map(l => [l.name, [r.entry, l.verdict]])))
  expect(v['every start boat made no VM for is given back']).toEqual(['Creation', 'proven'])
  expect(v['at most LIMIT asks']).toEqual(['Creation', 'proven'])
  const asks = rules.find(r => r.entry === 'Creation')!.laws.find(l => l.name === 'at most LIMIT asks')!
  sampledProof(asks)
  // The source's numeric failed field must shadow the Boolean exception pseudo-value.
  const refund = rules.find(r => r.entry === 'Creation')!.laws.find(l => l.name === 'every start boat made no VM for is given back')!
  sampledProof(refund)
  // (a sum of a map of integers: its positive parts less its negative parts; from any state it needs the laws about them)
  expect(v['the need is the pending sum']![1]).not.toBe('not read')
}, 180_000)

// What supercomputer's rules hit, each read as the code means it: a constant bound to another's name, a field never
// shadowed by another method's argument, a product of factors the path keeps at 0 or above, a comparison with x // k, a
// sum of a map of integers after a step, a function's law never a same-named method's, a class's last law its own, a
// gdp.toml rule only where the file defines it; and from any state, the largest inductive set of laws proven, a law
// outside it said to need one beside it.
;(TOOLS.python!() ? test : test.skip)('the CLI on supercomputer\'s shapes: aliases, shadowing, guarded products, floor division, integer sums, scoping, Houdini', async () => {
  const dir = files({'s.py': `
IDLE = 60
LONG = IDLE


# gdp: law a demand keeps a VM no longer than the idle time: not declared or result <= 60
def release_ttl(declared: bool) -> int:
    if declared:
        return LONG
    return IDLE


# gdp: law a share of a count never exceeds the count: share_pct > 100 or limit <= 0 or result <= limit
def ceiling(share_pct: int, limit: int) -> int:
    if share_pct <= 0 or limit <= 0:
        return 0
    return share_pct * limit // 100


# gdp: law a batch's budget is within the starts left: result <= max(0, left)
def budget(left: int, share_pct: int, cap: int) -> int:
    if share_pct < 0 or cap < 0:
        raise ValueError("at least 0")
    if left <= 0:
        return 0
    k = min(left, max(2, share_pct * left // 100))
    if cap > 0:
        return min(k, cap)
    return k


class Entry:
    def __init__(self):
        self.up = True
        self.lease = "none"
        self.until = 0

    # gdp: law a warm lease never takes a VM about to stop: lease == old(lease) or (up and until > now + 8)
    def lease_warm(self, now: int) -> None:
        if self.up and self.until > now + 8:
            self.lease = "ours"

    def release(self, now: int, up: bool) -> None:
        self.lease = "none"
        self.up = up


class Grow:
    def __init__(self, vms: int):
        self.vms = vms
        self.free = vms

    # gdp: law a step grows by a quarter of the pool at most: result <= 1 or result <= vms // 4
    def grow(self) -> int:
        if self.free <= 0:
            return 0
        k = min(self.free, max(1, self.vms // 4))
        self.free -= k
        return k


class Pending:
    def __init__(self):
        self.pending: dict[str, int] = {}
        self.need = 0

    def add(self, name: str, slots: int) -> None:
        if slots < 0 or name in self.pending:
            return
        self.pending[name] = slots
        self.need += slots

    # gdp: law a row back keeps the need the pending sum: need == sum(pending)
    def back(self, name: str) -> None:
        if name not in self.pending:
            return
        self.need -= self.pending.pop(name)


class Item:
    # gdp: law finished at most once: finishes <= 1
    # gdp: law taken at most once more than lost: runs <= tries + 1

    def __init__(self):
        self.queued = True
        self.runs = 0
        self.tries = 0
        self.finishes = 0

    def take(self) -> None:
        if self.queued:
            self.queued = False
            self.runs += 1

    def lose(self) -> None:
        if not self.queued and self.tries == 0:
            self.tries = 1
            self.queued = True
        elif not self.queued and self.finishes == 0:
            self.finishes = 1


class Holder:
    """Holds the time budgets."""

    def __init__(self):
        self.n = 0

    def hit(self) -> None:
        self.n += 1

    # gdp: law at most one hold a call: n <= old(n) + 1


def hit(x: int) -> int:
    return x
`, 'gdp.toml': 'from = "any"\n[rules.budgets]\n'})
  const {rules} = await check([`${dir}/s.py`], {ms: 8000, propose: false})
  const v = Object.fromEntries(rules.flatMap(r => r.laws.map(l => [l.name, [r.entry, l.verdict]])))
  expect(v['a demand keeps a VM no longer than the idle time']).toEqual(['release_ttl', 'proven'])
  sampledProof(rules.find(r => r.entry === 'release_ttl')!.laws[0]!)
  expect(v['a share of a count never exceeds the count']).toEqual(['ceiling', 'proven'])
  expect(v['a warm lease never takes a VM about to stop']).toEqual(['Entry', 'proven'])
  expect(v["a batch's budget is within the starts left"]).toEqual(['budget', 'proven'])
  expect(v['a step grows by a quarter of the pool at most']).toEqual(['Grow', 'proven'])
  expect(v['finished at most once']).toEqual(['Item', 'proven'])
  // Real native observations admit the Entry clock alongside the scalar laws.
  for (const name of ['release_ttl', 'ceiling', 'budget', 'Grow', 'Entry']) sampledProofs(rules.find(r => r.entry === name)!.laws)
  sampledProof(rules.find(r => r.entry === 'Item')!.laws.find(l => l.name === 'finished at most once')!)
  expect(v['taken at most once more than lost']).toEqual(['Item', 'unknown'])
  const taken = rules.find(r => r.entry === 'Item')!.laws.find(l => l.name === 'taken at most once more than lost')!
  expect(taken).toMatchObject({verdict: 'unknown', translation: 'sampled'})
  expect(taken.translationChecks).toBeGreaterThan(0)
  expect(taken.why).toContain('not inductive')
  expect(taken.run).toBeUndefined()
  expect(taken.replayed).toBeUndefined()
  expect(taken.cert).toBeUndefined()
  expect(v['at most one hold a call']).toEqual(['Holder', 'proven'])
  sampledProofs(rules.find(r => r.entry === 'Holder')!.laws)
  expect(rules.some(r => r.entry === 'budgets')).toBe(false)
  // (a sum of integers after a step: from the start, the search finds the sums' laws; from any state it needs them)
  const reach = await check([`${dir}/s.py`], {ms: 8000, propose: false, from: 'reachable', entry: 'Pending'})
  sampledProofs(reach.rules[0]!.laws)
  // Other entries were not selected; their source laws remain explicitly not read.
  expect(reach.exit).toBe(2)
}, 300_000)

// Every refusal that suggests a fix names one that works: the fix it prints applied as it says (its gdp.toml form, at
// the top and under the rule, and its comment on the line it names) and the check read again: the rule read and its
// source verdict checked: sampled proof where supported, unchecked or a translation error where not. A call of other
// code whose value is read and whose type is declared nowhere (answers, gdp: answer), and
// one given the rule's state (skip, gdp: skip), in each language that says so.
const PRICED = (lang: string): Record<string, string> => {
  const law = (c: string, e: string) => `${c} gdp: law a counted hit stays within the limit: ${e}`
  switch (lang) {
    case 'python': return {'limiter.py': `from pricing import cost_of


class Limiter:
    def __init__(self, limit: int):
        self.limit, self.used = limit, 0

    ${law('#', 'result implies used <= limit')}
    def hit(self, model: str) -> bool:
        cost = cost_of(model)
        if cost <= 0 or self.used + cost > self.limit:
            return False
        self.used += cost
        return True
`, 'pricing.py': 'def cost_of(model):\n    return 5 if model == "large" else 1\n'}
    case 'ruby': return {'limiter.rb': `class Limiter
  def initialize(limit, pricing)
    @limit = limit
    @pricing = pricing
    @used = 0
  end

  ${law('#', 'result implies @used <= @limit')}
  def hit(model)
    cost = @pricing.cost(model)
    return false if cost <= 0 || @used + cost > @limit
    @used += cost
    true
  end
end
`}
    case 'elixir': return {'limiter.ex': `defmodule Limiter do
  use GenServer
  @type t :: %{used: non_neg_integer, limit: non_neg_integer}

  def init({limit}), do: {:ok, %{used: 0, limit: limit}}

  ${law('#', 'result == :ok implies used <= limit')}
  def handle_call({:hit, model}, _from, %{used: u, limit: l} = s) do
    cost = Pricing.cost(model)
    if cost <= 0 or u + cost > l do
      {:reply, :full, s}
    else
      {:reply, :ok, %{s | used: u + cost}}
    end
  end
end
`}
    case 'java': return {'demo/Limiter.java': `package demo;

interface Pricing { <T> T cost(String model); }

public class Limiter {
  private final int limit;
  private final Pricing pricing;
  private int used;

  public Limiter(int limit, Pricing pricing) { this.limit = limit; this.pricing = pricing; }

  ${law('//', 'result implies used <= limit')}
  public boolean hit(String model) {
    int cost = pricing.<Integer>cost(model);
    if (cost <= 0 || used + cost > limit) return false;
    used += cost;
    return true;
  }
}
`}
    case 'rust': return {'Cargo.toml': '[package]\nname = "limiter"\nversion = "0.1.0"\nedition = "2021"\npublish = false\n', 'src/pricing.rs': 'pub fn cost(model: &str) -> u32 {\n    if model == "large" { 5 } else { 1 }\n}\n', 'src/lib.rs': `mod pricing;

pub struct Limiter { used: u32, limit: u32 }

impl Limiter {
    pub fn new(limit: u32) -> Self { Self { used: 0, limit } }

    ${law('//', 'result implies self.used <= self.limit')}
    pub fn hit(&mut self, model: &str) -> bool {
        let cost = pricing::cost(model);
        if cost == 0 || self.used + cost > self.limit { return false; }
        self.used += cost;
        true
    }
}
`}
    case 'c': return {'limiter.c': `#include <stdbool.h>

struct limiter { int used; int limit; };

void audit(const struct limiter *l);

void set_limit(struct limiter *l, int n) { if (n >= 0 && n <= 1000000) l->limit = n; }

${law('//', 'result implies l->used <= l->limit')}
bool hit(struct limiter *l, int cost) {
  if (cost <= 0 || l->used + cost > l->limit) return false;
  l->used += cost;
  audit(l);
  return true;
}
`}
    default: return {'go.mod': 'module example.com/m\n\ngo 1.22\n', 'audit/audit.go': 'package audit\n\nimport "fmt"\n\n// Print reports a limiter\'s numbers.\nfunc Print(used, limit *int) { fmt.Sprint(*used, *limit) }\n', 'p/limiter.go': `package p

import "example.com/m/audit"

type Limiter struct{ used, limit int }

func (l *Limiter) SetLimit(n int) {
	if n >= 0 {
		l.limit = n
	}
}

${law('//', 'result implies l.used <= l.limit')}
func (l *Limiter) Hit(cost int) bool {
	if cost <= 0 || l.used+cost > l.limit {
		return false
	}
	l.used += cost
	audit.Print(&l.used, &l.limit)
	return true
}
`}
  }
}
const TARGET: Record<string, string> = {python: 'limiter.py', ruby: 'limiter.rb', elixir: 'limiter.ex', java: 'demo/Limiter.java', rust: '.', c: 'limiter.c', go: 'p'}
const SAYS = /state (?:it|what it returns):? \(?(answers|skip): (\{[^}]*\}|\[[^\]]*\]), or a `(gdp: [^`]+)` comment on its line/
for (const lang of Object.keys(TARGET)) {
  (TOOLS[lang]!() ? test : test.skip)(`${lang}: the suggested refusal fix is read, with its honest source verdict (top-level, rule, comment)`, async () => {
    const o = {ms: 5000, propose: false, check: {runs: 30, depth: 6, states: 60}}
    const at = (d: string) => `${d}/${TARGET[lang]}`
    const d0 = files(PRICED(lang))
    const {rules: r0} = await check([at(d0)], o)
    const said = r0[0]!.refusals.map(r => `${r.where}: ${r.what}`).join('; '), m = SAYS.exec(said)
    if (!m) throw new Error(`no fix suggested: ${said}`)
    const [, key, lit, tag] = m, val = JSON.parse(lit!.replace(/'/g, '"')) as Record<string, string> | string[]
    const tomlOf = (v: typeof val) => `${key} = ${Array.isArray(v) ? JSON.stringify(v) : `{${Object.entries(v).map(([k, t]) => `${JSON.stringify(k)} = ${JSON.stringify(t)}`).join(', ')}}`}\n`
    // (the line it names: the call's, in parentheses before "whose value is read", else where it is refused)
    const site = /\(([^()\s]+):(\d+):\d+\), whose value is read/.exec(said) ?? /^([^:\s]+):(\d+):\d+:/.exec(said)!
    const file = Object.keys(PRICED(lang)).find(f => f === site[1] || f.endsWith(`/${site[1]}`))!
    const comment = lang === 'python' || lang === 'ruby' || lang === 'elixir' ? '#' : '//'
    const fixes: Record<string, Record<string, string>> = {
      top: {'gdp.toml': tomlOf(val)},
      rule: {'gdp.toml': `[rules.${r0[0]!.entry}]\n${tomlOf(val)}`},
      comment: {[file]: PRICED(lang)[file]!.split('\n').map((l, i) => (i + 1 === Number(site[2]) ? `${l} ${comment} ${tag}` : l)).join('\n')},
    }
    for (const [how, fix] of Object.entries(fixes)) {
      const d = files({...PRICED(lang), ...fix})
      const {rules} = await check([at(d)], o)
      if (!rules[0]!.ok) throw new Error(`${how}: still refused: ${JSON.stringify(rules[0]!.refusals)}`)
      if (lang === 'c' || lang === 'go') {
        // Native interpretation cannot yet bind the receiver named l.
        modelLaws(rules[0]!.laws)
      } else {
        sampledProofs(rules[0]!.laws)
      }
    }
  }, 600_000)
}

// Kotlin: a call given a trailing lambda the reader doesn't inline is refused at its line (repeat(n) { } a loop), not
// a crash of the reader (a call with no receiver and no declared result read Atomic of nothing: a NullPointerException);
// require's lambda, its message, is read as before.
;(TOOLS.kotlin!() ? test : test.skip)('kotlin: repeat(n) { } refused at its line as a loop; require(c) { msg } read', async () => {
  const kt = (body: string) => files({'Limiter.kt': `package demo

class Limiter(private val limit: Int) {
    private var used = 0

    // gdp: law a counted hit stays within the limit: result implies used <= limit
    fun hit(cost: Int): Boolean {
        require(limit >= 0) { "a negative limit" }
        if (cost <= 0 || used + cost > limit) return false
${body}
        return true
    }
}
`})
  const o = {ms: 5000, propose: false, check: {runs: 30, depth: 6, states: 60}}
  const {rules: r1} = await check([`${kt('        repeat(cost) { used += 1 }')}/Limiter.kt`], o)
  expect(r1[0]!.ok).toBe(false)
  expect(r1[0]!.refusals.map(r => `${r.where}: ${r.what}`).join('; ')).toMatch(/Limiter\.kt:10:\d+: repeat\(cost\) \{ used \+= 1 \}: a loop \(repeat\)/)
  const {rules: r2} = await check([`${kt('        used += cost')}/Limiter.kt`], o)
  sampledProofs(r2[0]!.laws)
}, 600_000)

// Code across files as it ships: a TypeScript class whose base is in a file it imports (read beside it), and a Python
// class calling its base's constructor the old way, super(C, self).
test('a TypeScript base class in a relative import, and Python\'s super(C, self), read as the code\'s own', async () => {
  const ts = files({'counter.ts': `import {Base} from './base'\n\n// gdp: law it never passes its cap: cap < 0 or n <= cap\nexport class Counter extends Base {\n  hit(): void { if (this.n < this.cap) this.n += 1 }\n}\n`,
    'base.ts': `export class Base {\n  n = 0\n  constructor(readonly cap: number) {}\n}\n`})
  const r = await check([`${ts}/counter.ts`], {ms: 5000, propose: false})
  expect(r.rules[0]!.ok).toBe(true)
  expect(r.rules[0]!.laws[0]!.verdict).toBe('proven')
  if (!TOOLS.python!()) return
  const py = files({'counter.py': `class Base:\n    def __init__(self, cap: int) -> None:\n        self.cap = cap\n        self.n = 0\n\n\n# gdp: law it never passes its cap: cap < 0 or n <= cap\nclass Counter(Base):\n    def __init__(self, cap: int) -> None:\n        super(Counter, self).__init__(cap)\n\n    def hit(self) -> None:\n        if self.n < self.cap:\n            self.n += 1\n`})
  const p = await check([`${py}/counter.py`], {ms: 5000, propose: false, entry: 'Counter'})
  expect(p.rules[0]!.ok).toBe(true)
  sampledProof(p.rules[0]!.laws[0]!)
  expect(p.exit).toBe(0)
}, 120_000)

test('gdp-wired conform checks a JSONL trace against an extracted TypeScript rule (exit 0 on ok, 1 on mismatch, 2 on parse error)', async () => {
  const {main} = await import('./cli.ts')
  const d = files({
    'bucket.ts': `export class Bucket {
  used = 0
  constructor(readonly cap: number) {}
  take(n: number): boolean {
    if (n < 0 || this.used + n > this.cap) return false
    this.used += n
    return true
  }
}
`,
    'ok.jsonl': [
      JSON.stringify({params: {cap: 10}}),
      JSON.stringify({input: {method: 'take', n: 4}, state: {used: 4, take_result: true}}),
      JSON.stringify({input: {method: 'take', n: 7}, state: {used: 4, take_result: false}}),
      JSON.stringify({input: {method: 'take', n: 6}, state: {used: 10, take_result: true}}),
    ].join('\n'),
    'bad.jsonl': [
      JSON.stringify({params: {cap: 10}}),
      JSON.stringify({input: {method: 'take', n: 4}, state: {used: 4}}),
      JSON.stringify({input: {method: 'take', n: 7}, state: {used: 11}}),
    ].join('\n'),
    'malformed.jsonl': '{not valid json',
  })
  const runCli = async (argv: string[]) => {
    const chunks: string[] = [], orig = process.stdout.write.bind(process.stdout)
    process.stdout.write = ((s: string | Uint8Array) => { chunks.push(String(s)); return true }) as typeof process.stdout.write
    try { const code = await main(argv); return {code, out: chunks.join('')} } finally { process.stdout.write = orig }
  }
  const rOk = await runCli(['conform', `${d}/bucket.ts`, '--trace', `${d}/ok.jsonl`, '--json'])
  expect(rOk.code, rOk.out).toBe(0)
  expect(JSON.parse(rOk.out)).toMatchObject({ok: true, steps: 3, finalState: {used: 10}})

  const rBad = await runCli(['conform', `${d}/bucket.ts`, '--trace', `${d}/bad.jsonl`, '--json'])
  expect(rBad.code, rBad.out).toBe(1)
  expect(JSON.parse(rBad.out)).toMatchObject({ok: false, failure: {step: 2, line: 3, kind: 'mismatch', field: 'used', expected: 11, actual: 4}})

  const rParse = await runCli(['conform', `${d}/bucket.ts`, '--trace', `${d}/malformed.jsonl`])
  expect(rParse.code).toBe(2)
  expect(rParse.out).toContain('FAIL (parse)')
}, 60_000)
