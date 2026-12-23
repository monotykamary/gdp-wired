import {describe, expect, test} from 'bun:test'
import * as fs from 'node:fs'
import * as os from 'node:os'
import * as path from 'node:path'
import {
  EFFECT_KINDS,
  analyzeTsEffects,
  analyzeTsSourceEffects,
} from './ts-effects.ts'

describe('core/ts-effects: Transitive Effect Inference & Purity/Budget Auditing', () => {
  test('lattice has all 11 EffectKinds matching Rust 1:1', () => {
    expect([...EFFECT_KINDS]).toEqual([
      'Fs',
      'Net',
      'Alloc',
      'Nondet',
      'Ffi',
      'UnsafeOp',
      'GlobalState',
      'Panic',
      'IoStd',
      'Async',
      'UnknownCall',
    ])
  })

  test('pure arithmetic, local loops, deterministic Date(ms), and pure array methods remain 100% pure', () => {
    const code = `
      const TAX_BPS = 250

      /** @effects pure */
      export function totalWithTax(subtotal: number): number {
        const tax = Math.floor((subtotal * TAX_BPS) / 10000)
        return subtotal + tax
      }

      /** @effects pure */
      export function sumLocal(xs: readonly number[]): number {
        let acc = 0
        const scratch: number[] = []
        scratch.push(1)
        for (let i = 0; i < xs.length; i++) {
          acc += Math.max(0, xs[i]!)
        }
        return acc + xs.map(n => n * 2).reduce((a, b) => a + b, 0)
      }

      /** @effects pure */
      export function fixedTimestamp(): number {
        const d = new Date(1700000000000)
        return d.getTime()
      }
    `
    const rep = analyzeTsSourceEffects(code)
    expect(rep.clean).toBe(true)
    expect(rep.violations).toHaveLength(0)
    expect(rep.functions).toHaveLength(3)
    for (const fn of rep.functions) {
      expect(fn.isPure).toBe(true)
      expect(fn.effects).toEqual([])
    }
  })

  test('detects every direct EffectKind accurately (Fs, Net, Nondet, IoStd, Ffi, GlobalState, Alloc, Panic, Async, UnsafeOp, UnknownCall)', () => {
    const code = `
      import { readFileSync } from 'node:fs'
      import * as http from 'node:http'
      import { execSync } from 'node:child_process'
      import { opaqueExt } from 'some-untracked-lib'

      let globalCounter = 0
      const sharedCache = new Map<string, number>()

      export function doFs() { return readFileSync('/etc/hosts', 'utf8') }
      export function doBunFs() { return Bun.file('a.txt') }
      export function doNet() { return fetch('https://example.com') }
      export function doWs() { return new WebSocket('wss://example.com') }
      export function doHttp() { return http.get('http://example.com') }
      export function doNondetClock() { return Date.now() + performance.now() }
      export function doNondetDate0() { return new Date() }
      export function doNondetRand() { return Math.random() }
      export function doNondetUuid() { return crypto.randomUUID() }
      export function doNondetEnv() { return process.env.NODE_ENV }
      export function doIoStd() { console.log('hello') }
      export function doFfiCp() { return execSync('uname') }
      export function doFfiEval(s: string) { return eval(s) }
      export function doFfiFn() { return new Function('return 1') }
      export function doGlobalLet() { globalCounter++ }
      export function doGlobalContainer() { sharedCache.set('k', 1) }
      export function doGlobalThis() { (globalThis as Record<string, unknown>).flag = true }
      export function doAlloc() { return new Uint8Array(64) }
      export function doAllocMap() { return new Map<string, number>() }
      export function doAllocBuf() { return Buffer.alloc(16) }
      export function doPanic(x: number) { if (x < 0) throw new Error('neg'); return x }
      export async function doAsync() { return await Promise.resolve(1) }
      export function doUnsafeAny(x: unknown) { return x as any }
      export function doUnsafeDouble(x: number) { return x as unknown as string }
      export function doUnsafeTsIgnore(x: number) {
        // @ts-ignore
        return x
      }
      export function doUnknownImport() { return opaqueExt(1) }
      export function doUnknownAny(fn: any) { return fn(1) }
      export function doUnknownComputed(obj: Record<string, () => number>, k: string) { return obj[k]!() }
      export function doUnknownCallback(cb: () => number) { return cb() }
    `
    const rep = analyzeTsSourceEffects(code)
    const effectsOf = (name: string) => rep.byDefId[`input.ts::${name}`]?.effects ?? []

    expect(effectsOf('doFs')).toContain('Fs')
    expect(effectsOf('doBunFs')).toContain('Fs')
    expect(effectsOf('doNet')).toContain('Net')
    expect(effectsOf('doWs')).toContain('Net')
    expect(effectsOf('doHttp')).toContain('Net')
    expect(effectsOf('doNondetClock')).toContain('Nondet')
    expect(effectsOf('doNondetDate0')).toContain('Nondet')
    expect(effectsOf('doNondetRand')).toContain('Nondet')
    expect(effectsOf('doNondetUuid')).toContain('Nondet')
    expect(effectsOf('doNondetEnv')).toContain('Nondet')
    expect(effectsOf('doIoStd')).toContain('IoStd')
    expect(effectsOf('doFfiCp')).toContain('Ffi')
    expect(effectsOf('doFfiEval')).toContain('Ffi')
    expect(effectsOf('doFfiFn')).toContain('Ffi')
    expect(effectsOf('doGlobalLet')).toContain('GlobalState')
    expect(effectsOf('doGlobalContainer')).toContain('GlobalState')
    expect(effectsOf('doGlobalThis')).toContain('GlobalState')
    expect(effectsOf('doAlloc')).toContain('Alloc')
    expect(effectsOf('doAllocMap')).toContain('Alloc')
    expect(effectsOf('doAllocBuf')).toContain('Alloc')
    expect(effectsOf('doPanic')).toContain('Panic')
    expect(effectsOf('doAsync')).toContain('Async')
    expect(effectsOf('doUnsafeAny')).toContain('UnsafeOp')
    expect(effectsOf('doUnsafeDouble')).toContain('UnsafeOp')
    expect(effectsOf('doUnsafeTsIgnore')).toContain('UnsafeOp')
    expect(effectsOf('doUnknownImport')).toContain('UnknownCall')
    expect(effectsOf('doUnknownAny')).toContain('UnknownCall')
    expect(effectsOf('doUnknownComputed')).toContain('UnknownCall')
    expect(effectsOf('doUnknownCallback')).toContain('UnknownCall')
  })

  test('computes multi-file fixed-point transitive closure with exact call-chain witnesses and handles mutual recursion', () => {
    const files = {
      'io.ts': `
        import { readFileSync } from 'node:fs'
        export function readConfig(): string {
          return readFileSync('config.json', 'utf8')
        }
      `,
      'repo.ts': `
        import { readConfig } from './io.ts'
        export function loadSettings(): string {
          return readConfig()
        }
      `,
      'app.ts': `
        import { loadSettings } from './repo.ts'

        /** @effects pure */
        export function pureEntry(): string {
          return loadSettings()
        }

        export function ping(n: number): number {
          return n <= 0 ? 0 : pong(n - 1)
        }

        export function pong(n: number): number {
          return n <= 0 ? Math.random() : ping(n - 1)
        }
      `,
    }

    const rep = analyzeTsEffects(files)
    expect(rep.clean).toBe(false)

    const pureEntry = rep.byDefId['app.ts::pureEntry']!
    expect(pureEntry.directEffects).toEqual([])
    expect(pureEntry.effects).toEqual(['Fs'])
    expect(pureEntry.witnesses[0]!.callChain).toEqual(['pureEntry', 'loadSettings', 'readConfig'])
    expect(rep.violations.some(v => v.defId === 'app.ts::pureEntry' && v.effect === 'Fs' && v.rule === 'declared-pure')).toBe(true)

    // Mutual recursion terminates and propagates Nondet from pong -> ping
    const ping = rep.byDefId['app.ts::ping']!
    const pong = rep.byDefId['app.ts::pong']!
    expect(pong.directEffects).toEqual(['Nondet'])
    expect(ping.directEffects).toEqual([])
    expect(ping.effects).toEqual(['Nondet'])
    expect(ping.witnesses[0]!.callChain).toEqual(['ping', 'pong'])
  })

  test('enforces @effects allowlist, @forbidEffects, @noAlloc, and global TsEffectPolicy (including allowPanic)', () => {
    const code = `
      /** @effects pure */
      export function assertPositive(n: number): number {
        if (n < 0) throw new Error('negative')
        return n
      }

      /** @effects nondet, panic */
      export function sampleOrThrow(ok: boolean): number {
        if (!ok) throw new Error('bad')
        return Date.now()
      }

      /** @forbidEffects fs, net, ffi */
      export function badNet(): Promise<Response> {
        return fetch('https://example.com')
      }

      function allocScratch(): Uint8Array {
        return new Uint8Array(128)
      }

      /** @noAlloc */
      export function hotPath(): number {
        return allocScratch().length
      }
    `

    // Without allowPanic, assertPositive violates @effects pure
    const strict = analyzeTsSourceEffects(code)
    expect(strict.violations.some(v => v.fnName === 'assertPositive' && v.effect === 'Panic')).toBe(true)
    expect(strict.violations.some(v => v.fnName === 'sampleOrThrow')).toBe(false)
    expect(strict.violations.some(v => v.fnName === 'badNet' && v.effect === 'Net' && v.rule === 'forbid-effects')).toBe(true)
    expect(strict.violations.some(v => v.fnName === 'hotPath' && v.effect === 'Alloc' && v.rule === 'no-alloc')).toBe(true)

    // With allowPanic: true, assertPositive is accepted!
    const withPanic = analyzeTsSourceEffects(code, {allowPanic: true})
    expect(withPanic.violations.some(v => v.fnName === 'assertPositive')).toBe(false)

    // Global policy forbidUnknownCalls
    const unk = analyzeTsSourceEffects(`export function f(cb: () => number) { return cb() }`, {forbidUnknownCalls: true})
    expect(unk.clean).toBe(false)
    expect(unk.violations[0]!.rule).toBe('policy-unknown-call')
  })

  test('Effect-TS interop: extracts Effect<A, E, R> services and errors alongside JS effects', () => {
    const virtualEffect = `
      interface Effect<A, E = never, R = never> {
        readonly _A?: A
        readonly _E?: E
        readonly _R?: R
      }
      interface Database { readonly query: string }
      interface Logger { readonly info: string }
      interface DbError { readonly _tag: 'DbError' }
      interface AuthError { readonly _tag: 'AuthError' }

      declare function makeEff(): Effect<number, DbError | AuthError, Database | Logger>

      export function loadUser(): Effect<number, DbError | AuthError, Database | Logger> {
        console.log('sneaky js effect')
        return makeEff()
      }
    `
    const rep = analyzeTsSourceEffects(virtualEffect)
    const loadUser = rep.byDefId['input.ts::loadUser']!
    expect(loadUser.effectServices).toEqual(['Database', 'Logger'])
    expect(loadUser.effectErrors).toEqual(['AuthError', 'DbError'])
    expect(loadUser.effects).toContain('IoStd')

    // Also test against the real `effect` package installed in node_modules
    const realEffectCode = `
      import * as Effect from 'effect/Effect'

      class DbError { readonly _tag = 'DbError' }
      interface Repo { readonly get: () => number }

      export function getItem(ok: boolean): Effect.Effect<number, DbError, Repo> {
        if (!ok) return Effect.fail(new DbError())
        return Effect.succeed(42)
      }
    `
    const realRep = analyzeTsSourceEffects(realEffectCode)
    const getItem = realRep.byDefId['input.ts::getItem']!
    expect(getItem.effectErrors).toEqual(['DbError'])
    expect(getItem.effectServices).toEqual(['Repo'])
  })

  test('supports real disk files and produces stable canonical SHA-256 effectDigest', () => {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'gdp-ts-effects-'))
    try {
      const f1 = path.join(tmpDir, 'a.ts')
      fs.writeFileSync(f1, 'export function add(a: number, b: number): number { return a + b }\n', 'utf8')
      const r1 = analyzeTsEffects([f1])
      expect(r1.clean).toBe(true)
      const d1 = r1.functions[0]!.effectDigest

      // Refactor body while keeping pure effect set -> effectDigest MUST stay identical!
      fs.writeFileSync(f1, 'export function add(a: number, b: number): number { const s = a + b; return s + 0 }\n', 'utf8')
      const r2 = analyzeTsEffects([f1])
      expect(r2.functions[0]!.effectDigest).toBe(d1)

      // Introduce Nondet effect -> effectDigest MUST change!
      fs.writeFileSync(f1, 'export function add(a: number, b: number): number { return a + b + Date.now() }\n', 'utf8')
      const r3 = analyzeTsEffects([f1])
      expect(r3.functions[0]!.effectDigest).not.toBe(d1)
    } finally {
      fs.rmSync(tmpDir, {recursive: true, force: true})
    }
  })
})
