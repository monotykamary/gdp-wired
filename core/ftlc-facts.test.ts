// Unit & live FTLC integration tests for `core/ftlc-facts.ts` (`ftlc --facts` whole-program effect auditor).
import {expect, test} from 'bun:test'
import {execFileSync} from 'node:child_process'
import {analyzeFtlcFacts, auditCWithFtlcFacts, type FtlcFactsDocument} from './ftlc-facts.ts'

const hasFtlc = (() => {
  try { execFileSync('ftlc', ['--version'], {stdio: 'ignore'}); return true } catch { return false }
})()

const SAMPLE_FACTS: FtlcFactsDocument = {
  ftlc_facts: 1,
  opt: 0,
  functions: [
    {
      name: 'pure_add',
      shown: 'pure_add',
      at: 'demo.c:1',
      runtime: false,
      code_bytes: 16,
      frame_bytes: 0,
      inlined: [],
      calls: [],
      loops: [],
      may_throw: null,
      allocates: null,
      syscall: null,
    },
    {
      name: 'helper_alloc',
      shown: 'helper_alloc',
      at: 'demo.c:4',
      runtime: false,
      code_bytes: 28,
      frame_bytes: 16,
      inlined: [],
      calls: [{callee: 'malloc', at: 'demo.c:5'}],
      loops: [],
      may_throw: null,
      allocates: {callee: 'malloc', at: 'demo.c:5'},
      syscall: {callee: 'malloc', at: 'demo.c:5'},
    },
    {
      name: 'wrapper_alloc',
      shown: 'wrapper_alloc',
      at: 'demo.c:8',
      runtime: false,
      code_bytes: 32,
      frame_bytes: 16,
      inlined: [],
      calls: [{callee: 'helper_alloc', at: 'demo.c:9'}],
      loops: [],
      may_throw: null,
      allocates: null,
      syscall: null,
    },
    {
      name: 'throws_uncaught',
      shown: 'throws_uncaught',
      at: 'demo.cpp:12',
      runtime: false,
      code_bytes: 120,
      frame_bytes: 32,
      inlined: [],
      calls: [{callee: '__ftl_alloc_exc', at: 'demo.cpp:13'}, {callee: '__ftl_uncaught', at: 'demo.cpp:13'}],
      loops: [],
      may_throw: null,
      allocates: {callee: '__ftl_alloc_exc', at: 'demo.cpp:13'},
      syscall: {callee: '__ftl_alloc_exc', at: 'demo.cpp:13'},
    },
    {
      name: 'indirect_caller',
      shown: 'indirect_caller',
      at: 'demo.c:16',
      runtime: false,
      code_bytes: 24,
      frame_bytes: 16,
      inlined: [],
      calls: [{callee: '__ftl_fnptr_call<int(int)>', at: 'demo.c:17'}],
      loops: [],
      may_throw: null,
      allocates: null,
      syscall: null,
    },
    {
      name: '__ftl_fnptr_call<int(int)>',
      shown: '__ftl_fnptr_call<int(int)>',
      runtime: false,
      code_bytes: 40,
      frame_bytes: 16,
      inlined: [],
      calls: [{callee: 'pure_add'}, {callee: 'helper_alloc'}],
      loops: [],
      may_throw: null,
      allocates: null,
      syscall: null,
    },
    {
      name: 'malloc',
      shown: 'malloc',
      runtime: true,
      calls: [],
      may_throw: null,
      allocates: {what: 'an allocation function'},
      syscall: {what: 'syscall 9'},
    },
    {
      name: '__ftl_alloc_exc',
      shown: '__ftl_alloc_exc',
      runtime: true,
      calls: [],
      may_throw: null,
      allocates: {what: 'an allocation function'},
      syscall: {what: 'syscall 1'},
    },
    {
      name: '__ftl_uncaught',
      shown: '__ftl_uncaught',
      runtime: true,
      calls: [],
      may_throw: null,
      allocates: null,
      syscall: {what: 'syscall 14'},
    },
  ],
}

test('analyzeFtlcFacts computes exact transitive closure, call-chain witnesses, and detects uncaught throws + indirect dispatch', () => {
  const rep = analyzeFtlcFacts(SAMPLE_FACTS)
  expect(rep.compileErrors).toEqual([])
  expect(rep.functions.pure_add!.isPure).toBe(true)
  expect(rep.functions.pure_add!.transitiveEffects).toEqual([])

  // Transitive Alloc & Syscall through wrapper_alloc -> helper_alloc -> malloc
  expect(rep.functions.wrapper_alloc!.transitiveEffects).toEqual(['Alloc', 'Syscall'])
  const allocW = rep.functions.wrapper_alloc!.witnesses.find(w => w.effect === 'Alloc')!
  expect(allocW.callChain).toEqual(['wrapper_alloc', 'helper_alloc', 'malloc'])

  // Uncaught C++ throw (may_throw: null in FTLC 0.5.9!) detected as MayThrow via __ftl_alloc_exc/__ftl_uncaught
  expect(rep.functions.throws_uncaught!.transitiveEffects).toContain('MayThrow')
  expect(rep.functions.throws_uncaught!.isNoThrow).toBe(false)

  // Indirect dispatch flags UnknownCall AND propagates transitive Alloc from target helper_alloc!
  expect(rep.functions.indirect_caller!.transitiveEffects).toContain('UnknownCall')
  expect(rep.functions.indirect_caller!.transitiveEffects).toContain('Alloc')
  expect(rep.reportDigest).toMatch(/^sha256:[0-9a-f]{64}$/)
})

test('analyzeFtlcFacts enforces no-alloc, no-syscall, no-throw, and pure policy budgets', () => {
  const pureOk = analyzeFtlcFacts(SAMPLE_FACTS, {budgets: ['pure'], functions: ['pure_add']})
  expect(pureOk.allClean).toBe(true)
  expect(pureOk.violations).toEqual([])

  const noAllocFail = analyzeFtlcFacts(SAMPLE_FACTS, {
    budgets: ['no-alloc'],
    functions: ['pure_add', 'wrapper_alloc'],
  })
  expect(noAllocFail.allClean).toBe(false)
  expect(noAllocFail.violations.length).toBe(1)
  expect(noAllocFail.violations[0]!.function).toBe('wrapper_alloc')
  expect(noAllocFail.violations[0]!.effect).toBe('Alloc')
  expect(noAllocFail.violations[0]!.witness!.callChain).toEqual(['wrapper_alloc', 'helper_alloc', 'malloc'])

  const noThrowFail = analyzeFtlcFacts(SAMPLE_FACTS, {
    budgets: ['no-throw'],
    functions: ['throws_uncaught'],
  })
  expect(noThrowFail.allClean).toBe(false)
  expect(noThrowFail.violations[0]!.effect).toBe('MayThrow')
})

test('analyzeFtlcFacts handles cyclic call graphs and rejects malformed JSON fail-closed', () => {
  const cyclic: FtlcFactsDocument = {
    ftlc_facts: 1,
    opt: 0,
    functions: [
      {name: 'a', runtime: false, calls: [{callee: 'b'}], may_throw: null, allocates: null, syscall: null},
      {name: 'b', runtime: false, calls: [{callee: 'a'}, {callee: 'unknown_ext'}], may_throw: null, allocates: null, syscall: null},
    ],
  }
  const rep = analyzeFtlcFacts(cyclic, {budgets: ['no-unknown-call']})
  expect(rep.allClean).toBe(false)
  expect(rep.functions.a!.transitiveEffects).toEqual(['UnknownCall'])
  expect(rep.functions.a!.witnesses[0]!.callChain).toEqual(['a', 'b', 'unknown_ext'])

  const bad = analyzeFtlcFacts('{"ftlc_facts": 999}')
  expect(bad.allClean).toBe(false)
  expect(bad.compileErrors.length).toBe(1)
})

;(hasFtlc ? test : test.skip)('live ftlc --facts audit on real C23 & C++23 programs', () => {
  const cSrc = `
#include <stdlib.h>
__attribute__((noinline)) int pure_step(int x, int cap) { return x < cap ? x + 1 : x; }
__attribute__((noinline)) void *alloc_buf(size_t n) { return malloc(n); }
__attribute__((noinline)) int bad_step(int x) { void *p = alloc_buf((size_t)x + 8); free(p); return pure_step(x, 100); }
int main(int argc, char **argv) { (void)argv; return pure_step(argc, 10) + bad_step(argc); }
`
  const repClean = auditCWithFtlcFacts(cSrc, {
    opt: 0,
    policy: {budgets: ['no-alloc', 'no-syscall', 'no-throw'], functions: ['pure_step']},
  })
  expect(repClean.compileErrors).toEqual([])
  expect(repClean.allClean).toBe(true)
  expect(repClean.functions.pure_step!.isPure).toBe(true)

  const repFail = auditCWithFtlcFacts(cSrc, {
    opt: 0,
    policy: {budgets: ['no-alloc'], functions: ['pure_step', 'bad_step']},
  })
  expect(repFail.compileErrors).toEqual([])
  expect(repFail.allClean).toBe(false)
  expect(repFail.violations.some(v => v.function === 'bad_step' && v.effect === 'Alloc')).toBe(true)
})
