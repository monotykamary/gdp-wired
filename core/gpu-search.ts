// Loaded only by asynchronous search. Keep Dawn local to a search: installing its
// globals or retaining create() on globalThis can keep a Node process alive.
import type {Law, Machine, search} from './machine.ts'
import {compile, decodeBest, setRange, type Space} from '../research/hw/compile.ts'
import {replay, size} from '../research/search/compile.ts'
import {createDocumentStore, createProgramRunner} from '../vendor/handwired/src/json-search/gpu/host.ts'
import {emitLoopWgsl} from '../vendor/handwired/src/json-search/loop-emit.ts'

async function webGPU(): Promise<GPU> {
  if (globalThis.navigator?.gpu) return navigator.gpu
  const node = (globalThis as {process?: {versions?: {node?: string}}}).process?.versions?.node
  if (!node) throw new Error('WebGPU unavailable')
  // Variable import keeps the optional native addon out of browser bundles.
  const name = 'webgpu'
  const dawn = await import(name) as {create(flags: string[]): GPU}
  return dawn.create([])
}

export async function gpuSearch(m: Machine, law: Law, space: Space): Promise<ReturnType<typeof search>> {
  const chunk = 64, total = size(m, space)
  if (!space.depth || space.depth > 256 || space.bound > 255 || total > 0xffffffff ||
      m.bigint || m.primitiveFailure || m.history || m.inputMaps?.length || m.sums || m.counts ||
      law.some?.length || law.keys?.length) throw new Error('unsupported GPU search domain')
  const gpu = await webGPU()
  const adapter = await gpu.requestAdapter({powerPreference: 'high-performance'})
  if (!adapter || adapter.info?.isFallbackAdapter) throw new Error('no hardware WebGPU adapter')
  const loop = compile(m, law, space, chunk)
  const shader = emitLoopWgsl(loop)
  const device = await adapter.requestDevice()
  try {
    const capacity = Math.min(65536, Math.ceil(total / chunk))
    const store = await createDocumentStore(device, 1, capacity)
    const runner = await createProgramRunner(device, shader, loop.sharedValues, store)
    let best: {depth: number, index: number} | undefined
    for (let base = 0; base < total; base += capacity * chunk) {
      const count = Math.min(capacity, Math.ceil((total - base) / chunk))
      const {outputs} = await runner.evaluate({count, shared: setRange(loop, base, total),
        readbacks: [{group: 0, firstDocument: 0, documentCount: count}]})
      const words = new Uint32Array(outputs[0]!.buffer, outputs[0]!.byteOffset, count)
      for (let d = 0; d < count; d++) {
        const hit = decodeBest(words[d]!, base, d, chunk)
        if (!hit) continue
        if (hit.index >= total || hit.depth > space.depth) throw new Error('invalid GPU result')
        if (!best || hit.depth < best.depth) best = hit
      }
      if (best?.depth === 0) break
    }
    if (!best) return undefined
    const run = replay(m, law, space, best.index)
    if (!run || run.trace.length !== best.depth) throw new Error('GPU counterexample failed interpreter replay')
    // No input maps in this domain, so every request consists of numbers.
    return run as ReturnType<typeof search>
  } finally {
    device.destroy()
  }
}
