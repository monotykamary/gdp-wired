import {expect, test} from 'bun:test'
import {atMost, n, plus, search, searchAsync, x, type Machine} from './machine.ts'
import {proveMachineAsync} from './worker.ts'

const m: Machine = {name: 'counter', params: [], inputs: ['i'], state: {s: n(0)}, step: {state: {s: plus(x('s'), x('i'))}}}
const law = {name: 'bounded', holds: atMost(x('s'), n(3))}

// Exercise the real Handwired compiler and host with deterministic WebGPU readbacks.
async function withAdapter(adapter: unknown, check: () => Promise<void>) {
  const old = Object.getOwnPropertyDescriptor(navigator, 'gpu')
  Object.defineProperty(navigator, 'gpu', {configurable: true, value: {requestAdapter: () => adapter}})
  try { await check() } finally {
    if (old) Object.defineProperty(navigator, 'gpu', old)
    else Reflect.deleteProperty(navigator, 'gpu')
  }
}

test('no adapter, device failure and explicit CPU keep the synchronous search semantics', async () => {
  for (const adapter of [null, {info: {isFallbackAdapter: true}}, {requestDevice() { throw new Error('lost') }}]) {
    await withAdapter(adapter, async () => {
      const result = await searchAsync(m, law)
      expect(result.backend).toBe('cpu')
      expect(result.fallbackReason).toBeTruthy()
      expect(result.run).toEqual(search(m, law))
    })
  }
  expect(await searchAsync(m, law, {backend: 'cpu'})).toEqual({backend: 'cpu', run: search(m, law)})
  expect((await searchAsync(m, law, {depth: 0})).run).toBeUndefined()
  const invalid = await searchAsync(m, law, {depth: -1}).catch((error: unknown) => error)
  expect(invalid).toBeInstanceOf(RangeError)
  const mixed = {...m, params: ['p'], pre: atMost(x('p'), n(4))}
  expect(await searchAsync(mixed, law)).toEqual({backend: 'cpu', fallbackReason: 'mixed variable bounds', run: search(mixed, law)})
})

test('automatic selection replays hits, falls back for bad readbacks, and releases devices', async () => {
  let word = 2 * 64 + 8 // base 3 digits 2,2 break the law after two steps
  let destroyed = 0
  const noop = () => {}
  const device = {
    limits: {maxStorageBufferBindingSize: 134217728, maxComputeWorkgroupsPerDimension: 65535}, features: new Set(),
    pushErrorScope: noop, popErrorScope: () => null, destroy: () => { destroyed++ },
    createShaderModule: () => ({getCompilationInfo: () => ({messages: []})}),
    createComputePipelineAsync: () => ({getBindGroupLayout: noop}), createBindGroup: noop,
    queue: {writeBuffer: noop, submit: noop},
    createBuffer: ({size}: {size: number}) => ({size, unmap: noop, mapAsync: noop,
      getMappedRange: () => new Uint32Array(size / 4).fill(word).buffer}),
    createCommandEncoder: () => ({copyBufferToBuffer: noop, finish: noop,
      beginComputePass: () => ({setPipeline: noop, setBindGroup: noop, dispatchWorkgroups: noop, end: noop})}),
  }
  await withAdapter({requestDevice: () => device}, async () => {
    expect(await searchAsync(m, law)).toEqual({backend: 'gpu', run: search(m, law)})
    expect((await proveMachineAsync(m, [law])).why).toContain('WebGPU')
    word = 0xffffffff
    expect(await searchAsync(m, law)).toEqual({backend: 'gpu', run: undefined})
    word = 0
    const result = await searchAsync(m, law)
    expect(result.fallbackReason).toContain('replay')
    expect(result.run).toEqual(search(m, law))
    expect(destroyed).toBe(4)
  })
})
