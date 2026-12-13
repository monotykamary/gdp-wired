import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {parse,run,type Program,type Op} from './language.ts'
import {prove} from './prove.ts'
import {verify,emitLean} from './verify.ts'

const ops: Op[] = ['id','not','zero','one','reverse']
const programs: Program[] = []
for (const base of ['square','reverseCopy'] as const) {
  programs.push([base])
  for (const a of ops) {
    programs.push([base,a])
    for (const b of ops) programs.push([base,a,b])
  }
}
const words: boolean[][] = []
for (let n=0; n<=5; n++) for (let bits=0; bits<2**n; bits++) {
  words.push(Array.from({length:n},(_,i) => Boolean((bits>>i)&1)))
}
const sample = programs.map(p => words.map(w => JSON.stringify(run(p,w))))
let equivalent = 0, different = 0
for (const [i,left] of programs.entries()) for (const [j,right] of programs.entries()) {
  const result = prove(left,right)
  const checked = verify(left,right,JSON.stringify(result))
  assert.deepEqual(checked,result)
  assert.ok(checked)
  const agree = sample[i]!.every((x,k) => x === sample[j]![k])
  assert.equal(checked.kind, agree ? 'equivalent' : 'different')
  if (checked.kind === 'equivalent') equivalent++
  else {
    different++
    assert.notDeepEqual(checked.leftOutput,checked.rightOutput)
  }
}
console.log({programs:programs.length, words:words.length, equivalent, different})

const square = ['square'], same = ['reverseCopy','not','not'], rev = ['square','reverse']
const yes = prove(square,same), no = prove(square,rev)
assert.equal(yes.kind,'equivalent')
assert.equal(no.kind,'different')
assert.deepEqual(no.input,[false,true])
assert.equal(verify(square,square,JSON.stringify(yes)),undefined)
assert.equal(verify(square,same,'{'),undefined)
for (const fake of [
  {...yes,format:'v2'}, {...yes,extra:1}, {...yes,outputs:[[false],[true]]},
  {...yes,outputs:[[false],[true],[true,false,true,false]]},
  {...yes,right:rev}, {...no,input:[false]}, {...no,leftOutput:[true]},
  {...no,rightOutput:no.leftOutput}, {...no,right:same},
]) {
  const json = JSON.stringify(fake)
  assert.equal(verify(square,fake.right,json),undefined)
  assert.throws(() => emitLean(square,fake.right,json))
}
const fixtures = JSON.parse(readFileSync(new URL('attacks.json',import.meta.url),'utf8'))
for (const {left,right,expected} of fixtures) {
  const proof = prove(left,right)
  assert.equal(proof.kind,expected,JSON.stringify({left,right}))
  assert.equal(verify(left,right,JSON.stringify(proof))?.kind ?? 'unsupported',expected)
}
const sparse = ['square']
sparse[2] = 'not'
assert.equal(parse(sparse),undefined)
assert.equal(parse(['square','reverse] --']),undefined)
assert.equal(verify(['square','drop'],same,JSON.stringify(yes)),undefined)
console.log('Adversarial fixtures passed',fixtures.length)
