#!/usr/bin/env node
import {readFileSync} from 'node:fs'
import {proveEquivalent, checkEquivalent, emitEquivalentLean} from './typescript.ts'

function target(spec: string) {
  const i = spec.lastIndexOf('#')
  if (i < 1 || i === spec.length-1) throw new Error('Expected path.ts#function')
  return {source:spec.slice(0,i),entry:spec.slice(i+1)}
}

function main(args: string[]) {
  const [mode,x,y,path] = args
  if (!x || !y || !(mode === 'prove' && args.length === 3 ||
      (mode === 'check' || mode === 'lean') && args.length === 4)) {
    throw new Error('Usage: source-cli.ts prove|check|lean path.ts#left path.ts#right [certificate.json]')
  }
  const left = target(x), right = target(y)
  if (mode === 'prove') {
    const result = proveEquivalent(left,right)
    console.log(JSON.stringify(result,null,2))
    return result.kind === 'unsupported' ? 2 : 0
  }
  const json = readFileSync(path!, 'utf8')
  if (mode === 'lean') process.stdout.write(emitEquivalentLean(left,right,json))
  else {
    const checked = checkEquivalent(left,right,json)
    if (!checked) throw new Error('Invalid certificate or unsupported source')
    console.log(JSON.stringify({kind:checked.kind, translation:checked.translation}))
  }
  return 0
}

try { process.exitCode = main(process.argv.slice(2)) }
catch (e) {
  console.error(e instanceof Error ? e.message : String(e))
  process.exitCode = 1
}
