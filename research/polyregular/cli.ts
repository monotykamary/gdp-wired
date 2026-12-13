import {readFileSync} from 'node:fs'
import {prove} from './prove.ts'
import {emitLean,verify} from './verify.ts'

// Exit 0 for either checked verdict, 1 for an invalid certificate, 2 for
// malformed arguments or an unsupported program.
function main(args: string[]): number {
  const [mode,a,b,path] = args
  if (!a || !b || !((mode === 'prove' && args.length === 3) ||
      ((mode === 'check' || mode === 'lean') && path && args.length === 4))) {
    throw new Error('Usage: cli.ts prove LEFT RIGHT | (check|lean) LEFT RIGHT CERTIFICATE.json')
  }
  const left: unknown = JSON.parse(a), right: unknown = JSON.parse(b)
  if (mode === 'prove') {
    const result = prove(left,right)
    console.log(JSON.stringify(result))
    return result.kind === 'unsupported' ? 2 : 0
  }
  const json = readFileSync(path!, 'utf8')
  const proof = verify(left,right,json)
  if (!proof) {
    console.error('Invalid certificate or unsupported programs')
    return 1
  }
  if (mode === 'lean') process.stdout.write(emitLean(left,right,json))
  else console.log(proof.kind)
  return 0
}

try {
  process.exitCode = main(process.argv.slice(2))
} catch (error) {
  console.error(error instanceof Error ? error.message : String(error))
  process.exitCode = 2
}
