// CLI subcommands `gdp-wired check-fn` and `gdp-wired effects` for proof-aware ordinary
// TypeScript functions, transitive effect inference, and incremental zero-trust proof caching.
import {cliErr as err, cliFs as fs, cliOut as out, cliPath as path} from './cli-io.ts'
import {type EffectKind, type TsEffectPolicy, analyzeTsEffects} from './ts-effects.ts'
import {type ProofCacheMode, verifyTsProject} from './proof-cache.ts'

export const FN_CLI_USAGE = `gdp-wired check-fn <file-or-dir>... [--effects] [--pure] [--no-alloc] [--deterministic] [--no-ffi] [--cache <file>] [--zero-trust-cache | --fast-skip-cache] [--safe-int] [--json]
gdp-wired effects <file-or-dir>... [--pure] [--no-alloc] [--deterministic] [--no-ffi] [--json]

Verifies ordinary TypeScript functions (JSDoc @requires/@ensures/@invariant + implicit bounds,
div-by-zero, assertions) with kernel-checked proofs, optional transitive effect inference, and
definition-level incremental early-cutoff caching.

Exit codes: 0 clean; 1 broken/violated/refused; 2 usage/IO error.`

function collectTsFiles(target: string, acc: string[]): void {
  const resolved = path.resolve(target)
  if (!fs.existsSync(resolved)) {
    throw new Error(`path does not exist: ${target}`)
  }
  const st = fs.statSync(resolved)
  if (!st.isDirectory()) {
    if (/\.(ts|mts|cts|tsx)$/.test(resolved) && !resolved.endsWith('.d.ts')) {
      acc.push(resolved)
    }
    return
  }
  const entries = fs.readdirSync(resolved).sort()
  for (const name of entries) {
    if (name === 'node_modules' || name === '.git' || name === 'dist' || name === 'target') continue
    collectTsFiles(path.join(resolved, name), acc)
  }
}

export function fnCliMain(cmd: 'check-fn' | 'effects', argv: string[]): Promise<number> {
  if (argv.length === 0 || argv.some(a => a === '--help' || a === '-h' || a === 'help')) {
    out(FN_CLI_USAGE)
    return Promise.resolve(0)
  }

  let jsonMode = false
  let enableEffects = cmd === 'effects'
  let checkSafeInt = false
  let cacheFile: string | undefined
  let cacheMode: ProofCacheMode = 'ZeroTrustReplay'
  let requirePure = false
  const forbidden = new Set<EffectKind>()
  const targets: string[] = []

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!
    if (arg === '--json') {
      jsonMode = true
    } else if (arg === '--effects') {
      enableEffects = true
    } else if (arg === '--pure') {
      enableEffects = true
      requirePure = true
    } else if (arg === '--no-alloc') {
      enableEffects = true
      forbidden.add('Alloc')
    } else if (arg === '--deterministic') {
      enableEffects = true
      for (const eff of ['Nondet', 'Fs', 'Net', 'Ffi', 'GlobalState', 'UnknownCall'] as const) {
        forbidden.add(eff)
      }
    } else if (arg === '--no-ffi') {
      enableEffects = true
      forbidden.add('Ffi')
    } else if (arg === '--safe-int') {
      checkSafeInt = true
    } else if (arg === '--zero-trust-cache') {
      cacheMode = 'ZeroTrustReplay'
    } else if (arg === '--fast-skip-cache') {
      cacheMode = 'FastSkip'
    } else if (arg === '--cache') {
      i += 1
      if (i >= argv.length) {
        err('gdp-wired: --cache requires a file path')
        return Promise.resolve(2)
      }
      cacheFile = argv[i]
    } else if (arg.startsWith('-')) {
      err(`gdp-wired ${cmd}: unknown option ${arg}`)
      return Promise.resolve(2)
    } else {
      targets.push(arg)
    }
  }

  if (targets.length === 0) {
    err(`gdp-wired ${cmd}: expected at least one TypeScript file or directory`)
    return Promise.resolve(2)
  }

  const filePaths: string[] = []
  try {
    for (const t of targets) collectTsFiles(t, filePaths)
  } catch (e) {
    err(`gdp-wired ${cmd}: ${e instanceof Error ? e.message : String(e)}`)
    return Promise.resolve(2)
  }
  const uniqueFiles = [...new Set(filePaths)].sort()
  if (uniqueFiles.length === 0) {
    err(`gdp-wired ${cmd}: no TypeScript files found`)
    return Promise.resolve(2)
  }

  const files: Record<string, string> = {}
  for (const fp of uniqueFiles) {
    files[fp] = fs.readFileSync(fp, 'utf8')
  }

  const policy: TsEffectPolicy = {
    ...(requirePure ? {requirePure: true} : {}),
    ...(forbidden.size > 0 ? {forbid: [...forbidden]} : {}),
  }

  if (cmd === 'effects') {
    const eff = analyzeTsEffects(files, policy)
    if (jsonMode) {
      out(JSON.stringify(eff, null, 2))
    } else {
      for (const fn of eff.functions) {
        const list = fn.effects.length ? fn.effects.join(', ') : 'pure'
        out(`  ${fn.qualifiedName}: [${list}] (pure=${fn.isPure})`)
      }
      for (const v of eff.violations) {
        out(`  VIOLATION [${v.fnName}]: ${v.message}`)
      }
      out(`gdp-wired effects: ${eff.functions.length} function(s), ${eff.violations.length} violation(s) [${eff.clean ? 'CLEAN' : 'FAILED'}]`)
    }
    return Promise.resolve(eff.clean ? 0 : 1)
  }

  const result = verifyTsProject(files, {
    cachePath: cacheFile,
    mode: cacheMode,
    effectPolicy: enableEffects ? policy : undefined,
    verifyOptions: {checkSafeInt},
  })

  if (jsonMode) {
    out(JSON.stringify(result, null, 2))
  } else {
    const tr = result.trustReport
    out(`gdp-wired check-fn: ${uniqueFiles.length} file(s) — proved=${tr.proved.length}, unproved=${tr.unproved.length}, dirty=${result.invalidation.dirtyDefs.length}, cutoff=${result.invalidation.cutoffDefs.length}, clean=${result.invalidation.cleanDefs.length} [${tr.isClean ? 'CLEAN' : 'FAILED'}]`)
    for (const u of tr.unproved) {
      out(`  UNPROVED [${u.scope}] ${u.name}: ${u.detail}`)
    }
  }
  return Promise.resolve(result.trustReport.isClean ? 0 : 1)
}
