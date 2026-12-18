// Standalone Bun 1.5 AOT entrypoint for `gdp-wired-agent-consult` (data-only MCP server + self-spawned worker).
// Built via `bun scripts/build-agent-consult.ts` (`bun compile --trim --disallow-code-generation-from-strings=strict`).
// Keeps the exact same security posture as `cli.ts`: rejects all CLI arguments and runs each consultation inside an
// isolated child process spawned with `GDP_AGENT_CONSULT_WORKER=1` and `GDP_WORK_FULL=1`, without bundling
// `source-service.ts`, `core/cli.ts`, or `typescript`.
import {serveStdio} from './session.ts'
import {execute,failure} from './service.ts'
import {wireJSON} from './protocol.ts'

process.exitCode=2
let settled=false,reported=false
const onUnsettled=(ev:string)=>{if(settled||reported)return;reported=true;process.exitCode=2;process.stderr.write(`gdp-wired: the check did not complete (${ev})\n`)}
process.on('beforeExit',()=>onUnsettled('beforeExit'))
process.on('exit',()=>onUnsettled('exit'))

if(process.env.GDP_AGENT_CONSULT_WORKER==='1'){
  let data=''
  try{
    for await(const chunk of process.stdin){data+=chunk.toString();if(Buffer.byteLength(data)>131072)throw Error('worker input exceeds128KiB')}
    const request=JSON.parse(data) as {tool:unknown,args:unknown}
    const value=execute(request.tool,request.args)
    process.stdout.write(wireJSON(value)+'\n')
    settled=true;process.exitCode=0
  }catch(e){settled=true;process.stdout.write(wireJSON(failure('worker',e))+'\n');process.exitCode=1}
}else if(process.argv.length>2){
  settled=true
  process.stderr.write('Usage: gdp-wired-agent-consult (stdio MCP; accepts no arguments)\n')
  process.exitCode=2
}else{
  try{
    await serveStdio({workspaceRoots:[],selfWorker:true})
    settled=true
    if(process.exitCode===2)process.exitCode=0
  }catch(e){settled=true;process.stderr.write(String(e)+'\n');process.exitCode=1}
}
