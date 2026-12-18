import {createHash} from 'node:crypto'
import type {Machine, E, C, Law, MapUpdate} from '../../core/machine.ts'
import type {StepLaw} from '../../kernel/kernel.ts'

export type Tool = 'prove' | 'why_not' | 'suggest' | 'check_change' | 'audit' | 'bounds' | 'synthesize_guard' | 'check_conflicts' | 'status' | 'check'
export type Unit = {unit:string, rule:Machine}
export type ConflictUnit = {unit:string, rule:Machine, laws?:Law[], stepLaws?:StepLaw[], bindings?:Record<string,string>}
export type Budget = {work:number, apiCalls:number, depth:number, bound:number, candidates:number}
export type Request = {tool:Tool, file?:string, unit?:string, revision?:string, subject?:Unit, subjects?:ConflictUnit[], before?:Unit, after?:Unit, laws?:Law[], stepLaws?:StepLaw[], nearMisses?:Law[], flag?:string, reads?:string[], target?:E, over?:E[], direction?:'upper'|'lower'|'both', budget:Budget}
export type Json = null | boolean | number | string | Json[] | {[key:string]:Json}
export class Refusal extends Error {
  constructor(readonly code:string, readonly fix:string, message:string) { super(message); this.name='Refusal' }
}
export function refuse(code:string,fix:string,message:string):never{throw new Refusal(code,fix,message)}
export const canonical=(x:unknown):string=>JSON.stringify(x,(_k,v)=>typeof v==='bigint'?v.toString():v&&typeof v==='object'&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v)
export const digest=(x:unknown):string=>createHash('sha256').update(canonical(x)).digest('hex')
export const revision=(u:Unit,laws:Law[],stepLaws?:StepLaw[])=>stepLaws?.length?digest({rule:u.rule,laws,stepLaws}):digest({rule:u.rule,laws})
function object(v:unknown,path:string,keys:string[]):Record<string,unknown>{
  if(!v||typeof v!=='object'||Array.isArray(v))return refuse('invalid-input',`Supply an object at ${path}.`,`${path} must be an object`)
  for(const k of Object.keys(v))if(!keys.includes(k))refuse('unsupported-field',`Remove ${path}.${k}; supported fields: ${keys.join(', ')}.`,`Unsupported field ${path}.${k}`)
  return v as Record<string,unknown>
}
function name(v:unknown,path:string):string {
  if(typeof v!=='string'||!/^[A-Za-z_][A-Za-z0-9_]{0,63}$/.test(v)||v in Object.prototype||v.startsWith('a_')||v.startsWith('b_'))return refuse('unsupported-name',`Use a unique ordinary identifier at ${path}, without a_/b_ prefixes or prototype names.`,`Unsupported identifier at ${path}`)
  return v
}
function integer(v:unknown,path:string,min=0,max=1_000_000):number {if(typeof v!=='number'||!Number.isSafeInteger(v)||v<min||v>max)return refuse('invalid-bound',`Use an integer ${min}..${max} at ${path}.`,`Invalid numeric bound at ${path}`);return v}
function names(v:unknown,path:string,max=6):string[]{if(!Array.isArray(v)||v.length>max)refuse('unsupported-shape',`Supply at most ${max} names at ${path}.`,`${path} is not a supported name list`);return (v as unknown[]).map((x,i)=>name(x,`${path}[${i}]`))}
function text(v:unknown,path:string):string{if(typeof v!=='string'||!v.length||v.length>160||v.split('').some(c=>c.charCodeAt(0)<32))refuse('invalid-input',`Supply 1..160 printable characters at ${path}.`,`Invalid text at ${path}`);return v as string}
function expression(v:unknown,allowed:Set<string>,allowedMaps:Set<string>,path:string,depth=0,nodes={n:0},allowedFlags:Set<string>=new Set()):E {
  if(depth>16||++nodes.n>256)refuse('input-budget-exceeded','Reduce expression depth to16 and nodes to256.','Expression exceeds the structural budget')
  const p=v as Record<string,unknown>, op=p?.op
  const child=(x:unknown,k:string)=>expression(x,allowed,allowedMaps,`${path}.${k}`,depth+1,nodes,allowedFlags)
  if(op==='var'){
    object(v,path,['op','name'])
    const raw=p.name
    if(typeof raw!=='string'||!raw.length)refuse('unsupported-name',`Use a declared identifier at ${path}.name.`,`Invalid variable at ${path}.name`)
    if(!allowed.has(raw)){
      // Validate identifier shape before reporting unbound-name so malformed/prototype names keep unsupported-name.
      const base=raw.endsWith("'")?raw.slice(0,-1):raw
      name(base,path+'.name')
      refuse('unbound-name',`Declare ${raw} in the relevant state/parameter/input/forall scope.`,`Unbound name ${raw}`)
    }
    return {op,name:raw}
  }
  if(op==='const'){object(v,path,['op','value']);return {op,value:integer(p.value,path+'.value',0,Number.MAX_SAFE_INTEGER)}}
  if(op==='add'||op==='sub'||op==='min'||op==='max'){object(v,path,['op','a','b']);return {op,a:child(p.a,'a'),b:child(p.b,'b')}}
  if(op==='mul'){object(v,path,['op','k','a']);return {op,k:integer(p.k,path+'.k',0,1000),a:child(p.a,'a')}}
  if(op==='get'){
    object(v,path,['op','map','key'])
    const raw=p.map
    if(typeof raw!=='string'||!raw.length)refuse('unsupported-name',`Use a declared map identifier at ${path}.map.`,`Invalid map at ${path}.map`)
    if(!allowedMaps.has(raw)){
      const base=raw.endsWith("'")?raw.slice(0,-1):raw
      name(base,path+'.map')
      refuse('unbound-map',`Declare ${raw} in rule.maps (or primed in stepLaws.then).`,`Unbound map ${raw}`)
    }
    return {op,map:raw,key:child(p.key,'key')}
  }
  if(op==='if'){object(v,path,['op','c','then','else']);return {op,c:condition(p.c,allowed,allowedMaps,path+'.c',depth+1,nodes,allowedFlags),then:child(p.then,'then'),else:child(p.else,'else')}}
  return refuse('unsupported-expression','Use natural var/const/add/sub/min/max/mul/get/if AST. Functions, code and external calls are not supported by this data-only surface.',`Unsupported expression at ${path}`)
}
function condition(v:unknown,allowed:Set<string>,allowedMaps:Set<string>,path:string,depth=0,nodes={n:0},allowedFlags:Set<string>=new Set()):C {
  if(depth>16||++nodes.n>256)refuse('input-budget-exceeded','Reduce condition depth to16 and nodes to256.','Condition exceeds the structural budget')
  const p=v as Record<string,unknown>,op=p?.op
  if(op==='<'||op==='<='||op==='='){object(v,path,['op','a','b']);return {op,a:expression(p.a,allowed,allowedMaps,path+'.a',depth+1,nodes,allowedFlags),b:expression(p.b,allowed,allowedMaps,path+'.b',depth+1,nodes,allowedFlags)}}
  if(op==='and'||op==='or'){object(v,path,['op','xs']);if(!Array.isArray(p.xs)||p.xs.length>16)refuse('unsupported-shape','Use at most16 conditions in xs.','Invalid condition list');return {op,xs:(p.xs as unknown[]).map((x,i)=>condition(x,allowed,allowedMaps,`${path}.xs[${i}]`,depth+1,nodes,allowedFlags))}}
  if(op==='not'){object(v,path,['op','x']);return {op,x:condition(p.x,allowed,allowedMaps,path+'.x',depth+1,nodes,allowedFlags)}}
  if(op==='flag'){
    object(v,path,['op','name'])
    const fn=name(p.name,path+'.name')
    if(!allowedFlags.has(fn))refuse('unbound-flag',`Declare ${fn} earlier in rule.step.flags.`,`Unbound flag ${fn}`)
    return {op:'flag',name:fn}
  }
  return refuse('unsupported-condition','Use comparisons (<, <=, =), and/or/not/flag; functions or nested quantifiers need a later validated surface.',`Unsupported condition at ${path}`)
}
function mapUpdate(v:unknown,allVars:Set<string>,mapNames:Set<string>,path:string,allowedFlags:Set<string>):MapUpdate {
  if(!v||typeof v!=='object'||Array.isArray(v))refuse('invalid-input',`Supply a point ({key,value}) or broadcast ({each,value}) map update at ${path}.`,`${path} must be an object`)
  const p=v as Record<string,unknown>
  if('each' in p){
    object(v,path,['each','value'])
    const k=name(p.each,path+'.each')
    if(allVars.has(k)||mapNames.has(k))refuse('ambiguous-name',`Choose a fresh key binder name at ${path}.each.`,`Binder ${k} overlaps rule names`)
    return {each:k,value:expression(p.value,new Set([...allVars,k]),mapNames,path+'.value',0,{n:0},allowedFlags)}
  }
  object(v,path,['key','value'])
  return {key:expression(p.key,allVars,mapNames,path+'.key',0,{n:0},allowedFlags),value:expression(p.value,allVars,mapNames,path+'.value',0,{n:0},allowedFlags)}
}
function unit(v:unknown,path:string):Unit {
  const u=object(v,path,['unit','rule']), id=name(u.unit,path+'.unit'),r=object(u.rule,path+'.rule',['name','params','inputs','state','maps','step','pre','assume'])
  const params=names(r.params,path+'.rule.params',3), inputs=names(r.inputs,path+'.rule.inputs',3)
  const stateObj=r.state===undefined?{}:object(r.state,path+'.rule.state',Object.keys((r.state??{}) as object)), stateNames=Object.keys(stateObj).map(k=>name(k,path+'.rule.state'))
  const mapsObj=r.maps===undefined?undefined:object(r.maps,path+'.rule.maps',Object.keys((r.maps??{}) as object)), mapNames=mapsObj?Object.keys(mapsObj).map(k=>name(k,path+'.rule.maps')):[]
  if(stateNames.length>6||mapNames.length>4||(stateNames.length+mapNames.length)<1||params.length>3||inputs.length>3)
    refuse('unsupported-shape','Use 0..6 scalar state fields, 0..4 maps (at least one state field or map total), and at most 3 params/inputs.','Rule size exceeded')
  const step=object(r.step,path+'.rule.step',['flags','state','maps'])
  const stepFlagsRaw=step.flags===undefined?undefined:object(step.flags,path+'.rule.step.flags',Object.keys((step.flags??{}) as object))
  const flagNames=stepFlagsRaw?Object.keys(stepFlagsRaw).map(k=>name(k,path+'.rule.step.flags')):[]
  if(flagNames.length>6)refuse('unsupported-shape','Use at most 6 step flags.','Flag count exceeded')
  const all=[...params,...inputs,...stateNames,...mapNames,...flagNames];if(new Set(all).size!==all.length)refuse('ambiguous-name','Give each state, map, flag, parameter and input a distinct name.','Variable, flag or map names overlap')
  const stepStateRaw=step.state===undefined?{}:object(step.state,path+'.rule.step.state',stateNames)
  const stepMapsRaw=step.maps===undefined?undefined:object(step.maps,path+'.rule.step.maps',mapNames)
  if(stateNames.length&&Object.keys(stepStateRaw).length!==stateNames.length)refuse('invalid-input',`Provide step.state updates for every declared state field at ${path}.rule.step.state.`,`Missing state update in ${path}.rule.step.state`)
  const allVars=new Set([...params,...inputs,...stateNames]), mapSet=new Set(mapNames), noMaps=new Set<string>()
  const initial=Object.fromEntries(stateNames.map(k=>[k,expression(stateObj[k],new Set(params),noMaps,`${path}.rule.state.${k}`)]))
  const mapsInit=mapsObj?Object.fromEntries(mapNames.map(k=>[k,integer(mapsObj[k],`${path}.rule.maps.${k}`,0,Number.MAX_SAFE_INTEGER)])):undefined
  const declaredFlags=new Set<string>()
  let updateFlags:Record<string,C>|undefined
  if(stepFlagsRaw){
    updateFlags={}
    for(const fk of flagNames){
      updateFlags[fk]=condition(stepFlagsRaw[fk],allVars,mapSet,`${path}.rule.step.flags.${fk}`,0,{n:0},declaredFlags)
      declaredFlags.add(fk)
    }
  }
  const updateState=Object.fromEntries(Object.entries(stepStateRaw).map(([k,x])=>[k,expression(x,allVars,mapSet,`${path}.rule.step.state.${k}`,0,{n:0},declaredFlags)]))
  const updateMaps=stepMapsRaw?Object.fromEntries(Object.entries(stepMapsRaw).map(([k,x])=>[k,mapUpdate(x,allVars,mapSet,`${path}.rule.step.maps.${k}`,declaredFlags)])):undefined
  return {unit:id,rule:{
    name:text(r.name,path+'.rule.name'),params,inputs,state:initial,
    ...(mapsInit!==undefined?{maps:mapsInit}:{}),
    step:{...(updateFlags!==undefined?{flags:updateFlags}:{}),...(stateNames.length?{state:updateState}:{state:{}}),...(updateMaps!==undefined?{maps:updateMaps}:{})},
    ...(r.pre===undefined?{}:{pre:condition(r.pre,new Set(params),noMaps,path+'.rule.pre')}),
    ...(r.assume===undefined?{}:{assume:condition(r.assume,allVars,mapSet,path+'.rule.assume',0,{n:0},declaredFlags)}),
  }}
}
function laws(v:unknown,u:Unit,path:string):Law[]{
  if(!Array.isArray(v)||v.length<1||v.length>8)refuse('invalid-laws',`Supply 1..8 named laws at ${path}.`,'Empty or oversized law list')
  const seen=new Set<string>(), mapSet=new Set(Object.keys(u.rule.maps??{})), reserved=new Set([...u.rule.params,...u.rule.inputs,...Object.keys(u.rule.state),...mapSet])
  return (v as unknown[]).map((x,i)=>{
    const p=object(x,`${path}[${i}]`,['name','forall','holds']),n=text(p.name,`${path}[${i}].name`)
    if(seen.has(n))refuse('duplicate-law','Use a unique name for each law.',`Repeated law ${n}`)
    seen.add(n)
    let fk:string|undefined
    if(p.forall!==undefined){
      fk=name(p.forall,`${path}[${i}].forall`)
      if(reserved.has(fk))refuse('ambiguous-name',`Choose a fresh key name for ${path}[${i}].forall.`, `Binder ${fk} overlaps rule names`)
    }
    const scope=new Set([...u.rule.params,...Object.keys(u.rule.state),...(fk?[fk]:[])])
    return {name:n,...(fk?{forall:fk}:{}),holds:condition(p.holds,scope,mapSet,`${path}[${i}].holds`)}
  })
}
function stepLaws(v:unknown,u:Unit,path:string):StepLaw[]{
  if(!Array.isArray(v)||v.length<1||v.length>8)refuse('invalid-laws',`Supply 1..8 named stepLaws at ${path}.`,'Empty or oversized stepLaw list')
  const seen=new Set<string>(), stateNames=Object.keys(u.rule.state), mapNames=Object.keys(u.rule.maps??{})
  const mapSet=new Set(mapNames), primedMaps=new Set([...mapNames,...mapNames.map(m=>`${m}'`)])
  const reserved=new Set([...u.rule.params,...u.rule.inputs,...stateNames,...mapNames])
  return (v as unknown[]).map((x,i)=>{
    const p=object(x,`${path}[${i}]`,['name','forall','when','then']),n=text(p.name,`${path}[${i}].name`)
    if(seen.has(n))refuse('duplicate-law','Use a unique name for each step law.',`Repeated step law ${n}`)
    seen.add(n)
    let fk:string|undefined
    if(p.forall!==undefined){
      fk=name(p.forall,`${path}[${i}].forall`)
      if(reserved.has(fk))refuse('ambiguous-name',`Choose a fresh key name for ${path}[${i}].forall.`,`Binder ${fk} overlaps rule names`)
    }
    const beforeVars=new Set([...u.rule.params,...u.rule.inputs,...stateNames,...(fk?[fk]:[])])
    const afterVars=new Set([...beforeVars,...stateNames.map(s=>`${s}'`)])
    const flagSet=new Set(Object.keys(u.rule.step.flags??{}))
    return {
      name:n,
      ...(fk?{forall:fk}:{}),
      ...(p.when===undefined?{}:{when:condition(p.when,beforeVars,mapSet,`${path}[${i}].when`,0,{n:0},flagSet)}),
      then:condition(p.then,afterVars,primedMaps,`${path}[${i}].then`,0,{n:0},flagSet),
    }
  })
}
export function parseRequest(tool:unknown,value:unknown):Request {
  if(!['prove','why_not','suggest','check_change','audit','bounds','synthesize_guard','check_conflicts','status','check'].includes(tool as string))refuse('unknown-tool','Choose prove, why_not, suggest, check_change, audit, bounds, synthesize_guard, check_conflicts, status or check.','Unknown tool')
  const t=tool as Tool
  const allowedArgs=t==='check'?['file','budget']:t==='status'?['unit','revision']:t==='check_change'?['before','after','laws','stepLaws','budget']:t==='check_conflicts'?['subjects','budget']:t==='why_not'?['subject','laws','budget']:t==='suggest'?['subject','laws','stepLaws','nearMisses','budget']:t==='audit'?['subject','laws','stepLaws','budget']:t==='bounds'?['subject','target','over','direction','laws','budget']:t==='synthesize_guard'?['subject','flag','laws','stepLaws','reads','budget']:['subject','laws','stepLaws','budget']
  const p=object(value,'arguments',allowedArgs)
  const b=object(p.budget??{},'budget',['work','apiCalls','depth','bound','candidates'])
  const budget={work:integer(b.work??500_000,'budget.work',0,5_000_000),apiCalls:integer(b.apiCalls??24,'budget.apiCalls',0,64),depth:integer(b.depth??3,'budget.depth',0,4),bound:integer(b.bound??2,'budget.bound',0,3),candidates:integer(b.candidates??64,'budget.candidates',1,256)}
  if(t==='check'){if(typeof p.file!=='string'||!p.file.length||p.file.length>4096||Array.from(p.file).some(c=>c.charCodeAt(0)<32))refuse('invalid-file','Supply an absolute local regular-file path under a server-configured root.','Invalid workspace file');return {tool:t,file:p.file as string,budget}}
  if(t==='status'){const rev=p.revision;if(typeof rev!=='string'||!/^[a-f0-9]{64}$/.test(rev))refuse('missing-revision','Pass the revision digest returned by prove/check_change.','Status requires an exact revision');return {tool:t,unit:name(p.unit,'unit'),revision:rev as string,budget}}
  if(t==='check_conflicts'){
    if(!Array.isArray(p.subjects)||p.subjects.length<2||p.subjects.length>8)refuse('unsupported-shape','Supply 2..8 rule entries in subjects.','check_conflicts requires 2..8 subjects')
    const seenUnits=new Set<string>()
    const subjects=(p.subjects as unknown[]).map((raw,i)=>{
      const item=object(raw,`subjects[${i}]`,['unit','rule','laws','stepLaws','bindings'])
      const u=unit({unit:item.unit,rule:item.rule},`subjects[${i}]`)
      if(seenUnits.has(u.unit))refuse('duplicate-unit','Give each entry in subjects a unique unit name.',`Repeated unit ${u.unit}`)
      seenUnits.add(u.unit)
      const ls=item.laws===undefined?undefined:laws(item.laws,u,`subjects[${i}].laws`)
      const sl=item.stepLaws===undefined?undefined:stepLaws(item.stepLaws,u,`subjects[${i}].stepLaws`)
      let bindings:Record<string,string>|undefined
      if(item.bindings!==undefined){
        const bo=object(item.bindings,`subjects[${i}].bindings`,Object.keys((item.bindings??{}) as object))
        if(Object.keys(bo).length>12)refuse('unsupported-shape','Supply at most 12 alias bindings per entry.','Too many bindings')
        bindings=Object.fromEntries(Object.entries(bo).map(([k0,v0])=>[name(k0,`subjects[${i}].bindings`),name(v0,`subjects[${i}].bindings.${k0}`)]))
      }
      return {unit:u.unit,rule:u.rule,...(ls?{laws:ls}:{}),...(sl?{stepLaws:sl}:{}),...(bindings?{bindings}:{})}
    })
    return {tool:t,subjects,budget}
  }
  if(t==='check_change'){
    const before=unit(p.before,'before'),after=unit(p.after,'after')
    if(before.unit!==after.unit||canonical(before.rule.params)!==canonical(after.rule.params)||canonical(before.rule.inputs)!==canonical(after.rule.inputs)||canonical(Object.keys(before.rule.state).sort())!==canonical(Object.keys(after.rule.state).sort())||canonical(Object.keys(before.rule.maps??{}).sort())!==canonical(Object.keys(after.rule.maps??{}).sort()))
      refuse('unsupported-correspondence','Use matching unit/state/map/parameter/input names; explicit renaming relations are not supported.','Cannot infer revision correspondence')
    const ls=laws(p.laws,before,'laws')
    const sl=p.stepLaws===undefined?undefined:stepLaws(p.stepLaws,before,'stepLaws')
    return {tool:t,before,after,laws:ls,...(sl?{stepLaws:sl}:{}),budget}
  }
  const subject=unit(p.subject,'subject')
  if(t==='audit'){
    const ls=p.laws===undefined?[]:laws(p.laws,subject,'laws')
    const sl=p.stepLaws===undefined?undefined:stepLaws(p.stepLaws,subject,'stepLaws')
    return {tool:t,subject,laws:ls,...(sl?{stepLaws:sl}:{}),budget}
  }
  if(t==='bounds'){
    const stateScope=new Set([...subject.rule.params,...Object.keys(subject.rule.state)]), noMaps=new Set<string>()
    const target=expression(p.target,stateScope,noMaps,'target')
    const over=p.over===undefined?undefined:(!Array.isArray(p.over)||p.over.length>4?refuse('unsupported-shape','Supply at most 4 basis expressions in over.','Invalid over basis list'):(p.over as unknown[]).map((e,i)=>expression(e,new Set(subject.rule.params),noMaps,`over[${i}]`)))
    const dir=p.direction??'upper'
    if(dir!=='upper'&&dir!=='lower'&&dir!=='both')refuse('invalid-input','Use direction upper, lower, or both.','Invalid direction')
    const ls=p.laws===undefined?[]:laws(p.laws,subject,'laws')
    return {tool:t,subject,target,...(over?{over}:{}),direction:dir,laws:ls,budget}
  }
  if(t==='synthesize_guard'){
    const flag=name(p.flag,'flag')
    if(!(flag in (subject.rule.step.flags??{})))refuse('unbound-flag',`Declare flag ${flag} in subject.rule.step.flags.`,`No flag ${flag} on subject`)
    const ls=laws(p.laws,subject,'laws')
    const sl=p.stepLaws===undefined?undefined:stepLaws(p.stepLaws,subject,'stepLaws')
    const reads=p.reads===undefined?undefined:names(p.reads,'reads',12)
    return {tool:t,subject,flag,laws:ls,...(sl?{stepLaws:sl}:{}),...(reads?{reads}:{}),budget}
  }
  const ls=laws(p.laws,subject,'laws')
  const sl=p.stepLaws===undefined?undefined:stepLaws(p.stepLaws,subject,'stepLaws')
  if(t!=='suggest'&&p.nearMisses!==undefined)refuse('unsupported-field','Pass nearMisses only to suggest.','nearMisses is not valid for this tool')
  return {tool:t,subject,laws:ls,...(sl?{stepLaws:sl}:{}),budget,...(p.nearMisses===undefined?{}:{nearMisses:laws(p.nearMisses,subject,'nearMisses')})}
}
export const toolNames:Tool[]=['prove','why_not','suggest','check_change','audit','bounds','synthesize_guard','check_conflicts','status','check']
export const toolDescriptions:Record<Tool,string>={check:'Execute the CLI engine on Python/plain TypeScript in server-configured trusted roots. Executes project code, not an OS sandbox. No roots means refused.',prove:'Check scalar natural and 1-key map rule laws (plus optional 1-step stepLaws) with existing kernel proofs; only checked proofs are proven.',why_not:'Find an existing interpreter-checked shortest counterexample within explicit finite depth/value bounds (scalars and 1-key maps).',suggest:'Call inferLaws and check supplied near-miss candidates; return pasteable source and real bounded counterexamples.',check_change:'Compare two revisions against the same laws (and optional stepLaws) and existing compose refinement; distinguish lost proof from a real counterexample.',audit:'Audit a rule for unsatisfiable pre/assume, dead or always-true flags, vacuous step-law triggers, and shadowed conditional branches (kernel-checked).',bounds:'Compute the tightest provable linear upper and/or lower bound on a scalar state expression over basis params, with a concrete witness run if tight.',synthesize_guard:'Synthesize the weakest guard for a named step flag via Fourier-Motzkin projection so all laws hold, verified by the kernel with tightness witness.',check_conflicts:'Detect schema/init mismatches, contradictory pre/laws, pairwise Owicki-Gries shared-state interference, and cross-rule disabled flags across 2..8 rules.',status:'Read evidence observed by this process for an exact unit/revision; never trust a caller-supplied label.'}
// Never silently turn a diagnostic Infinity/NaN into JSON null. Exact integer
// diagnostics are tagged; inputs still accept only validated natural literals.
export function wireJSON(value:unknown):string {
  const encoded=JSON.stringify(value,(_key,v:unknown)=>{
    if(typeof v==='number'&&!Number.isFinite(v))refuse('nonfinite-output','Reduce/split the numeric example or use a separately validated exact-number surface.','An engine result contains a nonfinite number; no JSON result was published.')
    return typeof v==='bigint'?{type:'bigint',decimal:v.toString()}:v
  })
  if(encoded===undefined)refuse('unsupported-output','Request a supported data result.','The result is not JSON serializable.')
  return encoded
}

const idSchema={type:'string',pattern:'^[A-Za-z_][A-Za-z0-9_]{0,63}$'}
const varOrPrimedSchema={type:'string',pattern:"^[A-Za-z_][A-Za-z0-9_]{0,63}'?$"}
const obj=(properties:Record<string,unknown>,required=Object.keys(properties))=>({type:'object',additionalProperties:false,properties,required})
const ref=(name:string)=>({$ref:`#/$defs/${name}`})
const defs={
  term:{oneOf:[
    obj({op:{const:'var'},name:varOrPrimedSchema}),
    obj({op:{const:'const'},value:{type:'integer',minimum:0,maximum:Number.MAX_SAFE_INTEGER}}),
    obj({op:{enum:['add','sub','min','max']},a:ref('term'),b:ref('term')}),
    obj({op:{const:'mul'},k:{type:'integer',minimum:0,maximum:1000},a:ref('term')}),
    obj({op:{const:'get'},map:varOrPrimedSchema,key:ref('term')}),
    obj({op:{const:'if'},c:ref('condition'),then:ref('term'),else:ref('term')}),
  ]},
  condition:{oneOf:[obj({op:{enum:['<','<=','=']},a:ref('term'),b:ref('term')}),obj({op:{enum:['and','or']},xs:{type:'array',maxItems:16,items:ref('condition')}}),obj({op:{const:'not'},x:ref('condition')}),obj({op:{const:'flag'},name:idSchema})]},
  mapUpdate:{oneOf:[obj({key:ref('term'),value:ref('term')}),obj({each:idSchema,value:ref('term')})]},
  unit:obj({unit:idSchema,rule:obj({
    name:{type:'string',minLength:1,maxLength:160},
    params:{type:'array',maxItems:3,uniqueItems:true,items:idSchema},
    inputs:{type:'array',maxItems:3,uniqueItems:true,items:idSchema},
    state:{type:'object',maxProperties:6,additionalProperties:ref('term')},
    maps:{type:'object',maxProperties:4,additionalProperties:{type:'integer',minimum:0,maximum:Number.MAX_SAFE_INTEGER}},
    step:obj({
      flags:{type:'object',maxProperties:6,additionalProperties:ref('condition')},
      state:{type:'object',maxProperties:6,additionalProperties:ref('term')},
      maps:{type:'object',maxProperties:4,additionalProperties:ref('mapUpdate')},
    },[]),
    pre:ref('condition'),
    assume:ref('condition'),
  },['name','params','inputs','step'])}),
  laws:{type:'array',minItems:1,maxItems:8,items:obj({name:{type:'string',minLength:1,maxLength:160},forall:idSchema,holds:ref('condition')},['name','holds'])},
  stepLaws:{type:'array',minItems:1,maxItems:8,items:obj({name:{type:'string',minLength:1,maxLength:160},forall:idSchema,when:ref('condition'),then:ref('condition')},['name','then'])},
  budget:obj({work:{type:'integer',minimum:0,maximum:5000000,default:500000},apiCalls:{type:'integer',minimum:0,maximum:64,default:24},depth:{type:'integer',minimum:0,maximum:4,default:3},bound:{type:'integer',minimum:0,maximum:3,default:2},candidates:{type:'integer',minimum:1,maximum:256,default:64}},[]),
}
export const inputSchema=(tool:Tool)=>tool==='check'?{$defs:defs,...obj({file:{type:'string',minLength:1,maxLength:4096},budget:ref('budget')},['file'])}:tool==='status'?obj({unit:idSchema,revision:{type:'string',pattern:'^[a-f0-9]{64}$'}}):tool==='check_conflicts'?{$defs:defs,...obj({subjects:{type:'array',minItems:2,maxItems:8,items:obj({unit:idSchema,rule:defs.unit.properties.rule,laws:ref('laws'),stepLaws:ref('stepLaws'),bindings:{type:'object',maxProperties:12,additionalProperties:idSchema}},['unit','rule'])},budget:ref('budget')},['subjects'])}:tool==='audit'?{$defs:defs,...obj({subject:ref('unit'),laws:ref('laws'),stepLaws:ref('stepLaws'),budget:ref('budget')},['subject'])}:tool==='bounds'?{$defs:defs,...obj({subject:ref('unit'),target:ref('term'),over:{type:'array',maxItems:4,items:ref('term')},direction:{enum:['upper','lower','both']},laws:ref('laws'),budget:ref('budget')},['subject','target'])}:tool==='synthesize_guard'?{$defs:defs,...obj({subject:ref('unit'),flag:idSchema,laws:ref('laws'),stepLaws:ref('stepLaws'),reads:{type:'array',maxItems:12,items:idSchema},budget:ref('budget')},['subject','flag','laws'])}:{$defs:defs,...obj(tool==='check_change'?{before:ref('unit'),after:ref('unit'),laws:ref('laws'),stepLaws:ref('stepLaws'),budget:ref('budget')}:tool==='why_not'?{subject:ref('unit'),laws:ref('laws'),budget:ref('budget')}:tool==='suggest'?{subject:ref('unit'),laws:ref('laws'),stepLaws:ref('stepLaws'),nearMisses:ref('laws'),budget:ref('budget')}:{subject:ref('unit'),laws:ref('laws'),stepLaws:ref('stepLaws'),budget:ref('budget')},tool==='check_change'?['before','after','laws']:['subject','laws'])}
