// Parse, never import, the caller's file. This is a deliberately closed subset:
// one input binding, flat method chains, no mutable or captured state.
import {createHash} from 'node:crypto'
import ts from 'typescript'
import {Refusal, sourceOf, syntaxError, tooDeep, type Source} from '../../core/extract-read.ts'
import type {Base, Op, Program} from './language.ts'

export type Target = {source: Source, entry: string}
export type Plan = {entry: string, sha256: string, before: Op[], base: Base, after: Op[]}
export const lower = (p: Plan): Program => [p.base,...p.before,...p.after]

type Fn = ts.FunctionDeclaration | ts.ArrowFunction
function unwrap(e: ts.Expression): ts.Expression {
  while (ts.isParenthesizedExpression(e)) e = e.expression
  return e
}
function boolArray(t: ts.TypeNode | undefined) {
  if (t && ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) t = t.type
  return t && ts.isArrayTypeNode(t) && t.elementType.kind === ts.SyntaxKind.BooleanKeyword
}

function read(code: string, file: string, entry: string): Plan {
  if (!/\.[cm]?ts$/.test(file) || /\.d\.[cm]?ts$/.test(file)) throw new Refusal(file,'expected a TypeScript implementation')
  const error = syntaxError(code,file)
  if (error) throw new Refusal(file,error)
  const sf = ts.createSourceFile(file,code,ts.ScriptTarget.ESNext,true,ts.ScriptKind.TS)
  function reject(n: ts.Node, why: string): never {
    const p = sf.getLineAndCharacterOfPosition(n.getStart(sf))
    throw new Refusal(file + ':' + (p.line+1) + ':' + (p.character+1),why)
  }
  let selected: Fn | undefined
  for (const st of sf.statements) {
    if (ts.isEmptyStatement(st)) continue
    if (ts.canHaveModifiers(st) && ts.getModifiers(st)?.some(m => m.kind !== ts.SyntaxKind.ExportKeyword) ||
        ts.canHaveDecorators(st) && ts.getDecorators(st)?.length) reject(st,'only plain or exported functions')
    if (ts.isFunctionDeclaration(st) && st.name && st.body && !st.asteriskToken) {
      if (st.name.text === entry) selected = st
    } else if (ts.isVariableStatement(st) && st.declarationList.flags & ts.NodeFlags.Const &&
               st.declarationList.declarations.length === 1) {
      const d = st.declarationList.declarations[0]!
      const init = d.initializer && unwrap(d.initializer)
      if (!ts.isIdentifier(d.name) || !init || !ts.isArrowFunction(init)) reject(d,'expected a named const arrow')
      if (d.name.text === entry) selected = init
    } else reject(st,'only function declarations and const arrows at top level')
  }
  if (!selected) throw new Refusal(file,'no function named ' + entry)

  function names(fn: Fn): string[] {
    if (fn.typeParameters || fn.modifiers?.some(m => m.kind !== ts.SyntaxKind.ExportKeyword))
      reject(fn,'expected a plain synchronous function')
    const ids = fn.parameters.map(p => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken || p.questionToken || p.modifiers ||
          ['this','arguments','eval'].includes(p.name.text)) reject(p,'expected a simple parameter')
      return p.name.text
    })
    if (new Set(ids).size !== ids.length) reject(fn,'duplicate parameter')
    return ids
  }
  function returned(fn: Fn): ts.Expression {
    const body = fn.body
    if (!body) reject(fn,'missing body')
    if (!ts.isBlock(body)) return unwrap(body)
    const first = body.statements[0]
    if (body.statements.length !== 1 || !first || !ts.isReturnStatement(first) || !first.expression)
      reject(body,'expected a single return expression')
    return unwrap(first.expression)
  }
  function method(e: ts.Expression) {
    if (!ts.isCallExpression(e) || e.questionDotToken || e.typeArguments ||
        !ts.isPropertyAccessExpression(e.expression) || e.expression.questionDotToken ||
        !ts.isIdentifier(e.expression.name)) reject(e,'expected a direct array method call')
    return {name:e.expression.name.text, args:e.arguments, receiver:unwrap(e.expression.expression), node:e}
  }
  const inputs = names(selected)
  if (inputs.length !== 1 || !boolArray(selected.parameters[0]?.type) || (selected.type && !boolArray(selected.type)))
    reject(selected,'expected one boolean[] input and a Boolean array result')
  let root = returned(selected)
  const calls = []
  while (!ts.isIdentifier(root)) {
    const call = method(root)
    calls.push(call)
    root = call.receiver
  }
  if (root.text !== inputs[0]) reject(root,'chain must start at the input')
  calls.reverse()
  const before: Op[] = [], after: Op[] = []
  let base: Base | undefined
  for (let i=0; i<calls.length; i++) {
    const {name,args,node} = calls[i]!
    const ops = base ? after : before
    if (name === 'toReversed' && !args.length) { ops.push('reverse'); continue }
    if (name !== 'map' && name !== 'flatMap') reject(node,'unsupported method ' + name)
    const fn = args[0] && unwrap(args[0])
    if (args.length !== 1 || !fn || !ts.isArrowFunction(fn)) reject(node,'expected one arrow callback')
    const params = names(fn)
    let body = returned(fn)
    if (name === 'map') {
      if (params.length > 1) reject(fn,'map may only read the element')
      if (body.kind === ts.SyntaxKind.TrueKeyword) ops.push('one')
      else if (body.kind === ts.SyntaxKind.FalseKeyword) ops.push('zero')
      else {
        const negation = ts.isPrefixUnaryExpression(body) && body.operator === ts.SyntaxKind.ExclamationToken ? body : undefined
        if (negation) body = unwrap(negation.operand)
        if (!ts.isIdentifier(body) || body.text !== params[0]) reject(body,'expected the element, its negation or a Boolean literal')
        ops.push(negation ? 'not' : 'id')
      }
      continue
    }
    if (base) reject(node,'only one copying step is supported')
    if (params.length > 3) reject(fn,'flatMap takes at most three parameters')
    base = 'square'
    if (ts.isCallExpression(body)) {
      const inner = method(body), outer = calls[i+1]
      if (inner.name !== 'toReversed' || inner.args.length || outer?.name !== 'toReversed' || outer.args.length)
        reject(body,'expected paired inner and outer toReversed()')
      base = 'reverseCopy'
      body = inner.receiver
      i++
    }
    // The third argument is the current array. The original binding aliases it
    // only before any transformations and only if no parameter shadows it.
    if (!ts.isIdentifier(body) || !(body.text === params[2] ||
        (!before.length && body.text === inputs[0] && !params.includes(body.text))))
      reject(body,'flatMap must return its receiver')
  }
  if (!base) reject(selected,'missing flatMap copying step')
  return {entry, sha256:createHash('sha256').update(code).digest('hex'), before,base,after}
}

export function extractProgram({source,entry}: Target): Plan {
  const {code,file} = sourceOf(source,undefined,'input.ts')
  try { return read(code,file,entry) }
  catch (e) {
    if (tooDeep(e)) throw new Refusal(file,'expression too deep')
    throw e
  }
}
