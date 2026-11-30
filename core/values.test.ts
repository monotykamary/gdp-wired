// Values beyond naturals (core/dsl.ts): integers and decimals (int, decimal, .ints, .decimals), each kept as two
// naturals, and strings (str), kept as an interned name, a length and one bit per declared pattern; so the kernel and
// the Lean twin see nothing new. An account that may go negative down to a limit, a fee in cents, functions with signed
// results, and host and user checks over strings: proven, the broken variants refused, the runtimes agreeing with plain
// arithmetic and string matching, and the Lean export.
import {expect, test} from 'bun:test'
import {Choice, Decimal, Int, bool, lit, maybe, decimal, fun, globMatch, int, intern, interned, nat, oneOf, proveDecision, proveRule, proveSteps, rule, str, when, yes} from './dsl.ts'
import {checkCase, decisionCase, machineCase} from '../examples/harness.ts'
import {toLean} from '../lean-kernel/emit.ts'
import {toTla} from './tla.ts'
import {FormatError, encMachine} from '../interchange/format.ts'

const account = (bug?: 'checks only the balance') => rule('account').params({limit: nat}).inputs({op: oneOf('deposit', 'withdraw'), amount: nat})
  .ints({balance: 0})
  .flags(({op, amount, balance, limit}) => ({
    ok: op.is('deposit').or(bug ? balance.atLeast(0) : balance.minus(amount).atLeast(Int.of(limit).negate())),
  }))
  .step(({op, amount, balance, ok}) => ({balance: when(ok, when(op.is('deposit'), balance.plus(amount), balance.minus(amount)), balance)}))
const floor = (r: ReturnType<typeof account>) => r.law('the balance never goes below −limit', ({balance, limit}) => balance.atLeast(Int.of(limit).negate()))

// Default auto-search may use 10s, beyond Bun's 5s test default.
test('an integer state variable: proven, the broken variant refused, runs agree with plain arithmetic', () => {
  expect(proveRule(account(), [floor(account())])).toMatchObject({proven: true, checked: true})
  const broken = proveRule(account('checks only the balance'), [floor(account('checks only the balance'))])
  expect(broken.proven).toBe(false)
  const r = account(), gen = r.compiled(), run = r.interpreter(), ps = r.encodeParams({limit: 50})
  let st = gen.init(ps), si = run.init(ps), want = 0
  for (const [op, amount] of [['withdraw', 30], ['withdraw', 15], ['withdraw', 10], ['deposit', 5], ['deposit', 100], ['withdraw', 155], ['withdraw', 110]] as const) {
    st = gen.step(ps, st, r.encodeInput({op, amount})); si = run.step(ps, si, r.encodeInput({op, amount}))
    if (op === 'deposit' || want - amount >= -50) want += op === 'deposit' ? amount : -amount
    expect(r.decode(st)).toEqual({balance: want})
    expect(r.decode(si)).toEqual({balance: want})
    // Normalized: at most one part is nonzero.
    expect(Math.min(st.scalars.balance!, st.scalars.balance$neg!)).toBe(0)
  }
  expect(want).toBe(-50)
  // Step laws read the after state as an integer too.
  const up = r.stepLaw('a deposit raises the balance by the amount', ({balance, amount}, after) => after.balance.eq(balance.plus(amount)), ({op}) => op.is('deposit'))
  expect(proveSteps(r, [floor(r)], [up])).toMatchObject({proven: true, checked: true})
  // The triple check: random runs (inputs drawn as integers) and the broken variant broken by one.
  const findings = checkCase(machineCase('account', 'overdraft', r, [floor(r)], [{name: 'checks only the balance', why: 'overdraft', rule: account('checks only the balance'), laws: [floor(account('checks only the balance'))]}]))
  expect(findings.filter(f => !f.ok).map(f => f.detail)).toEqual([])
  // Lean: the export is the twin's, over the two parts.
  expect(toLean([{id: 'account', machine: r.machine, laws: [floor(r)]}])).toContain('theorem account_laws')
  // Lean's kernel unless asked (`native: false` here, as a suite run with GDP_LEAN_NATIVE=1 turns it on by default);
  // native_decide (compiled Lean, an axiom of its own per theorem) when asked.
  const lean = toLean([{id: 'account', machine: r.machine, laws: [floor(r)]}], {native: false})
  expect(lean).toContain('by decide +kernel')
  expect(lean).not.toContain('native_decide')
  const native = toLean([{id: 'account', machine: r.machine, laws: [floor(r)]}], {native: true})
  expect(native).toContain('by native_decide')
  expect(native).not.toContain('decide +kernel')
}, 30_000)

// Default auto-search may use 10s, beyond Bun's 5s test default.
test('decimals: scaled exactly, compared with numbers, mixed places refused', () => {
  const fee = (bug?: 'may go negative') => fun('fee').inputs({price: decimal(2), coupon: decimal(2)})
    .returns(({price, coupon}) => ({total: bug ? price.minus(coupon) : price.minus(coupon).max(0), covered: price.minus(coupon).isNegative.not()}))
  const never = (f: ReturnType<typeof fee>) => f.law('the total is never negative', () => [], o => o.total.atLeast(0))
  expect(proveDecision(never(fee()))).toMatchObject({proven: true, checked: true})
  expect(proveDecision(never(fee('may go negative'))).proven).toBe(false)
  expect(fee().run({price: '12.50', coupon: 2.25})).toEqual({total: 10.25, covered: true})
  expect(fee().run({price: 1, coupon: '2.5'})).toEqual({total: 0, covered: false})
  expect(fee('may go negative').run({price: 1, coupon: '2.5'})).toEqual({total: -1.5, covered: false})
  // 0.1 + 0.2 is 0.3 at two places; a third place is refused, as is a malformed number.
  expect(fee().run({price: 0.1 + 0.2, coupon: 0})).toEqual({total: 0.3, covered: true})
  expect(() => fee().run({price: '1.234', coupon: 0})).toThrow('needs more than 2 decimal places')
  expect(() => fee().run({price: '1,5', coupon: 0})).toThrow('is not a decimal')
  // A literal in a law is scaled to the decimal's places.
  const cap = fun('cap').inputs({price: decimal(2)}).returns(({price}) => ({paid: price.min(19.99)}))
  expect(proveDecision(cap.law('never more than 19.99', () => [], o => o.paid.atMost(19.99)))).toMatchObject({proven: true, checked: true})
  expect(proveDecision(cap.law('never more than 19.98', () => [], o => o.paid.atMost(19.98))).proven).toBe(false)
  const a = new Decimal(Int.of(0), 2), b = new Decimal(Int.of(0), 3)
  expect(() => a.plus(b)).toThrow("decimals with 2 and 3 places don't mix")
  // Decimal state, starting from a string.
  const wallet = rule('wallet').inputs({spend: decimal(2)}).decimals(2, {left: '20.00'}).assume(({spend}) => spend.atLeast(0))
    .step(({spend, left}) => ({left: when(spend.atMost(left), left.minus(spend), left)}))
  expect(proveRule(wallet, [wallet.law('never overspent', ({left}) => left.atLeast(0))])).toMatchObject({proven: true, checked: true})
  const g = wallet.compiled()
  let st = g.init({})
  for (const spend of ['7.25', '13.00', '12.75']) st = g.step({}, st, wallet.encodeInput({spend}))
  expect(wallet.decode(st)).toEqual({left: 0})
}, 30_000)

test('integers in functions: negation, times by a negative constant, abs', () => {
  const f = fun('f').inputs({x: int}).returns(({x}) => ({y: x.times(-3).plus(7), a: x.abs, sign: x.isNegative}))
  expect(f.run({x: -4})).toEqual({y: 19, a: 4, sign: true})
  expect(f.run({x: 5})).toEqual({y: -8, a: 5, sign: false})
  expect(proveDecision(f.law('abs is at least the value', () => [], (o, {x}) => x.atMost(o.a)))).toMatchObject({proven: true, checked: true})
  expect(() => f.law('mixed', () => [], (o, {x}) => o.a.atLeast(x as never))).toThrow('a natural is expected here')
  expect(proveDecision(f.law('y falls as x rises', ({x}) => x.atLeast(3), o => o.y.atMost(-2)))).toMatchObject({proven: true, checked: true})
  expect(proveDecision(f.law('y is never negative', () => [], o => o.y.atLeast(0))).proven).toBe(false)
  expect(() => f.run({x: 1.5})).toThrow('must be an integer')
})

test('strings: patterns computed from the string, equality carries them, laws proven and refused', () => {
  for (const [p, t, want] of [['*.example.com', 'api.example.com', true], ['*.example.com', 'example.com', false], ['a*b*c', 'abc', true], ['a*b*c', 'acb', false],
    ['*', '', true], ['x\\*y', 'x*y', true], ['x\\*y', 'xzy', false], ['ab*ba', 'aba', false], ['ab*ba', 'abba', true]] as const) expect([p, t, globMatch(p, t)]).toEqual([p, t, want])
  const access = (bug?: 'admin open to anyone') => fun('access').inputs({host: str({like: ['*.internal']}), user: str({maxLength: 32}), staff: bool})
    .returns(({host, user, staff}) => ({allowed: host.like('*.internal').implies(staff).and(user.isEmpty.not(), bug ? yes : host.ne('admin.internal').or(user.eq('root')))}))
  const laws = (f: ReturnType<typeof access>) => [
    f.law('internal hosts need staff', ({host}) => host.like('*.internal'), (o, {staff}) => o.allowed.implies(staff)),
    f.law('admin.internal is root only', ({host}) => host.eq('admin.internal'), (o, {user}) => o.allowed.implies(user.eq('root'))),
    // From the literal: admin.internal matches *.internal, so staff is needed there too.
    f.law('admin.internal needs staff', ({host}) => host.eq('admin.internal'), (o, {staff}) => o.allowed.implies(staff)),
    f.law('an empty user is refused', ({user}) => user.isEmpty, o => o.allowed.not()),
  ]
  for (const d of laws(access())) expect([d.name, proveDecision(d).proven]).toEqual([d.name, true])
  expect(proveDecision(laws(access('admin open to anyone'))[1]!).proven).toBe(false)
  expect(access().run({host: 'db.internal', user: 'ann', staff: true})).toEqual({allowed: true})
  expect(access().run({host: 'admin.internal', user: 'ann', staff: true})).toEqual({allowed: false})
  expect(access().run({host: 'admin.internal', user: 'root', staff: true})).toEqual({allowed: true})
  expect(access().run({host: 'admin.internal', user: 'root', staff: false})).toEqual({allowed: false})
  // The triple check: strings drawn so each pattern matches some, and the broken variant broken by a draw.
  const findings = checkCase(decisionCase('access', 'hosts', laws(access()), [{name: 'admin open to anyone', why: 'hosts', decision: laws(access('admin open to anyone'))[1]!}], {bound: 6}))
  expect(findings.filter(f => !f.ok).map(f => `${f.item}: ${f.detail}`)).toEqual([])
  // Two strings: equal ones match the same patterns.
  const two = fun('two').inputs({a: str({like: ['*.com']}), b: str({like: ['*.com']})}).returns(({a}) => ({com: a.like('*.com')}))
  expect(proveDecision(two.law('equal strings match alike', ({a, b}) => a.eq(b), (o, {b}) => o.com.iff(b.like('*.com')))).proven).toBe(true)
  expect(proveDecision(two.law('any two strings match alike', () => [], (o, {b}) => o.com.iff(b.like('*.com')))).proven).toBe(false)
  // Refusals: an undeclared pattern, a string past its length.
  expect(() => fun('f').inputs({a: str({like: ['x*']})}).returns(({a}) => ({m: a.like('y*')})).law('l', () => [], o => o.m)).toThrow('declare the pattern on the kind')
  expect(() => access().run({host: 'h', user: 'u'.repeat(33), staff: true})).toThrow('at most 32 characters')
  // The interning table, for state that keeps names across processes.
  expect(interned().find(([t]) => t === 'admin.internal')?.[1]).toBe(intern('admin.internal'))
  expect(() => intern.load([['admin.internal', intern('admin.internal') + 1000]])).toThrow('is interned as')
})

// Default auto-search may use 10s, beyond Bun's 5s test default.
test('state of any kind: a choice, a flag, an optional value and a string, each written by the step and read back', () => {
  // Each kind's own values, written by the step: a choice, a flag, a string, an optional choice.
  const t = (bug?: 'reopens a closed ticket') => rule('ticket').inputs({op: oneOf('assign', 'close', 'reopen'), who: str({like: ['*@staff']})})
    .state({status: oneOf('open', 'assigned', 'closed').from('open'), escalated: bool.from(false), owner: str({like: ['*@staff']}).from('nobody@staff'), last: maybe(oneOf('assign', 'close', 'reopen')).from(null)})
    .assume(({who}) => who.like('*@staff'))
    .flags(({op, status}) => ({
      assigning: op.is('assign').and(status.is('closed').not()),
      closing: op.is('close').and(status.is('assigned')),
      reopening: op.is('reopen').and(bug ? yes : status.is('closed').not()),
    }))
    .step(({assigning, closing, reopening, status, who, owner, op, escalated}) => ({
      status: when(closing, new Choice(lit(2), status.values), when(assigning, new Choice(lit(1), status.values), when(reopening, new Choice(lit(0), status.values), status))),
      escalated: escalated.or(reopening),
      owner: when(assigning, who, owner),
      last: op,
    }))
  const laws = (r: ReturnType<typeof t>) => [
    r.law('the owner is staff', ({owner}) => owner.like('*@staff')),
    r.law('only an assigned ticket was ever closed: closed means the last request closed or none since', ({status, last}) => status.is('closed').implies(last.isSome)),
  ]
  const r = t()
  expect(proveRule(r, laws(r))).toMatchObject({proven: true, checked: true})
  const stays = (x: ReturnType<typeof t>) => x.stepLaw('a closed ticket stays closed', (_before, after) => after.status.is('closed'), ({status}) => status.is('closed'))
  expect(proveSteps(r, laws(r), [stays(r)])).toMatchObject({proven: true, checked: true})
  expect(proveSteps(t('reopens a closed ticket'), laws(t('reopens a closed ticket')), [stays(t('reopens a closed ticket'))]).proven).toBe(false)
  // The runtimes, read back as runtime values.
  const g = r.compiled()
  let st = g.init({})
  expect(r.decode(st)).toEqual({status: 'open', escalated: false, owner: 'nobody@staff', last: null})
  for (const [op, who] of [['assign', 'ann@staff'], ['close', 'bob@staff'], ['reopen', 'cy@staff']] as const) st = g.step({}, st, r.encodeInput({op, who}))
  expect(r.decode(st)).toEqual({status: 'closed', escalated: false, owner: 'ann@staff', last: 'reopen'})
  // The triple check and the builders, the broken variant broken by a run.
  const findings = checkCase(machineCase('ticket', 'kinds in state', r, laws(r), [{name: 'reopens a closed ticket', why: 'closed stays closed', rule: t('reopens a closed ticket'), laws: laws(t('reopens a closed ticket')), steps: [stays(t('reopens a closed ticket'))]}], {steps: [stays(r)]}))
  expect(findings.filter(f => !f.ok).map(f => `${f.item} / ${f.check}: ${f.detail}`)).toEqual([])
  expect(findings.filter(f => f.check === 'builders').length).toBe(2)
}, 30_000)

test('high-precision decimals (9..38 places): exact bigint prover, runtimes, ticks, repr string/bigint, and Lean export', () => {
  // Refusals: past 38 places, negative, or unsafe repr: 'number' past 8 places.
  expect(() => decimal(39)).toThrow('0 to 38 places')
  expect(() => decimal(-1)).toThrow('0 to 38 places')
  expect(() => decimal(9, {repr: 'number'})).toThrow("repr: 'string'")
  expect(() => decimal(18, {repr: 'number'})).toThrow("repr: 'string'")

  // 18 places (ETH wei / WAD): default repr is canonical decimal string, exact past 2^53.
  const transfer = (bug?: 'no balance check') => rule('eth wallet')
    .inputs({spend: decimal(18)})
    .decimals(18, {left: '20.00'})
    .assume(({spend}) => spend.atLeast(0))
    .step(({spend, left}) => ({
      left: bug ? left.minus(spend) : when(spend.atMost(left), left.minus(spend), left),
    }))
  const solvent = (r: ReturnType<typeof transfer>) => r.law('never overspent', ({left}) => left.atLeast(0))
  const r18 = transfer()
  expect(r18.machine.bigint).toBe(true)
  expect(proveRule(r18, [solvent(r18)])).toMatchObject({proven: true, checked: true})
  expect(proveRule(transfer('no balance check'), [solvent(transfer('no balance check'))]).proven).toBe(false)

  // Step law on decimal(18): exact wei subtraction.
  const exactDebit = r18.stepLaw(
    'an affordable spend reduces balance by exact spend',
    ({spend, left}, after) => after.left.eq(left.minus(spend)),
    ({spend, left}) => spend.atMost(left),
  )
  expect(proveSteps(r18, [solvent(r18)], [exactDebit])).toMatchObject({proven: true, checked: true})

  // Interpreter & compiled JS parity on 18-place values that float64 would round away.
  const interp = r18.interpreter(), comp = r18.compiled()
  let si = interp.init(r18.encodeParams({})), sc = comp.init(r18.encodeParams({}))
  expect(r18.decode(si)).toEqual({left: '20'})
  expect(r18.decode(sc)).toEqual({left: '20'})
  for (const spend of ['0.000000000000000001', '19.999999999999999998', '0.000000000000000002', '0.000000000000000001']) {
    const inp = r18.encodeInput({spend})
    si = interp.step(r18.encodeParams({}), si, inp)
    sc = comp.step(r18.encodeParams({}), sc, inp)
    expect(r18.decode(si)).toEqual(r18.decode(sc))
  }
  expect(r18.decode(si)).toEqual({left: '0'})
  // Strict mode rejects 19 places.
  expect(() => r18.encodeInput({spend: '0.0000000000000000001'})).toThrow('needs more than 18 decimal places')

  // Half-even rounding at 18 places.
  const rounded18 = fun('round18')
    .inputs({x: decimal(18, {round: 'half-even'})})
    .returns(({x}) => ({y: x.max(0)}))
  expect(proveDecision(rounded18.law('nonneg', () => [], o => o.y.atLeast(0)))).toMatchObject({proven: true, checked: true})
  expect(rounded18.run({x: '1.0000000000000000005'})).toEqual({y: '1'})
  expect(rounded18.run({x: '1.0000000000000000015'})).toEqual({y: '1.000000000000000002'})
  expect(rounded18.compiled()({x: '1.0000000000000000015'})).toEqual({y: '1.000000000000000002'})

  // Explicit repr: 'bigint' (exact scaled minor units / wei).
  const weiVault = rule('wei vault')
    .params({cap: decimal(18, {repr: 'bigint'})})
    .inputs({amt: decimal(18, {repr: 'bigint'})})
    .decimals(18, {bal: 0n}, {repr: 'bigint'})
    .pre(({cap}) => cap.atLeast(0n))
    .assume(({amt}) => amt.atLeast(0n))
    .step(({cap, amt, bal}) => ({bal: when(bal.plus(amt).atMost(cap), bal.plus(amt), bal)}))
  const capped = weiVault.law('balance stays within cap', ({bal, cap}) => bal.atMost(cap))
  expect(proveRule(weiVault, [capped])).toMatchObject({proven: true, checked: true})
  const wPs = weiVault.encodeParams({cap: 10n ** 18n})
  const wRun = weiVault.compiled()
  let wSt = wRun.init(wPs)
  wSt = wRun.step(wPs, wSt, weiVault.encodeInput({amt: 10n ** 18n - 1n}))
  expect(weiVault.decode(wSt)).toEqual({bal: 10n ** 18n - 1n})
  wSt = wRun.step(wPs, wSt, weiVault.encodeInput({amt: 2n}))
  expect(weiVault.decode(wSt)).toEqual({bal: 10n ** 18n - 1n})
  wSt = wRun.step(wPs, wSt, weiVault.encodeInput({amt: 1n}))
  expect(weiVault.decode(wSt)).toEqual({bal: 10n ** 18n})

  // Ticks at 18 places: floorTo / onTick with exact bigint divisor.
  const quote18 = fun('quote18')
    .inputs({p: decimal(18)})
    .returns(({p}) => ({f: p.floorTo('0.05'), on: p.floorTo('0.05').onTick('0.05')}))
  expect(proveDecision(quote18.law('floored quote is on 0.05 tick', () => [], o => o.on))).toMatchObject({proven: true, checked: true})
  expect(proveDecision(quote18.law('floored quote does not exceed input', () => [], (o, {p}) => o.f.atMost(p)))).toMatchObject({proven: true, checked: true})
  expect(quote18.run({p: '1.070000000000000001'})).toEqual({f: '1.05', on: true})
  expect(quote18.compiled()({p: '1.070000000000000001'})).toEqual({f: '1.05', on: true})

  // 9, 12, 27 (RAY), and 38 (SQL NUMERIC) places.
  for (const places of [9, 12, 27, 38] as const) {
    const ulp = `0.${'0'.repeat(places - 1)}1`
    const oneMinusUlp = `0.${'9'.repeat(places)}`
    const f = fun(`dec${places}`)
      .inputs({a: decimal(places), b: decimal(places)})
      .returns(({a, b}) => ({diff: a.minus(b).max(0)}))
    expect(proveDecision(f.law('diff >= 0', () => [], o => o.diff.atLeast(0)))).toMatchObject({proven: true, checked: true})
    expect(proveDecision(f.law('diff <= a when b >= 0', ({b}) => b.atLeast(0), (o, {a}) => o.diff.atMost(a).or(a.isNegative)))).toMatchObject({proven: true, checked: true})
    expect(f.run({a: '1', b: ulp})).toEqual({diff: oneMinusUlp})
    expect(f.compiled()({a: '1', b: ulp})).toEqual({diff: oneMinusUlp})
  }

  // False decision returns exact bigint witness.
  const cap18 = fun('cap18').inputs({price: decimal(18)}).returns(({price}) => ({paid: price.min('19.999999999999999999')}))
  expect(proveDecision(cap18.law('at most 19.999999999999999999', () => [], o => o.paid.atMost('19.999999999999999999')))).toMatchObject({proven: true, checked: true})
  const bad18 = proveDecision(cap18.law('at most 19.999999999999999998', () => [], o => o.paid.atMost('19.999999999999999998')))
  expect(bad18.proven).toBe(false)
  expect(bad18.stuck).toBe('sat')
  expect(bad18.bigWitness).toBeDefined()

  // Lean export for decimal(18) rule emits valid SMachine proof with exact bigint integers (no 1e+18 float syntax).
  const lean18 = toLean([{id: 'eth_wallet', machine: r18.machine, laws: [solvent(r18)], stepLaws: [exactDebit]}], {native: false})
  expect(lean18).toContain('theorem eth_wallet_laws')
  expect(lean18).toContain('theorem eth_wallet_step0_holds')
  expect(lean18).toContain('by decide +kernel')
  expect(lean18).not.toMatch(/1e\+18|1e\+38/i)

  // TLA+ and interchange 1.1 cleanly refuse bigint machines rather than silently truncating to 32-bit / float64.
  expect(() => toTla(r18)).toThrow(/bigint machines/)
  expect(() => encMachine(r18.machine)).toThrow(FormatError)
}, 30_000)
