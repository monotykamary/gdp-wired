// First-class relational tables, foreign keys, and grouped aggregates (`table`, `sumBy`, `countBy`, `relationalRule`).
//
// Compiles multi-table schemas (orders, payments, holds) with foreign-key referential integrity and grouped
// `sumBy` / `countBy` aggregates directly into a standard `gdp-wired` `Rule`, so every invariant, step law,
// runtime interpreter/compiler, emitter, and Lean export works out of the box with zero new trusted code.
import {type Choice, type Cond, type Forall, type Kind, type MapRef, type MapWrite, type Raw, type Rule, type TermLike, Term, all, proveRule, rule, when, yes} from './dsl.ts'
import {type Law, type State, interpret} from './machine.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyKind = Kind<any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
type Columns = Record<string, AnyKind>
type RowValues<Cols extends Columns> = {[K in keyof Cols]: Cols[K] extends Kind<infer V> ? V : never}
type RowInputValue<V> = V extends Term ? TermLike : V extends Choice<infer S> ? (Choice<S> | S) : V
type RowInputs<Cols extends Columns> = {[K in keyof Cols]: Cols[K] extends Kind<infer V> ? RowInputValue<V> : never}

export type ForeignKeyDef = {
  readonly column: string
  readonly target: string
}

export class TableDef<Cols extends Columns = Columns> {
  constructor(
    readonly columns: Cols,
    readonly foreignKeys: readonly ForeignKeyDef[] = [],
  ) {}

  foreignKey<K extends keyof Cols & string>(column: K, targetTable: string): TableDef<Cols> {
    if (!(column in this.columns)) {
      throw new Error(`foreignKey: column "${column}" is not declared in table`)
    }
    return new TableDef(this.columns, [...this.foreignKeys, {column, target: targetTable}])
  }
}

export function table<Cols extends Columns>(columns: Cols): TableDef<Cols> {
  if (Object.keys(columns).length === 0) throw new Error('table: must declare at least one column')
  return new TableDef(columns)
}

// eslint-disable-next-line @typescript-eslint/no-explicit-any
export type AggregateDef<Row = any> =
  | {readonly kind: 'sum', readonly table: string, readonly groupBy: string, readonly value: (row: Row) => TermLike}
  | {readonly kind: 'count', readonly table: string, readonly groupBy: string, readonly where?: (row: Row) => Cond}

export function sumBy<Row = Record<string, Term>>(
  tableName: string,
  groupBy: string,
  value: (row: Row) => TermLike,
): AggregateDef<Row> {
  return {kind: 'sum', table: tableName, groupBy, value}
}

export function countBy<Row = Record<string, Term>>(
  tableName: string,
  groupBy: string,
  where?: (row: Row) => Cond,
): AggregateDef<Row> {
  return {kind: 'count', table: tableName, groupBy, ...(where ? {where} : {})}
}

export type TableMutation<Cols extends Columns = Columns> =
  | {readonly op: 'insert', readonly table: string, readonly id: Term, readonly row: RowInputs<Cols>, readonly guard: Cond}
  | {readonly op: 'update', readonly table: string, readonly id: Term, readonly patch: Partial<RowInputs<Cols>>, readonly guard: Cond}
  | {readonly op: 'delete', readonly table: string, readonly id: Term, readonly guard: Cond}
  | {readonly op: 'noop', readonly table: string}

export type TableRef<Cols extends Columns = Columns> = {
  readonly name: string
  has(id: TermLike): Cond
  at(id: TermLike): RowValues<Cols>
  insert(id: TermLike, row: RowInputs<Cols>, guard?: Cond): TableMutation<Cols>
  update(id: TermLike, patch: Partial<RowInputs<Cols>>, guard?: Cond): TableMutation<Cols>
  delete(id: TermLike, guard?: Cond): TableMutation<Cols>
  keep(): TableMutation<Cols>
}

export type AggregateRef = {
  readonly name: string
  at(groupKey: TermLike): Term
}

export type TableAggBuilder<Cols extends Columns = Columns> = {
  readonly name: string
  sumBy<G extends keyof Cols & string>(groupBy: G, value: (row: RowValues<Cols>) => TermLike): AggregateDef<RowValues<Cols>>
  countBy<G extends keyof Cols & string>(groupBy: G, where?: (row: RowValues<Cols>) => Cond): AggregateDef<RowValues<Cols>>
}

type DecodedKindValue<V> =
  V extends Term ? number
  : V extends Choice<infer S> ? S
  : V extends Cond ? boolean
  : Raw

export type DecodedRow<Cols extends Columns = Columns> = {
  [K in keyof Cols]: Cols[K] extends Kind<infer V> ? DecodedKindValue<V> : Raw
}

export type RelationalRuntime<
  I extends Obj = Obj,
  S extends Obj = Obj,
  Ts extends Obj = Obj,
  As extends Obj = Obj,
> = {
  readonly state: State
  step(input: {[K in keyof I]: Raw}): State
  has<T extends keyof Ts & string>(tableName: T, id: number): boolean
  row<T extends keyof Ts & string>(
    tableName: T,
    id: number,
  ): (Ts[T] extends TableDef<infer Cols> ? DecodedRow<Cols> : Record<string, Raw>) | undefined
  aggregate<A extends keyof As & string>(aggName: A, groupKey: number): number
  scalar<K extends keyof S & string>(name: K): number
}

const asTerm = (t: TermLike): Term => (t instanceof Term ? t : new Term({op: 'const', value: Number(t)}))
const colMapName = (tbl: string, col: string) => `${tbl}$col$${col}`
const hasMapName = (tbl: string) => `${tbl}$has`
const aggMapName = (agg: string) => `agg$${agg}`

type Obj = Record<string, unknown>
type TablesRecord = Record<string, TableDef<Columns>>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AggsRecord = Record<string, AggregateDef<any>>

type TableRefsOf<Ts extends Obj> = {
  [T in keyof Ts]: Ts[T] extends TableDef<infer Cols> ? TableRef<Cols> : never
}
type TableAggBuildersOf<Ts extends Obj> = {
  [T in keyof Ts]: Ts[T] extends TableDef<infer Cols> ? TableAggBuilder<Cols> : never
}
type AggRefsOf<As extends Obj> = {
  [A in keyof As]: AggregateRef
}

type KindsRecord = Record<string, AnyKind>
type KindVals<K extends KindsRecord> = {[P in keyof K]: K[P] extends Kind<infer V> ? V : never}
type TableStepUpdate<S extends Obj, Ts extends Obj> =
  Partial<{[K in keyof S]: TermLike}> & Partial<{[T in keyof Ts]: Ts[T] extends TableDef<infer Cols> ? TableMutation<Cols> : TableMutation}>

// eslint-disable-next-line @typescript-eslint/no-empty-object-type
export class RelationalRuleBuilder<
  P extends Obj = {},
  I extends Obj = {},
  S extends Obj = {},
  Ts extends Obj = {},
  As extends Obj = {},
> {
  private _params: [string, AnyKind][] = []
  private _inputs: [string, AnyKind][] = []
  private _state: Record<string, number | bigint | ((p: never) => TermLike)> = {}
  private _tables: Record<string, TableDef<Columns>> = {}
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  private _aggs: Record<string, AggregateDef<any>> = {}
  private _pre: ((env: never) => Cond)[] = []
  private _assume: ((env: never) => Cond)[] = []
  private _step?: (env: never) => Record<string, unknown>

  constructor(readonly name: string) {}

  private clone(): RelationalRuleBuilder<P, I, S, Ts, As> {
    const next = new RelationalRuleBuilder<P, I, S, Ts, As>(this.name)
    next._params = [...this._params]
    next._inputs = [...this._inputs]
    next._state = {...this._state}
    next._tables = {...this._tables}
    next._aggs = {...this._aggs}
    next._pre = [...this._pre]
    next._assume = [...this._assume]
    next._step = this._step
    return next
  }

  params<K extends KindsRecord>(kinds: K): RelationalRuleBuilder<P & KindVals<K>, I, S, Ts, As> {
    const next = this.clone()
    next._params.push(...Object.entries(kinds))
    return next as never
  }

  inputs<K extends KindsRecord>(kinds: K): RelationalRuleBuilder<P, I & KindVals<K>, S, Ts, As> {
    const next = this.clone()
    next._inputs.push(...Object.entries(kinds))
    return next as never
  }

  state<St extends Record<string, number | bigint>>(init: St): RelationalRuleBuilder<P, I, S & {[K in keyof St]: Term}, Ts, As> {
    const next = this.clone()
    Object.assign(next._state, init)
    return next as never
  }

  tables<T extends TablesRecord>(defs: T): RelationalRuleBuilder<P, I, S, Ts & T, As> {
    const next = this.clone()
    Object.assign(next._tables, defs)
    // Validate foreign keys reference declared tables (either already declared or in `defs`).
    for (const [tblName, def] of Object.entries(next._tables)) {
      for (const fk of def.foreignKeys) {
        if (!(fk.target in next._tables)) {
          throw new Error(`table "${tblName}": foreignKey("${fk.column}", "${fk.target}") targets unknown table "${fk.target}"`)
        }
      }
    }
    return next as never
  }

  aggregates<A extends AggsRecord>(defs: A): RelationalRuleBuilder<P, I, S, Ts, As & A>
  aggregates<A extends AggsRecord>(f: (tables: TableAggBuildersOf<Ts>) => A): RelationalRuleBuilder<P, I, S, Ts, As & A>
  aggregates<A extends AggsRecord>(
    defsOrFn: A | ((tables: TableAggBuildersOf<Ts>) => A),
  ): RelationalRuleBuilder<P, I, S, Ts, As & A> {
    const next = this.clone()
    let defs: A
    if (typeof defsOrFn === 'function') {
      const builders: Record<string, TableAggBuilder> = {}
      for (const tblName of Object.keys(next._tables)) {
        builders[tblName] = {
          name: tblName,
          sumBy: (groupBy, value) => sumBy(tblName, groupBy, value),
          countBy: (groupBy, where) => countBy(tblName, groupBy, where),
        }
      }
      defs = defsOrFn(builders as TableAggBuildersOf<Ts>)
    } else {
      defs = defsOrFn
    }
    for (const [aggName, def] of Object.entries(defs)) {
      const tbl = next._tables[def.table]
      if (!tbl) throw new Error(`aggregate "${aggName}": unknown table "${def.table}"`)
      if (!(def.groupBy in tbl.columns)) {
        throw new Error(`aggregate "${aggName}": groupBy column "${def.groupBy}" not in table "${def.table}"`)
      }
      next._aggs[aggName] = def
    }
    return next as never
  }

  pre(f: (p: P) => Cond): this {
    const next = this.clone()
    next._pre.push(f as never)
    return next as unknown as this
  }

  assume(f: (env: P & I & S & TableRefsOf<Ts> & AggRefsOf<As>) => Cond): this {
    const next = this.clone()
    next._assume.push(f as never)
    return next as unknown as this
  }

  step(
    f: (env: P & I & S & TableRefsOf<Ts> & AggRefsOf<As>) => TableStepUpdate<S, Ts>,
  ): BuiltRelationalRule<P, I, S, Ts, As> {
    const next = this.clone()
    next._step = f as never
    return next.build()
  }

  private buildEnv(rawEnv: Record<string, unknown>): Record<string, unknown> {
    const env: Record<string, unknown> = {...rawEnv}
    for (const [tblName, def] of Object.entries(this._tables)) {
      const hasMap = rawEnv[hasMapName(tblName)] as MapRef
      const readRow = (id: TermLike): Record<string, unknown> => {
        const k0 = asTerm(id)
        const row: Record<string, unknown> = {}
        for (const [col, kind] of Object.entries(def.columns)) {
          const base = colMapName(tblName, col)
          row[col] = kind.build(base, part => (rawEnv[part] as MapRef).at(k0))
        }
        return row
      }
      const ref: TableRef = {
        name: tblName,
        has: (id: TermLike) => hasMap.at(asTerm(id)).eq(1),
        at: (id: TermLike) => readRow(id) as never,
        insert: (id: TermLike, row, guard = yes) => ({op: 'insert', table: tblName, id: asTerm(id), row, guard}),
        update: (id: TermLike, patch, guard = yes) => ({op: 'update', table: tblName, id: asTerm(id), patch, guard}),
        delete: (id: TermLike, guard = yes) => ({op: 'delete', table: tblName, id: asTerm(id), guard}),
        keep: () => ({op: 'noop', table: tblName}),
      }
      env[tblName] = ref
    }
    for (const aggName of Object.keys(this._aggs)) {
      const mapRef = rawEnv[aggMapName(aggName)] as MapRef
      const ref: AggregateRef = {
        name: aggName,
        at: (k0: TermLike) => mapRef.at(asTerm(k0)),
      }
      env[aggName] = ref
    }
    return env
  }

  build(): BuiltRelationalRule<P, I, S, Ts, As> {
    // 1) Construct underlying Rule with all column maps, existence maps, and aggregate maps.
    let base: AnyRule = rule(this.name)
    if (this._params.length) base = base.params(Object.fromEntries(this._params))
    if (this._inputs.length) base = base.inputs(Object.fromEntries(this._inputs))
    if (Object.keys(this._state).length) base = base.state(this._state as never)

    const mapInit: Record<string, number> = {}
    for (const [tblName, def] of Object.entries(this._tables)) {
      mapInit[hasMapName(tblName)] = 0
      for (const [col, kind] of Object.entries(def.columns)) {
        const baseName = colMapName(tblName, col)
        for (const part of kind.vars(baseName)) mapInit[part] = 0
      }
    }
    for (const aggName of Object.keys(this._aggs)) {
      mapInit[aggMapName(aggName)] = 0
    }
    if (Object.keys(mapInit).length) base = base.maps(mapInit)
    for (const preFn of this._pre) base = base.pre(preFn as never)
    for (const asFn of this._assume) {
      base = base.assume((rawEnv: Record<string, unknown>) => asFn(this.buildEnv(rawEnv) as never))
    }

    // 2) Lower table mutations + automatic grouped aggregate deltas into underlying map writes.
    if (this._step) {
      const stepFn = this._step
      base = base.step((rawEnv: Record<string, unknown>) => {
        const env = this.buildEnv(rawEnv)
        const result = stepFn(env as never)
        const writes: Record<string, TermLike | MapWrite> = {}

        // Scalar updates
        for (const s of Object.keys(this._state)) {
          if (s in result) writes[s] = result[s] as TermLike
        }

        // Table mutations
        const mutationsByTable = new Map<string, TableMutation>()
        for (const [tblName, def] of Object.entries(this._tables)) {
          const mut = result[tblName] as TableMutation | undefined
          if (!mut || mut.op === 'noop') continue
          mutationsByTable.set(tblName, mut)
          const hasMap = rawEnv[hasMapName(tblName)] as MapRef

          if (mut.op === 'insert') {
            const fire = mut.guard.and(hasMap.at(mut.id).eq(0))
            writes[hasMapName(tblName)] = hasMap.set(mut.id, when(fire, 1, hasMap.at(mut.id)))
            for (const [col, kind] of Object.entries(def.columns)) {
              const baseName = colMapName(tblName, col)
              const stored = kind.store(baseName, mut.row[col])
              for (const part of kind.vars(baseName)) {
                const mp = rawEnv[part] as MapRef
                writes[part] = mp.set(mut.id, when(fire, stored[part]!, mp.at(mut.id)))
              }
            }
          } else if (mut.op === 'update') {
            const fire = mut.guard.and(hasMap.at(mut.id).eq(1))
            for (const [col, kind] of Object.entries(def.columns)) {
              if (!(col in mut.patch)) continue
              const baseName = colMapName(tblName, col)
              const stored = kind.store(baseName, mut.patch[col])
              for (const part of kind.vars(baseName)) {
                const mp = rawEnv[part] as MapRef
                writes[part] = mp.set(mut.id, when(fire, stored[part]!, mp.at(mut.id)))
              }
            }
          } else if (mut.op === 'delete') {
            const fire = mut.guard.and(hasMap.at(mut.id).eq(1))
            writes[hasMapName(tblName)] = hasMap.set(mut.id, when(fire, 0, hasMap.at(mut.id)))
            for (const [col, kind] of Object.entries(def.columns)) {
              const baseName = colMapName(tblName, col)
              for (const part of kind.vars(baseName)) {
                const mp = rawEnv[part] as MapRef
                writes[part] = mp.set(mut.id, when(fire, 0, mp.at(mut.id)))
              }
            }
          }
        }

        // Automatic grouped aggregate maintenance (`sumBy` / `countBy`)
        for (const [aggName, agg] of Object.entries(this._aggs)) {
          const mut = mutationsByTable.get(agg.table)
          if (!mut || mut.op === 'noop') continue
          const tblRef = env[agg.table] as TableRef
          const hasMap = rawEnv[hasMapName(agg.table)] as MapRef
          const aggMap = rawEnv[aggMapName(aggName)] as MapRef
          const contribOf = (row: Record<string, unknown>): Term => {
            if (agg.kind === 'sum') return asTerm(agg.value(row))
            return agg.where ? when(agg.where(row), 1, 0) : asTerm(1)
          }

          if (mut.op === 'insert') {
            const fire = mut.guard.and(hasMap.at(mut.id).eq(0))
            const groupKey = asTerm(mut.row[agg.groupBy] as TermLike)
            const delta = contribOf(mut.row)
            writes[aggMapName(aggName)] = aggMap.set(
              groupKey,
              when(fire, aggMap.at(groupKey).plus(delta), aggMap.at(groupKey)),
            )
          } else if (mut.op === 'delete') {
            const fire = mut.guard.and(hasMap.at(mut.id).eq(1))
            const oldRow = tblRef.at(mut.id)
            const groupKey = asTerm(oldRow[agg.groupBy] as TermLike)
            const delta = contribOf(oldRow)
            writes[aggMapName(aggName)] = aggMap.set(
              groupKey,
              when(fire, aggMap.at(groupKey).minus(delta), aggMap.at(groupKey)),
            )
          } else if (mut.op === 'update') {
            if (agg.groupBy in mut.patch) {
              throw new Error(`aggregate "${aggName}": updating groupBy column "${agg.groupBy}" in place is not supported; delete and re-insert`)
            }
            const fire = mut.guard.and(hasMap.at(mut.id).eq(1))
            const oldRow = tblRef.at(mut.id)
            const newRow = {...oldRow, ...mut.patch}
            const groupKey = asTerm(oldRow[agg.groupBy] as TermLike)
            const oldVal = contribOf(oldRow)
            const newVal = contribOf(newRow)
            writes[aggMapName(aggName)] = aggMap.set(
              groupKey,
              when(fire, aggMap.at(groupKey).plus(newVal).minus(oldVal), aggMap.at(groupKey)),
            )
          }
        }

        return writes as never
      })
    }

    // 3) Auto-generate referential integrity (foreign-key) laws and existence 0/1 bounds.
    const built = base
    const envBuilder = (rawEnv: Record<string, unknown>) => this.buildEnv(rawEnv)
    const integrityLaws: Law[] = []
    for (const [tblName, def] of Object.entries(this._tables)) {
      integrityLaws.push(
        built.law(`${tblName} existence bit`, (rawEnv: Record<string, unknown>) => {
          const hm = rawEnv[hasMapName(tblName)] as MapRef
          return all(hm.at(new Term({op: 'var', name: 'k'})).atMost(1))
        }),
      )
      // Rewrite existence bit law as proper forall law over key `k`
      integrityLaws.pop()
      integrityLaws.push({
        name: `${tblName} existence bit`,
        forall: 'k',
        holds: {op: '<=', a: {op: 'get', map: hasMapName(tblName), key: {op: 'var', name: 'k'}}, b: {op: 'const', value: 1}},
      })
      for (const fk of def.foreignKeys) {
        const childHas = hasMapName(tblName)
        const childFk = colMapName(tblName, fk.column)
        const parentHas = hasMapName(fk.target)
        integrityLaws.push({
          name: `fk ${tblName}.${fk.column} -> ${fk.target}`,
          forall: 'id',
          holds: {
            op: 'or',
            xs: [
              {op: 'not', x: {op: '=', a: {op: 'get', map: childHas, key: {op: 'var', name: 'id'}}, b: {op: 'const', value: 1}}},
              {op: '=', a: {op: 'get', map: parentHas, key: {op: 'get', map: childFk, key: {op: 'var', name: 'id'}}}, b: {op: 'const', value: 1}},
            ],
          },
        })
      }
    }

    return new BuiltRelationalRule<P, I, S, Ts, As>(built, envBuilder, integrityLaws, {...this._tables}, Object.keys(this._aggs))
  }
}

export class BuiltRelationalRule<
  P extends Obj,
  I extends Obj,
  S extends Obj,
  Ts extends Obj,
  As extends Obj,
> {
  constructor(
    readonly rule: AnyRule,
    private readonly wrapEnv: (rawEnv: Record<string, unknown>) => Record<string, unknown>,
    readonly integrityLaws: readonly Law[],
    private readonly tableDefs: Readonly<Record<string, TableDef<Columns>>>,
    private readonly aggNames: readonly string[],
  ) {}

  law(name: string, f: (env: P & S & TableRefsOf<Ts> & AggRefsOf<As>) => Cond | Forall): Law {
    return this.rule.law(name, (rawEnv: Record<string, unknown>) => f(this.wrapEnv(rawEnv) as never) as never)
  }

  prove(laws: Law[] = [], opts: {includeIntegrity?: boolean} = {}) {
    const allLaws = opts.includeIntegrity === false ? laws : [...this.integrityLaws, ...laws]
    return proveRule(this.rule, allLaws)
  }

  // Ergonomic typed runtime wrapper: steps the rule and decodes table rows, existence bits, and aggregates
  // without exposing internal `$has` / `$col$` / `agg$` map names.
  runtime(params?: {[K in keyof P]: Raw}): RelationalRuntime<I, S, Ts, As> {
    const run = interpret(this.rule.machine)
    const encParams = params ? this.rule.encodeParams(params as never) : {}
    let cur = run.init(encParams)
    const tableDefs = this.tableDefs
    const aggSet = new Set(this.aggNames)
    const r = this.rule

    const has = <T extends keyof Ts & string>(tableName: T, id: number): boolean => {
      if (!(tableName in tableDefs)) throw new Error(`runtime.has: unknown table "${tableName}"`)
      return (cur.maps[hasMapName(tableName)]?.get(id) ?? 0) === 1
    }

    return {
      get state() { return cur },
      step(input: {[K in keyof I]: Raw}): State {
        const enc = r.encodeInput(input as never, params as never)
        cur = run.step(encParams, cur, enc)
        return cur
      },
      has,
      row<T extends keyof Ts & string>(tableName: T, id: number) {
        const def = tableDefs[tableName]
        if (!def) throw new Error(`runtime.row: unknown table "${tableName}"`)
        if (!has(tableName, id)) return undefined
        const decoded: Record<string, Raw> = {}
        for (const [col, kind] of Object.entries(def.columns)) {
          const baseName = colMapName(tableName, col)
          const vars: Record<string, number> = {}
          for (const part of kind.vars(baseName)) {
            vars[part] = cur.maps[part]?.get(id) ?? 0
          }
          decoded[col] = kind.decode(baseName, vars)
        }
        return decoded as never
      },
      aggregate<A extends keyof As & string>(aggName: A, groupKey: number): number {
        if (!aggSet.has(aggName)) throw new Error(`runtime.aggregate: unknown aggregate "${aggName}"`)
        return cur.maps[aggMapName(aggName)]?.get(groupKey) ?? 0
      },
      scalar<K extends keyof S & string>(name: K): number {
        return cur.scalars[name] ?? 0
      },
    }
  }
}

export function relationalRule(name: string): RelationalRuleBuilder {
  return new RelationalRuleBuilder(name)
}
