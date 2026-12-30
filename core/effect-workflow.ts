// First-class `@effect/workflow` (Effect 3.x) and `effect/workflow` (Effect 4.x) formal verification frontend.
//
// Zero runtime dependency on `effect` or `@effect/workflow`: neither this module nor its emitted `.d.ts` imports
// Effect. Real Effect v3 (`@effect/workflow`) and v4 (`effect/workflow`) runtimes are passed in for differential
// conformance (`workflowConforms`) and runtime proof gates (`shieldedActivity`, `gatedActivity`).
//
// Capabilities:
//   1. Canonical durable-workflow state machine models (`workflowRule`) for `Activity.make` (with memoization,
//      guards, bounded retries, and LIFO `Workflow.withCompensation` sagas), `DurableClock.sleep`, and
//      `DurableDeferred.await` (with optional bounded clock timeouts/escalation).
//   2. Crash-at-any-step replay verification (`proveWorkflow`, `proveCrashReplayEquivalence`):
//      - Single-machine crash invariance across arbitrary crashes at any `pc` (at-most-once execution,
//        journal/side-effect agreement, guard enforcement, LIFO compensation conservation).
//      - Two-run stuttering-product equivalence (`core/relational.ts`'s `twoRuns`) proving that crashing at any
//        step and replaying from the durable journal yields identical durable state, activity executions,
//        compensations, and terminal outcomes as an uninterrupted run — kernel-checked with zero new trusted code.
//   3. Deadlock-freedom liveness (`proveWorkflowLiveness`) via `leadsTo` / `proveLeadsTo` (`Live.lean`).
//   4. Safe in-flight workflow evolution (`proveWorkflowMigration`) combining suspension-point journal compatibility
//      checks with kernel-checked `proveMigration` + optional `diffRules` (`core/evolve.ts`).
//   5. Differential runtime conformance (`workflowConforms`) driving real Effect v4 (`effect/workflow`) and Effect v3
//      (`@effect/workflow`) executions with real suspensions, compensations, and injected crash+replay cycles.

import {
  type Cond,
  type Liveness,
  type ProveOptions,
  type StepLaw,
  type Term,
  type TermLike,
  type Verdict,
  all,
  any,
  lit,
  nat,
  no,
  oneOf,
  proveLeadsTo,
  proveRule,
  proveSteps,
  rule,
  when,
  yes,
} from './dsl.ts'
import type {Law, Request} from './machine.ts'
import {interpret, search} from './machine.ts'
import {type AnyRule, lift, twoRuns} from './relational.ts'
import {type DiffRulesResult, type ProveMigrationResult, diffRules, proveMigration} from './evolve.ts'
import {minimizeRun} from './minimize.ts'
import type {TsFilesInput} from './ts-effects.ts'
import {
  type WorkflowAuditSummary,
  type WorkflowDeterminismOptions,
  type WorkflowDeterminismReport,
  type WorkflowStepAst,
  auditWorkflowDeterminism,
  auditWorkflowSourceDeterminism,
} from './effect-workflow-audit.ts'

export {
  auditWorkflowDeterminism,
  auditWorkflowSourceDeterminism,
  inspectWorkflowSource,
  type WorkflowAuditSummary,
  type WorkflowDeterminismOptions,
  type WorkflowDeterminismReport,
  type WorkflowDeterminismViolation,
  type WorkflowStepAst,
  type WorkflowViolationKind,
} from './effect-workflow-audit.ts'

export {
  WorkflowShieldDenied,
  createWorkflowShield,
  gatedActivity,
  isWorkflowShieldDenied,
  memoryShieldStore,
  shieldedActivity,
  type ActivityContext,
  type DurableShieldStore,
  type GatedActivityGateOptions,
  type GatedActivityShieldOptions,
  type ShieldCheckpoint,
  type ShieldRecordedDecision,
  type ShieldedActivityOptions,
  type WorkflowRuntime,
  type WorkflowShield,
  type WorkflowShieldOptions,
} from './effect-workflow-gate.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Any = any
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Mod = Record<string, any>

// --- Workflow specification types -----------------------------------------------------------------------------------

export type WorkflowActivityStep = {
  readonly kind: 'activity'
  readonly name: string
  /** Optional guard name (e.g. a deferred or policy approval that must hold before this activity may execute). */
  readonly requiresGuard?: boolean
  /** Mark as irreversible (generates explicit guard + at-most-once safety laws). */
  readonly irreversible?: boolean
  /** Whether the activity may fail with a typed error (triggering saga rollback). */
  readonly canFail?: boolean
  /** Whether `Workflow.withCompensation` is registered for this activity (unwound in strict LIFO order on failure). */
  readonly compensation?: boolean
  /** Optional symbolic resource/budget amount reserved by this activity and released by its compensation. */
  readonly resourceAmount?: number
  /**
   * Deliberate bug injector (for negative tests & broken-workflow verification):
   * skips durable journal memoization so crashing after this step re-executes it on replay.
   */
  readonly unmemoized?: boolean
}

export type WorkflowSleepStep = {
  readonly kind: 'sleep'
  readonly name: string
  /** Sleep duration in milliseconds (natural integer >= 1). */
  readonly durationMs: number
}

export type WorkflowAwaitStep = {
  readonly kind: 'await'
  readonly name: string
  /** Optional DurableClock timeout in milliseconds racing this DurableDeferred. */
  readonly timeoutMs?: number
  /** What happens when `timeoutMs` elapses while the deferred is still pending (default: `'escalate'`). */
  readonly onTimeout?: 'escalate' | 'fail' | 'compensate'
}

export type WorkflowStepSpec = WorkflowActivityStep | WorkflowSleepStep | WorkflowAwaitStep

export type WorkflowSpec = {
  readonly name: string
  readonly steps: readonly WorkflowStepSpec[]
  /** Allow nondeterministic `crash` transitions at any step (default: `true`). */
  readonly crashable?: boolean
}

export type WorkflowStatus = 'running' | 'compensating' | 'completed' | 'compensated' | 'failed' | 'escalated'

export const WORKFLOW_STATUS = {
  running: 0,
  compensating: 1,
  completed: 2,
  compensated: 3,
  failed: 4,
  escalated: 5,
} as const

export type WorkflowStepMeta = {
  readonly index: number
  readonly kind: WorkflowStepSpec['kind']
  readonly name: string
  readonly id: string
  readonly spec: WorkflowStepSpec
}

export type WorkflowModel = {
  readonly name: string
  readonly spec: WorkflowSpec
  readonly steps: readonly WorkflowStepMeta[]
  readonly rule: AnyRule
  readonly crashFreeRule: AnyRule
  /** Canonical safety laws: at-most-once execution, journal agreement, guards, deferred ordering, LIFO saga conservation. */
  readonly laws: readonly Law[]
  /** Canonical 1-step transition laws (monotonic journal, write-once deferreds, no execution when terminal). */
  readonly stepLaws: readonly StepLaw[]
  /** Helper inductive invariants linking `pc` to completed durable steps (used by crash-replay & migration proofs). */
  readonly pcInvariants: readonly Law[]
}

function sanitizeId(raw: string): string {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, '_')
  return /^[0-9]/.test(cleaned) ? `s_${cleaned}` : cleaned
}

function validateSpec(spec: WorkflowSpec): WorkflowStepMeta[] {
  if (!spec.name.trim()) throw new Error('workflowRule: workflow name must be non-empty')
  if (spec.steps.length === 0) throw new Error(`workflowRule(${spec.name}): must declare at least one step`)
  const seenNames = new Set<string>()
  const seenIds = new Set<string>()
  return spec.steps.map((step, index) => {
    if (!step.name.trim()) throw new Error(`workflowRule(${spec.name}): step ${index} has an empty name`)
    const key = `${step.kind}:${step.name}`
    if (seenNames.has(key)) throw new Error(`workflowRule(${spec.name}): duplicate ${step.kind} name "${step.name}"`)
    seenNames.add(key)
    const id = sanitizeId(step.name)
    if (seenIds.has(id)) throw new Error(`workflowRule(${spec.name}): sanitized step id "${id}" collides with another step`)
    seenIds.add(id)
    if (step.kind === 'sleep' && (!Number.isSafeInteger(step.durationMs) || step.durationMs < 1)) {
      throw new Error(`workflowRule(${spec.name}): sleep "${step.name}" durationMs must be a positive integer`)
    }
    if (step.kind === 'await' && step.timeoutMs !== undefined && (!Number.isSafeInteger(step.timeoutMs) || step.timeoutMs < 1)) {
      throw new Error(`workflowRule(${spec.name}): await "${step.name}" timeoutMs must be a positive integer`)
    }
    if (step.kind === 'activity' && step.resourceAmount !== undefined && (!Number.isSafeInteger(step.resourceAmount) || step.resourceAmount < 0)) {
      throw new Error(`workflowRule(${spec.name}): activity "${step.name}" resourceAmount must be a non-negative integer`)
    }
    return {index, kind: step.kind, name: step.name, id, spec: step}
  })
}

// --- Core state-machine construction --------------------------------------------------------------------------------

function buildWorkflowRuleInternal(spec: WorkflowSpec, metas: readonly WorkflowStepMeta[], crashable: boolean): AnyRule {
  const N = metas.length
  const hasCompensations = metas.some(m => m.spec.kind === 'activity' && m.spec.compensation)
  const hasResources = metas.some(m => m.spec.kind === 'activity' && (m.spec.resourceAmount ?? 0) > 0)
  const hasGuards = metas.some(m => m.spec.kind === 'activity' && m.spec.requiresGuard)
  const hasCanFail = metas.some(m => m.spec.kind === 'activity' && m.spec.canFail)
  const hasDeferreds = metas.some(m => m.spec.kind === 'await')
  const hasClocks = metas.some(m => m.spec.kind === 'sleep' || (m.spec.kind === 'await' && m.spec.timeoutMs !== undefined))

  const ops: string[] = ['step']
  if (hasClocks) ops.push('tick')
  if (hasDeferreds) ops.push('resolve')
  if (crashable) ops.push('crash')

  const stateInit: Record<string, number> = {
    pc: 0,
    status: WORKFLOW_STATUS.running,
    ...(hasClocks ? {clock: 0} : {}),
    crashes: 0,
  }
  if (hasGuards) stateInit['guard_approved'] = 0
  if (hasResources) stateInit['reserved'] = 0

  for (const m of metas) {
    if (m.spec.kind === 'activity') {
      stateInit[`act_${m.id}_done`] = 0
      stateInit[`act_${m.id}_ok`] = 0
      stateInit[`act_${m.id}_fail`] = 0
      stateInit[`act_${m.id}_execs`] = 0
      if (m.spec.requiresGuard) stateInit[`act_${m.id}_guarded`] = 0
      if (m.spec.compensation) stateInit[`comp_${m.id}_ran`] = 0
    } else if (m.spec.kind === 'sleep') {
      stateInit[`clk_${m.id}_sched`] = 0
      stateInit[`clk_${m.id}_wake`] = 0
      stateInit[`clk_${m.id}_done`] = 0
    } else {
      // def_state: 0 = pending, 1 = succeeded, 2 = failed, 3 = timed_out
      stateInit[`def_${m.id}_state`] = 0
      stateInit[`def_${m.id}_done`] = 0
      if (m.spec.timeoutMs !== undefined) {
        stateInit[`def_${m.id}_sched`] = 0
        stateInit[`def_${m.id}_deadline`] = 0
      }
    }
  }

  const inputsSpec: Record<string, Any> = {
    op: oneOf(...ops),
    ...(hasClocks ? {dt: nat} : {}),
    ...(hasCanFail || hasDeferreds ? {outcome: nat} : {}),
    ...(hasDeferreds ? {target: nat} : {}),
    ...(hasGuards ? {guard_ok: nat} : {}),
  }

  const compMetas = metas.filter(m => m.spec.kind === 'activity' && m.spec.compensation)

  const r = rule(crashable ? spec.name : `${spec.name} (crash-free)`)
    .inputs(inputsSpec)
    .state(stateInit)
    .flags((env: Any) => {
      const isRunning: Cond = env.status.eq(WORKFLOW_STATUS.running)
      const isCompensating: Cond = env.status.eq(WORKFLOW_STATUS.compensating)
      const isActive: Cond = isRunning.or(isCompensating)
      const isTerminal: Cond = isActive.not()
      const anyUncompensated: Cond = compMetas.length > 0
        ? any(...compMetas.map(cm => env[`act_${cm.id}_ok`].eq(1).and(env[`comp_${cm.id}_ran`].eq(0))))
        : no
      return {
        active: isActive,
        terminal: isTerminal,
        running: isRunning,
        compensating: isCompensating,
        has_pending_comp: anyUncompensated,
      }
    })
    .step((env: Any) => {
      const isStep: Cond = env.op.is('step')
      const isTick: Cond = hasClocks ? env.op.is('tick') : no
      const isResolve: Cond = hasDeferreds ? env.op.is('resolve') : no
      const isCrash: Cond = crashable ? env.op.is('crash') : no

      const isRunning: Cond = env.status.eq(WORKFLOW_STATUS.running)
      const isCompensating: Cond = env.status.eq(WORKFLOW_STATUS.compensating)
      const isActive: Cond = isRunning.or(isCompensating)

      const next: Record<string, Term> = {}
      // Default: keep every state field unchanged
      for (const key of Object.keys(stateInit)) next[key] = env[key]

      // --- 1. Clock tick (`op == 'tick'`) ---
      if (hasClocks) {
        next['clock'] = when(isTick.and(isActive), env.clock.plus(env.dt), env.clock)
      }

      // --- 2. External DurableDeferred resolution (`op == 'resolve'`) ---
      // Write-once: only resolves a pending deferred (`state == 0`) to `1` (succeed) or `2` (fail).
      if (hasDeferreds) {
        const validOutcome: Cond = env.outcome.eq(1).or(env.outcome.eq(2))
        for (const m of metas) {
          if (m.spec.kind !== 'await') continue
          const stKey = `def_${m.id}_state`
          const canResolve: Cond = isResolve.and(isActive).and(env.target.eq(m.index)).and(env[stKey].eq(0)).and(validOutcome)
          next[stKey] = when(canResolve, env.outcome, next[stKey]!)
        }
      }

      // --- 3. Forward execution (`op == 'step' && status == running`) ---
      // Helper: does any compensatable activity before step `idx` have `act_k_ok == 1`?
      const hasCompBefore = (idx: number): Cond => {
        const priors = compMetas.filter(cm => cm.index < idx)
        return priors.length > 0
          ? any(...priors.map(cm => env[`act_${cm.id}_ok`].eq(1).and(env[`comp_${cm.id}_ran`].eq(0))))
          : no
      }

      const failStatusAt = (idx: number): Term =>
        hasCompensations
          ? when(hasCompBefore(idx), lit(WORKFLOW_STATUS.compensating), lit(WORKFLOW_STATUS.failed))
          : lit(WORKFLOW_STATUS.failed)

      let nextPc: Term = env.pc
      let nextStatus: Term = env.status
      let nextReserved: Term | undefined = hasResources ? env.reserved : undefined
      let nextGuardApproved: Term | undefined = hasGuards ? env.guard_approved : undefined

      for (const m of metas) {
        const atStep: Cond = isStep.and(isRunning).and(env.pc.eq(m.index))
        const isLast = m.index === N - 1
        const advanceStatus: Term = isLast ? lit(WORKFLOW_STATUS.completed) : lit(WORKFLOW_STATUS.running)
        const advancePc: Term = lit(m.index + 1)

        if (m.spec.kind === 'activity') {
          const doneKey = `act_${m.id}_done`
          const okKey = `act_${m.id}_ok`
          const failKey = `act_${m.id}_fail`
          const execKey = `act_${m.id}_execs`
          const guardedKey = `act_${m.id}_guarded`

          const hit: Cond = m.spec.unmemoized ? no : env[doneKey].eq(1)
          const miss: Cond = hit.not()

          // Guard check (if requiresGuard: guard_ok == 1 must hold; also latches guard_approved)
          const guardPasses: Cond = m.spec.requiresGuard ? env.guard_ok.eq(1) : yes
          const guardBlocks: Cond = guardPasses.not()

          // Outcome when executed (if canFail: outcome == 0 means fail, else succeed)
          const execFails: Cond = m.spec.canFail ? env.outcome.eq(0) : no
          const execSucceeds: Cond = execFails.not()

          // Journal hit (replay): never increments execs, replays stored outcome!
          const hitOk: Cond = atStep.and(hit).and(env[okKey].eq(1))
          const hitFail: Cond = atStep.and(hit).and(env[failKey].eq(1))

          // Journal miss: executes if guard passes
          const missGuardFail: Cond = atStep.and(miss).and(guardBlocks)
          const missExec: Cond = atStep.and(miss).and(guardPasses)
          const missOk: Cond = missExec.and(execSucceeds)
          const missFail: Cond = missExec.and(execFails)

          next[doneKey] = when(missExec, lit(1), next[doneKey]!)
          next[okKey] = when(missOk, lit(1), next[okKey]!)
          next[failKey] = when(missFail, lit(1), next[failKey]!)
          next[execKey] = when(missExec, env[execKey].plus(1), next[execKey]!)

          if (m.spec.requiresGuard) {
            next[guardedKey] = when(missExec, lit(1), next[guardedKey]!)
            if (nextGuardApproved) {
              nextGuardApproved = when(missExec, lit(1), nextGuardApproved)
            }
          }

          if (nextReserved && (m.spec.resourceAmount ?? 0) > 0) {
            const amt = m.spec.resourceAmount!
            nextReserved = when(missOk, nextReserved.plus(amt), nextReserved)
          }

          nextPc = when(hitOk.or(missOk), advancePc, nextPc)
          nextStatus = when(
            hitOk.or(missOk),
            advanceStatus,
            when(hitFail.or(missFail).or(missGuardFail), failStatusAt(m.index), nextStatus),
          )
        } else if (m.spec.kind === 'sleep') {
          const schedKey = `clk_${m.id}_sched`
          const wakeKey = `clk_${m.id}_wake`
          const doneKey = `clk_${m.id}_done`

          const hit: Cond = env[doneKey].eq(1)
          const notSched: Cond = hit.not().and(env[schedKey].eq(0))
          const ready: Cond = hit.not().and(env[schedKey].eq(1)).and(env.clock.atLeast(env[wakeKey]))

          const doSched: Cond = atStep.and(notSched)
          const doWake: Cond = atStep.and(ready)
          const doAdvance: Cond = atStep.and(hit).or(doWake)

          next[schedKey] = when(doSched, lit(1), next[schedKey]!)
          next[wakeKey] = when(doSched, env.clock.plus(m.spec.durationMs), next[wakeKey]!)
          next[doneKey] = when(doWake, lit(1), next[doneKey]!)

          nextPc = when(doAdvance, advancePc, nextPc)
          nextStatus = when(doAdvance, advanceStatus, nextStatus)
        } else {
          // DurableDeferred.await
          const stKey = `def_${m.id}_state`
          const doneKey = `def_${m.id}_done`
          const hasTimeout = m.spec.timeoutMs !== undefined
          const schedKey = `def_${m.id}_sched`
          const deadlineKey = `def_${m.id}_deadline`
          const onTimeout = m.spec.onTimeout ?? 'escalate'

          const hit: Cond = env[doneKey].eq(1)
          const pending: Cond = hit.not().and(env[stKey].eq(0))
          const resolvedOk: Cond = env[stKey].eq(1)
          const resolvedFail: Cond = env[stKey].eq(2)
          const resolvedTimeout: Cond = env[stKey].eq(3)

          const doSched: Cond = hasTimeout ? atStep.and(pending).and(env[schedKey].eq(0)) : no
          const doTimeout: Cond = hasTimeout
            ? atStep.and(pending).and(env[schedKey].eq(1)).and(env.clock.atLeast(env[deadlineKey]))
            : no

          const doOk: Cond = atStep.and(resolvedOk)
          const doFail: Cond = atStep.and(resolvedFail)
          const doTimedOut: Cond = atStep.and(resolvedTimeout).or(doTimeout)

          if (hasTimeout) {
            next[schedKey] = when(doSched, lit(1), next[schedKey]!)
            next[deadlineKey] = when(doSched, env.clock.plus(m.spec.timeoutMs!), next[deadlineKey]!)
            next[stKey] = when(doTimeout, lit(3), next[stKey]!)
          }
          next[doneKey] = when(doOk.or(doFail).or(doTimeout), lit(1), next[doneKey]!)

          const timeoutStatus: Term = onTimeout === 'escalate'
            ? lit(WORKFLOW_STATUS.escalated)
            : onTimeout === 'compensate'
              ? failStatusAt(m.index)
              : lit(WORKFLOW_STATUS.failed)

          nextPc = when(doOk, advancePc, nextPc)
          nextStatus = when(
            doOk,
            advanceStatus,
            when(doFail, failStatusAt(m.index), when(doTimedOut, timeoutStatus, nextStatus)),
          )
        }
      }

      // --- 4. LIFO Saga Compensation Unwinding (`op == 'step' && status == compensating`) ---
      if (hasCompensations) {
        const doComp: Cond = isStep.and(isCompensating)
        // Strict LIFO: pick the highest-index compensatable activity with `act_i_ok == 1 && comp_i_ran == 0`.
        let higherPending: Cond = no
        for (let ci = compMetas.length - 1; ci >= 0; ci--) {
          const cm = compMetas[ci]!
          const okKey = `act_${cm.id}_ok`
          const compKey = `comp_${cm.id}_ran`
          const needsComp: Cond = env[okKey].eq(1).and(env[compKey].eq(0))
          const runThisComp: Cond = doComp.and(needsComp).and(higherPending.not())

          next[compKey] = when(runThisComp, env[compKey].plus(1), next[compKey]!)
          if (nextReserved && cm.spec.kind === 'activity' && (cm.spec.resourceAmount ?? 0) > 0) {
            const amt = cm.spec.resourceAmount!
            nextReserved = when(runThisComp, nextReserved.minus(amt), nextReserved)
          }
          higherPending = higherPending.or(needsComp)
        }
        // When no compensatable activity remains pending, finish in `compensated`.
        nextStatus = when(doComp.and(higherPending.not()), lit(WORKFLOW_STATUS.compensated), nextStatus)
      }

      // --- 5. Crash at any step (`op == 'crash'`) ---
      // Resets volatile `pc` back to 0 while keeping ALL durable state (journal, clock, deferreds, compensations, status).
      const doCrash: Cond = isCrash.and(isActive)
      next['pc'] = when(doCrash, lit(0), nextPc)
      next['status'] = nextStatus
      next['crashes'] = when(doCrash, env.crashes.plus(1), env.crashes)
      if (nextReserved) next['reserved'] = nextReserved
      if (nextGuardApproved) next['guard_approved'] = nextGuardApproved

      return next
    })

  return r as AnyRule
}

// --- Canonical laws for any workflow --------------------------------------------------------------------------------

function buildWorkflowLaws(
  spec: WorkflowSpec,
  metas: readonly WorkflowStepMeta[],
  r: AnyRule,
): {laws: Law[], stepLaws: StepLaw[], pcInvariants: Law[]} {
  const N = metas.length
  const laws: Law[] = []
  const stepLaws: StepLaw[] = []
  const pcInvariants: Law[] = []
  const compMetas = metas.filter(m => m.spec.kind === 'activity' && m.spec.compensation)
  const hasResources = metas.some(m => m.spec.kind === 'activity' && (m.spec.resourceAmount ?? 0) > 0)

  // 1. Structural pc & status invariants
  pcInvariants.push(r.law('pc stays within workflow bounds', (env: Any) => env.pc.atMost(N)))
  pcInvariants.push(r.law('status stays in valid enum range', (env: Any) => env.status.atMost(WORKFLOW_STATUS.escalated)))
  pcInvariants.push(r.law('running workflow has pc strictly below N', (env: Any) => env.status.eq(WORKFLOW_STATUS.running).implies(env.pc.lt(N))))
  pcInvariants.push(r.law('completed workflow reached final pc', (env: Any) => env.status.eq(WORKFLOW_STATUS.completed).implies(env.pc.eq(N))))
  if (compMetas.length === 0) {
    pcInvariants.push(
      r.law('no compensating status without compensations', (env: Any) =>
        env.status.eq(WORKFLOW_STATUS.compensating).not(),
      ),
    )
  }
  for (const cm of compMetas) {
    pcInvariants.push(
      r.law(`running workflow has not compensated "${cm.name}" yet`, (env: Any) =>
        env.status.eq(WORKFLOW_STATUS.running).implies(env[`comp_${cm.id}_ran`].eq(0)),
      ),
    )
  }

  // Prefix-completion invariant: every step strictly before `pc` is already completed in the durable journal.
  for (const m of metas) {
    if (m.spec.kind === 'activity') {
      if (!m.spec.unmemoized) {
        pcInvariants.push(
          r.law(`activity "${m.name}" recorded ok whenever pc > ${m.index}`, (env: Any) =>
            env.pc.gt(m.index).implies(env[`act_${m.id}_done`].eq(1).and(env[`act_${m.id}_ok`].eq(1))),
          ),
        )
      }
      pcInvariants.push(
        r.law(`activity "${m.name}" ok and fail are mutually exclusive and bounded`, (env: Any) =>
          all(
            env[`act_${m.id}_done`].atMost(1),
            env[`act_${m.id}_ok`].atMost(1),
            env[`act_${m.id}_fail`].atMost(1),
            env[`act_${m.id}_ok`].plus(env[`act_${m.id}_fail`]).eq(env[`act_${m.id}_done`]),
          ),
        ),
      )
      // At-most-once execution across crashes/replays!
      laws.push(
        r.law(`activity "${m.name}" executes at most once across crashes`, (env: Any) =>
          env[`act_${m.id}_execs`].atMost(1),
        ),
      )
      // Journal agrees with external execution count!
      laws.push(
        r.law(`activity "${m.name}" execution count matches durable journal`, (env: Any) =>
          env[`act_${m.id}_execs`].eq(env[`act_${m.id}_done`]),
        ),
      )
      // Guarded / irreversible activity safety
      if (m.spec.requiresGuard) {
        laws.push(
          r.law(`guarded activity "${m.name}" never executes without its guard`, (env: Any) =>
            env[`act_${m.id}_execs`].gt(0).implies(env[`act_${m.id}_guarded`].eq(1)),
          ),
        )
      }
      // Compensation bounds & conservation
      if (m.spec.compensation) {
        laws.push(
          r.law(`compensation for "${m.name}" runs at most once and only after success`, (env: Any) =>
            env[`comp_${m.id}_ran`].atMost(env[`act_${m.id}_ok`]).and(env[`comp_${m.id}_ran`].atMost(1)),
          ),
        )
        laws.push(
          r.law(`compensated workflow rolled back "${m.name}"`, (env: Any) =>
            env.status.eq(WORKFLOW_STATUS.compensated).and(env[`act_${m.id}_ok`].eq(1)).implies(env[`comp_${m.id}_ran`].eq(1)),
          ),
        )
        laws.push(
          r.law(`failed workflow without compensation had no unrolled "${m.name}"`, (env: Any) =>
            env.status.eq(WORKFLOW_STATUS.failed).and(env[`act_${m.id}_ok`].eq(1)).implies(env[`comp_${m.id}_ran`].eq(1)),
          ),
        )
      }
      // Durable journal monotonicity step law
      stepLaws.push(
        r.stepLaw(`activity "${m.name}" durable journal is monotonic`, (before: Any, after: Any) =>
          before[`act_${m.id}_done`].atMost(after[`act_${m.id}_done`]),
        ),
      )
    } else if (m.spec.kind === 'sleep') {
      pcInvariants.push(
        r.law(`sleep "${m.name}" done whenever pc > ${m.index}`, (env: Any) =>
          all(
            env[`clk_${m.id}_sched`].atMost(1),
            env[`clk_${m.id}_done`].atMost(env[`clk_${m.id}_sched`]),
            env.pc.gt(m.index).implies(env[`clk_${m.id}_done`].eq(1)),
          ),
        ),
      )
      laws.push(
        r.law(`sleep "${m.name}" only completes after its durable clock wakes`, (env: Any) =>
          env[`clk_${m.id}_done`].eq(1).implies(env.clock.atLeast(env[`clk_${m.id}_wake`])),
        ),
      )
    } else {
      // DurableDeferred
      pcInvariants.push(
        r.law(`deferred "${m.name}" succeeded whenever pc > ${m.index}`, (env: Any) =>
          all(
            env[`def_${m.id}_state`].atMost(3),
            env[`def_${m.id}_done`].atMost(1),
            env[`def_${m.id}_done`].eq(1).implies(env[`def_${m.id}_state`].gt(0)),
            env.pc.gt(m.index).implies(env[`def_${m.id}_done`].eq(1).and(env[`def_${m.id}_state`].eq(1))),
          ),
        ),
      )
      // Every activity AFTER a DurableDeferred.await never executes while the deferred is still pending!
      for (const later of metas) {
        if (later.index <= m.index || later.spec.kind !== 'activity') continue
        laws.push(
          r.law(`activity "${later.name}" never fires before deferred "${m.name}" resolves`, (env: Any) =>
            env[`act_${later.id}_execs`].gt(0).implies(env[`def_${m.id}_state`].eq(1)),
          ),
        )
      }
      // Ordering invariant: later steps cannot execute before an earlier step finished
      if (m.spec.timeoutMs !== undefined) {
        pcInvariants.push(
          r.law(`deferred "${m.name}" timeout metadata bounded`, (env: Any) =>
            all(
              env[`def_${m.id}_sched`].atMost(1),
              env[`def_${m.id}_state`].eq(3).implies(env[`def_${m.id}_sched`].eq(1).and(env.clock.atLeast(env[`def_${m.id}_deadline`]))),
            ),
          ),
        )
      }
    }

    // Strict causal ordering across sequential steps: step `later` only executes once prior step `m` succeeded.
    for (const later of metas) {
      if (later.index <= m.index) continue
      if (later.spec.kind === 'activity' && m.spec.kind === 'activity' && !m.spec.unmemoized) {
        pcInvariants.push(
          r.law(`activity "${later.name}" waits for prior "${m.name}"`, (env: Any) =>
            env[`act_${later.id}_done`].eq(1).implies(env[`act_${m.id}_ok`].eq(1)),
          ),
        )
      } else if (later.spec.kind === 'activity' && m.spec.kind === 'sleep') {
        pcInvariants.push(
          r.law(`activity "${later.name}" waits for sleep "${m.name}"`, (env: Any) =>
            env[`act_${later.id}_done`].eq(1).implies(env[`clk_${m.id}_done`].eq(1)),
          ),
        )
      } else if (later.spec.kind === 'activity' && m.spec.kind === 'await') {
        pcInvariants.push(
          r.law(`activity "${later.name}" waits for deferred "${m.name}"`, (env: Any) =>
            env[`act_${later.id}_done`].eq(1).implies(env[`def_${m.id}_done`].eq(1).and(env[`def_${m.id}_state`].eq(1))),
          ),
        )
      }
    }
  }

  // Strict LIFO compensation ordering invariant: if compensatable activity i < j both succeeded,
  // compensation i cannot run while compensation j has not yet run!
  for (let a = 0; a < compMetas.length; a++) {
    for (let b = a + 1; b < compMetas.length; b++) {
      const earlier = compMetas[a]!
      const later = compMetas[b]!
      laws.push(
        r.law(`LIFO compensation: "${later.name}" compensates before "${earlier.name}"`, (env: Any) =>
          env[`act_${later.id}_ok`].eq(1).and(env[`comp_${earlier.id}_ran`].eq(1)).implies(env[`comp_${later.id}_ran`].eq(1)),
        ),
      )
    }
  }

  // Resource conservation invariant: `reserved` equals sum of uncompensated resource amounts; 0 on full rollback!
  if (hasResources) {
    const netReserved = (env: Any): Term => {
      let sum: Term = lit(0)
      for (const m of metas) {
        if (m.spec.kind !== 'activity' || !m.spec.resourceAmount) continue
        const amt = m.spec.resourceAmount
        const held: Term = m.spec.compensation
          ? env[`act_${m.id}_ok`].minus(env[`comp_${m.id}_ran`])
          : env[`act_${m.id}_ok`]
        sum = sum.plus(amt === 1 ? held : held.times(amt))
      }
      return sum
    }
    laws.push(r.law('saga resource conservation: reserved equals net uncompensated reservations', (env: Any) => env.reserved.eq(netReserved(env))))
    if (metas.every(m => m.spec.kind !== 'activity' || !m.spec.resourceAmount || m.spec.compensation)) {
      laws.push(
        r.law('saga rollback conserves resources to zero on failure', (env: Any) =>
          env.status.eq(WORKFLOW_STATUS.compensated).or(env.status.eq(WORKFLOW_STATUS.failed)).implies(env.reserved.eq(0)),
        ),
      )
    }
  }

  // Terminal state immutability step law
  stepLaws.push(
    r.stepLaw('terminal workflow status is absorbing', (before: Any, after: Any) =>
      before.status.atLeast(WORKFLOW_STATUS.completed).implies(after.status.eq(before.status)),
    ),
  )

  return {laws, stepLaws, pcInvariants}
}

/**
 * Build a formal durable-workflow model (`WorkflowModel`) with canonical laws for `Activity`,
 * `DurableClock`, `DurableDeferred`, LIFO compensations, and crash-at-any-step replay.
 */
export function workflowRule(spec: WorkflowSpec): WorkflowModel {
  const metas = validateSpec(spec)
  const crashable = spec.crashable !== false
  const r = buildWorkflowRuleInternal(spec, metas, crashable)
  const crashFreeRule = crashable ? buildWorkflowRuleInternal(spec, metas, false) : r
  const {laws, stepLaws, pcInvariants} = buildWorkflowLaws(spec, metas, r)
  return {
    name: spec.name,
    spec,
    steps: metas,
    rule: r,
    crashFreeRule,
    laws,
    stepLaws,
    pcInvariants,
  }
}

// --- Proving workflow safety + crash-at-any-step replay equivalence -------------------------------------------------

export type WorkflowProofResult = {
  readonly proven: boolean
  readonly checked: boolean
  readonly verdict: Verdict
  readonly counterexample?: {
    readonly law: string
    readonly params: Record<string, number>
    readonly trace: Request[]
  }
}

/**
 * Prove all canonical workflow safety invariants & step laws (plus any user-supplied extra laws).
 * On failure, returns a minimized counterexample trace.
 */
export function proveWorkflow(
  wf: WorkflowModel,
  extraLaws: readonly Law[] = [],
  opts: ProveOptions = {},
): WorkflowProofResult {
  const allLaws = [...wf.pcInvariants, ...wf.laws, ...extraLaws]
  const verdict = proveSteps(wf.rule, allLaws, [...wf.stepLaws], {search: false, ...opts})
  if (verdict.proven && verdict.checked) {
    return {proven: true, checked: true, verdict}
  }
  const failingName = verdict.goal?.replace(/\s+@(init|step)$/, '')
  const searchOrder = failingName
    ? [
      ...[...wf.laws, ...extraLaws].filter(l => l.name === failingName),
      ...[...wf.laws, ...extraLaws].filter(l => l.name !== failingName),
    ]
    : [...wf.laws, ...extraLaws]
  for (const law of searchOrder) {
    const hit = search(wf.rule.machine, law, 4, 2)
    if (hit) {
      const shrunk = minimizeRun(wf.rule, law, hit, {ms: 500})
      return {
        proven: false,
        checked: false,
        verdict,
        counterexample: {law: law.name, params: shrunk.params, trace: shrunk.trace},
      }
    }
    if (failingName && law.name === failingName) break
  }
  return {proven: false, checked: false, verdict}
}

export type CrashReplayEquivalenceResult = {
  readonly proven: boolean
  readonly checked: boolean
  readonly singleRunVerdict: Verdict
  readonly twoRunVerdict: Verdict
  readonly pairRule: AnyRule
  readonly counterexample?: {
    readonly law: string
    readonly params: Record<string, number>
    readonly trace: Request[]
  }
}

/**
 * Prove crash-at-any-step replay equivalence via two-run stuttering product (`core/relational.ts`):
 *
 * Side `a_` is the crash-capable workflow (may crash at ANY `pc` and replay from `pc = 0`).
 * Side `b_` is the uninterrupted crash-free workflow.
 * Side `b_` stutters (`stays`) whenever `a_` crashes OR `a_` is replaying an already-journaled prefix (`a_pc < b_pc`).
 *
 * Proves inductively (kernel-checked, zero new trusted code) that at every step of every unbounded run:
 *   - Every durable field (status, clock, activity journal, execution counts, compensations, deferreds, resources)
 *     is IDENTICAL between the crash+replay run `a_` and the uninterrupted run `b_`.
 */
export function proveCrashReplayEquivalence(
  wf: WorkflowModel,
  opts: ProveOptions = {},
): CrashReplayEquivalenceResult {
  const single = proveWorkflow(wf, [], opts)

  // Construct two-run product: `a_` = crash-capable, `b_` = crash-free.
  // Keep `a_op` and `b_op` separate (since `a_` also includes `'crash'`) and tie them via `given` + `stays`.
  const sharedInputs = ['dt', 'outcome', 'target', 'guard_ok'].filter(k => wf.rule.machine.inputs.includes(k))
  const hasClocks = wf.rule.machine.inputs.includes('dt')
  const hasDeferreds = wf.rule.machine.inputs.includes('target')
  const pair = twoRuns(wf.rule, wf.crashFreeRule, {
    name: `${wf.name}: crash-replay equivalence`,
    shared: sharedInputs,
    stays: (env: Any) =>
      env.a_op.is('crash').or(
        env.a_op.is('step').and(env.a_status.eq(WORKFLOW_STATUS.running)).and(env.a_pc.lt(env.b_pc)),
      ),
    given: (env: Any) =>
      all(
        env.a_op.is('step').implies(env.b_op.is('step')),
        ...(hasClocks ? [env.a_op.is('tick').implies(env.b_op.is('tick'))] : []),
        ...(hasDeferreds ? [env.a_op.is('resolve').implies(env.b_op.is('resolve'))] : []),
      ),
    refusals: 'assumed',
  })

  // Lift single-run invariants onto `a_` and only the compact pc-prefix invariants onto `b_`
  // (all durable `b_` laws follow directly from `liftedA` + `eqLaws`, avoiding redundant proof work!).
  const liftedA = [...wf.pcInvariants, ...wf.laws].map(l => lift(l, wf.rule, 'a_', sharedInputs))
  const liftedB = wf.pcInvariants.map(l => lift(l, wf.crashFreeRule, 'b_', sharedInputs))

  // Durable state fields that must ALWAYS match between crash-capable `a_` and crash-free `b_`
  const durableFields = Object.keys(wf.rule.machine.state).filter(k => k !== 'pc' && k !== 'crashes')
  const eqLaws: Law[] = [
    pair.law('replaying pc never overtakes uninterrupted pc', (env: Any) =>
      env.a_status.eq(WORKFLOW_STATUS.running).implies(env.a_pc.atMost(env.b_pc)),
    ),
    ...durableFields.map(field =>
      pair.law(`crash-replay equivalence: ${field}`, (env: Any) => env[`a_${field}`].eq(env[`b_${field}`])),
    ),
  ]

  const twoRunVerdict = proveRule(pair, [...liftedA, ...liftedB, ...eqLaws], {search: false, ...opts})
  if (single.proven && single.checked && twoRunVerdict.proven && twoRunVerdict.checked) {
    return {
      proven: true,
      checked: true,
      singleRunVerdict: single.verdict,
      twoRunVerdict,
      pairRule: pair,
    }
  }

  const failingEqName = twoRunVerdict.goal?.replace(/\s+@(init|step)$/, '')
  const eqTargets = failingEqName ? eqLaws.filter(l => l.name === failingEqName) : []
  const searchTargets = eqTargets.length > 0
    ? eqTargets
    : [
      ...eqLaws.filter(l => l.name.endsWith('_execs')),
      ...eqLaws.filter(l => l.name.endsWith(': status')),
    ]
  for (const law of searchTargets) {
    const hit = search(pair.machine, law, 4, 1)
    if (hit) {
      const shrunk = minimizeRun(pair, law, hit, {ms: 500})
      return {
        proven: false,
        checked: false,
        singleRunVerdict: single.verdict,
        twoRunVerdict,
        pairRule: pair,
        counterexample: {law: law.name, params: shrunk.params, trace: shrunk.trace},
      }
    }
  }

  return {
    proven: false,
    checked: false,
    singleRunVerdict: single.verdict,
    twoRunVerdict,
    pairRule: pair,
    ...(single.counterexample ? {counterexample: single.counterexample} : {}),
  }
}

// --- Deadlock-freedom liveness (`leadsTo` / `Live.lean`) ------------------------------------------------------------

export type WorkflowLivenessOptions = {
  /**
   * Whether external callers are assumed to eventually resolve unbounded `DurableDeferred`s (those without `timeoutMs`).
   * Default: `false` — so an unbounded `DurableDeferred` WITHOUT a `DurableClock` timeout is caught as a deadlock risk!
   */
  readonly assumeFairResolution?: boolean
  /**
   * Whether to check liveness on the crash-free scheduling view (default: `true`, since unbounded adversarial crashes
   * on every single step trivially prevent any system from terminating without crash-fairness).
   */
  readonly assumeEventuallyStopsCrashing?: boolean
  readonly prove?: ProveOptions
}

export type WorkflowLivenessResult = {
  readonly proven: boolean
  readonly checked: boolean
  readonly deadlockFree: boolean
  readonly unboundedDeferreds: readonly string[]
  readonly verdict?: Verdict
  readonly liveness?: Liveness
  readonly reason?: string
}

/**
 * Prove deadlock-freedom for a durable workflow using `gdp-wired`'s `leadsTo` / `proveLeadsTo` (`Live.lean`):
 * every active workflow (`running` or `compensating`) eventually reaches a terminal state
 * (`completed | compensated | failed | escalated`) under bounded `DurableClock` timeouts & weak step/clock fairness.
 *
 * If any `DurableDeferred.await` lacks a `timeoutMs` and `assumeFairResolution` is `false` (default),
 * fails closed and reports the unbounded deferred names that can deadlock the workflow forever.
 */
export function proveWorkflowLiveness(
  wf: WorkflowModel,
  opts: WorkflowLivenessOptions = {},
): WorkflowLivenessResult {
  const unboundedDeferreds = wf.steps
    .filter(m => m.spec.kind === 'await' && m.spec.timeoutMs === undefined)
    .map(m => m.name)

  if (unboundedDeferreds.length > 0 && !opts.assumeFairResolution) {
    return {
      proven: false,
      checked: false,
      deadlockFree: false,
      unboundedDeferreds,
      reason: `workflow "${wf.name}" awaits DurableDeferred(s) [${unboundedDeferreds.join(', ')}] with no DurableClock timeout/escalation path (pass assumeFairResolution: true only if external resolution is guaranteed)`,
    }
  }

  const targetRule = opts.assumeEventuallyStopsCrashing !== false ? wf.crashFreeRule : wf.rule
  const {laws, pcInvariants} = buildWorkflowLaws(wf.spec, wf.steps, targetRule)
  const N = wf.steps.length
  const compMetas = wf.steps.filter(m => m.spec.kind === 'activity' && m.spec.compensation)

  // Construct helpful fair requests per region using the exact `op` enum indices for this rule's active inputs.
  const targetInputs = new Set(targetRule.machine.inputs)
  const hasClocks = targetInputs.has('dt')
  const hasDeferreds = targetInputs.has('target')
  const opOrder: string[] = ['step']
  if (hasClocks) opOrder.push('tick')
  if (hasDeferreds) opOrder.push('resolve')
  const OP_STEP = opOrder.indexOf('step')
  const OP_TICK = opOrder.indexOf('tick')
  const OP_RESOLVE = opOrder.indexOf('resolve')
  const mkReq = (opIdx: number, dt = 0, outcome = 1, target = 0, guardOk = 1): Record<string, TermLike> => ({
    op: opIdx,
    ...(targetInputs.has('dt') ? {dt} : {}),
    ...(targetInputs.has('outcome') ? {outcome} : {}),
    ...(targetInputs.has('target') ? {target} : {}),
    ...(targetInputs.has('guard_ok') ? {guard_ok: guardOk} : {}),
  })
  const helpful: {when: (env: Any) => Cond, request: (env: Any) => Record<string, TermLike>}[] = []

  const waitingClockConds: Cond[] = []
  for (const m of wf.steps) {
    if (m.spec.kind === 'sleep') {
      const waitFn = (env: Any): Cond =>
        env.status.eq(WORKFLOW_STATUS.running)
          .and(env.pc.eq(m.index))
          .and(env[`clk_${m.id}_done`].eq(0))
          .and(env[`clk_${m.id}_sched`].eq(1))
          .and(env.clock.lt(env[`clk_${m.id}_wake`]))
      helpful.push({
        when: waitFn,
        request: () => mkReq(OP_TICK, 1),
      })
      waitingClockConds.push(yes) // placeholder to know we have clock waits
    } else if (m.spec.kind === 'await') {
      if (m.spec.timeoutMs !== undefined) {
        const waitFn = (env: Any): Cond =>
          env.status.eq(WORKFLOW_STATUS.running)
            .and(env.pc.eq(m.index))
            .and(env[`def_${m.id}_done`].eq(0))
            .and(env[`def_${m.id}_state`].eq(0))
            .and(env[`def_${m.id}_sched`].eq(1))
            .and(env.clock.lt(env[`def_${m.id}_deadline`]))
        helpful.push({
          when: waitFn,
          request: () => mkReq(OP_TICK, 1),
        })
      } else if (opts.assumeFairResolution) {
        helpful.push({
          when: (env: Any) =>
            env.status.eq(WORKFLOW_STATUS.running)
              .and(env.pc.eq(m.index))
              .and(env[`def_${m.id}_state`].eq(0)),
          request: () => mkReq(OP_RESOLVE, 0, 1, m.index),
        })
      }
    }
  }

  // Fallback helpful step for all other active states (scheduling timers, running activities, firing timeouts, compensating)
  helpful.push({
    when: (env: Any) => {
      const waitChecks: Cond[] = []
      for (const m of wf.steps) {
        if (m.spec.kind === 'sleep') {
          waitChecks.push(
            env.status.eq(WORKFLOW_STATUS.running)
              .and(env.pc.eq(m.index))
              .and(env[`clk_${m.id}_done`].eq(0))
              .and(env[`clk_${m.id}_sched`].eq(1))
              .and(env.clock.lt(env[`clk_${m.id}_wake`])),
          )
        } else if (m.spec.kind === 'await') {
          if (m.spec.timeoutMs !== undefined) {
            waitChecks.push(
              env.status.eq(WORKFLOW_STATUS.running)
                .and(env.pc.eq(m.index))
                .and(env[`def_${m.id}_done`].eq(0))
                .and(env[`def_${m.id}_state`].eq(0))
                .and(env[`def_${m.id}_sched`].eq(1))
                .and(env.clock.lt(env[`def_${m.id}_deadline`])),
            )
          } else if (opts.assumeFairResolution) {
            waitChecks.push(
              env.status.eq(WORKFLOW_STATUS.running)
                .and(env.pc.eq(m.index))
                .and(env[`def_${m.id}_state`].eq(0)),
            )
          }
        }
      }
      const isActive: Cond = env.status.lt(WORKFLOW_STATUS.completed)
      return waitChecks.length > 0 ? isActive.and(any(...waitChecks).not()) : isActive
    },
    request: () => mkReq(OP_STEP),
  })
  void waitingClockConds

  // Clean lexicographic ranking function (each helpful step strictly decreases it, and no non-helpful step increases it!):
  //   r0: phase (2 = running, 1 = compensating, 0 = terminal)
  //   r1: remaining forward steps when running (N - pc), or remaining compensations when compensating
  //   r2: unscheduled timer / unresolved deferred indicator (1 if current wait not yet scheduled/resolved, else 0)
  //   r3: remaining clock ticks until active sleep/timeout wakeup (`max(0, deadline - clock)`)
  const rank = (env: Any): TermLike[] => {
    const r0 = when(
      env.status.eq(WORKFLOW_STATUS.running),
      lit(2),
      when(env.status.eq(WORKFLOW_STATUS.compensating), lit(1), lit(0)),
    )

    let remComp: Term = lit(0)
    for (const cm of compMetas) {
      remComp = remComp.plus(env[`act_${cm.id}_ok`].minus(env[`comp_${cm.id}_ran`]))
    }
    const r1 = when(
      env.status.eq(WORKFLOW_STATUS.running),
      lit(N).minus(env.pc),
      when(env.status.eq(WORKFLOW_STATUS.compensating), remComp.plus(1), lit(0)),
    )

    // r2: 1 when at a sleep/timed-await not yet scheduled, or unbounded await still pending
    let unsched: Term = lit(0)
    let remTicks: Term = lit(0)
    for (const m of wf.steps) {
      const atM: Cond = env.status.eq(WORKFLOW_STATUS.running).and(env.pc.eq(m.index))
      if (m.spec.kind === 'sleep') {
        unsched = when(atM.and(env[`clk_${m.id}_done`].eq(0)).and(env[`clk_${m.id}_sched`].eq(0)), lit(1), unsched)
        remTicks = when(
          atM.and(env[`clk_${m.id}_done`].eq(0)).and(env[`clk_${m.id}_sched`].eq(1)).and(env.clock.lt(env[`clk_${m.id}_wake`])),
          env[`clk_${m.id}_wake`].minus(env.clock),
          remTicks,
        )
      } else if (m.spec.kind === 'await') {
        if (m.spec.timeoutMs !== undefined) {
          unsched = when(atM.and(env[`def_${m.id}_done`].eq(0)).and(env[`def_${m.id}_state`].eq(0)).and(env[`def_${m.id}_sched`].eq(0)), lit(1), unsched)
          remTicks = when(
            atM.and(env[`def_${m.id}_done`].eq(0)).and(env[`def_${m.id}_state`].eq(0)).and(env[`def_${m.id}_sched`].eq(1)).and(env.clock.lt(env[`def_${m.id}_deadline`])),
            env[`def_${m.id}_deadline`].minus(env.clock),
            remTicks,
          )
        } else {
          unsched = when(atM.and(env[`def_${m.id}_state`].eq(0)), lit(1), unsched)
        }
      }
    }
    return [r0, r1, unsched, remTicks]
  }

  const liveness = targetRule.leadsTo(`${wf.name}: deadlock-free termination`, {
    from: (env: Any) => env.status.lt(WORKFLOW_STATUS.completed),
    to: (env: Any) => env.status.atLeast(WORKFLOW_STATUS.completed),
    rank,
    helpful,
    fairness: 'weak',
  })

  const verdict = proveLeadsTo(targetRule, [...pcInvariants, ...laws], liveness, {search: false, ...opts.prove})
  return {
    proven: verdict.proven && verdict.checked,
    checked: verdict.checked,
    deadlockFree: verdict.proven && verdict.checked,
    unboundedDeferreds,
    verdict,
    liveness,
    ...(verdict.proven && verdict.checked ? {} : {reason: `liveness proof failed${verdict.goal ? ` at ${verdict.goal}` : ''}`}),
  }
}

// --- Safe in-flight workflow evolution (`proveWorkflowMigration`) ---------------------------------------------------

export type JournalCompatibilityIssue = {
  readonly kind:
    | 'renamed-or-removed-step-before-suspension'
    | 'reordered-step-before-suspension'
    | 'inserted-step-before-suspension'
    | 'changed-step-kind-before-suspension'
    | 'renamed-or-removed-suspension-point'
    | 'removed-compensation-for-completed-activity'
  readonly suspensionPoint: string
  readonly step: string
  readonly message: string
}

export type WorkflowMigrationOptions = {
  /** Optional explicit v1 -> v2 state variable overrides (merged with auto-mapped durable state). */
  readonly migrate?: (v1Env: Any) => Record<string, TermLike>
  /** Optional extra v1 laws assumed to hold. */
  readonly v1Laws?: readonly Law[]
  /** Optional extra v2 laws to prove preserved across migration. */
  readonly v2Laws?: readonly Law[]
  /** Optional flag comparison via `diffRules` (e.g. `'active'` or custom flag). */
  readonly compareFlag?: string | [string, string]
  /** Allow explicit step renames (v1 step name -> v2 step name) if the user provides an engine-level journal migration. */
  readonly renamedSteps?: Readonly<Record<string, string>>
  readonly prove?: ProveOptions
}

export type WorkflowMigrationResult = {
  readonly safe: boolean
  readonly proven: boolean
  readonly checked: boolean
  readonly journalCompatible: boolean
  readonly journalIssues: readonly JournalCompatibilityIssue[]
  readonly migration?: ProveMigrationResult
  readonly diff?: DiffRulesResult
  readonly reason?: string
}

/**
 * Check whether every in-flight v1 workflow paused at a `DurableClock` or `DurableDeferred` can safely
 * replay under v2 without journal divergence, re-executing completed activities, or losing compensations.
 */
export function checkWorkflowJournalCompatibility(
  v1: WorkflowModel,
  v2: WorkflowModel,
  renamedSteps: Readonly<Record<string, string>> = {},
): JournalCompatibilityIssue[] {
  const issues: JournalCompatibilityIssue[] = []
  const mapName = (name: string) => renamedSteps[name] ?? name

  const v2IndexByKey = new Map<string, {index: number, meta: WorkflowStepMeta}>()
  for (const m of v2.steps) v2IndexByKey.set(`${m.kind}:${m.name}`, {index: m.index, meta: m})

  // Check every potential suspension point in v1 (`sleep`, `await`, AND any activity that can fail/suspend)
  const suspensionIndices = v1.steps
    .filter(m => m.spec.kind === 'sleep' || m.spec.kind === 'await')
    .map(m => m.index)

  // If v1 has no explicit sleep/await, still check full replay compatibility across all steps (e.g. crash mid-workflow!)
  const checkpoints = suspensionIndices.length > 0 ? suspensionIndices : [v1.steps.length - 1]

  for (const cpIdx of checkpoints) {
    const cp = v1.steps[cpIdx]!
    const mappedCpName = mapName(cp.name)
    const v2Cp = v2IndexByKey.get(`${cp.kind}:${mappedCpName}`)

    if (cp.spec.kind === 'sleep' || cp.spec.kind === 'await') {
      if (!v2Cp) {
        issues.push({
          kind: 'renamed-or-removed-suspension-point',
          suspensionPoint: cp.name,
          step: cp.name,
          message: `in-flight v1 executions parked on ${cp.kind} "${cp.name}" cannot resume under v2 because "${mappedCpName}" no longer exists with kind "${cp.kind}"`,
        })
        continue
      }
    }

    // Verify prefix 0..cpIdx-1 matches v2's prefix in order without inserting/removing/renaming steps before the wait point!
    const prefixEnd = cp.spec.kind === 'sleep' || cp.spec.kind === 'await' ? cpIdx : v1.steps.length
    let lastV2Idx = -1
    const matchedV2Indices = new Set<number>()

    for (let i = 0; i < prefixEnd; i++) {
      const s1 = v1.steps[i]!
      const targetName = mapName(s1.name)
      const exactHit = v2IndexByKey.get(`${s1.kind}:${targetName}`)
      if (!exactHit) {
        const sameNameOtherKind = v2.steps.find(m => m.name === targetName)
        if (sameNameOtherKind) {
          issues.push({
            kind: 'changed-step-kind-before-suspension',
            suspensionPoint: cp.name,
            step: s1.name,
            message: `step "${s1.name}" changed kind from "${s1.kind}" to "${sameNameOtherKind.kind}" before suspension point "${cp.name}"`,
          })
        } else {
          issues.push({
            kind: 'renamed-or-removed-step-before-suspension',
            suspensionPoint: cp.name,
            step: s1.name,
            message: `step "${s1.name}" (${s1.kind}) before suspension point "${cp.name}" was renamed or removed in v2; in-flight replays will diverge or re-execute`,
          })
        }
        continue
      }

      if (exactHit.index < lastV2Idx) {
        issues.push({
          kind: 'reordered-step-before-suspension',
          suspensionPoint: cp.name,
          step: s1.name,
          message: `step "${s1.name}" was reordered in v2 (index ${exactHit.index} after prior step at ${lastV2Idx}) before suspension point "${cp.name}"`,
        })
      }
      lastV2Idx = Math.max(lastV2Idx, exactHit.index)
      matchedV2Indices.add(exactHit.index)

      if (
        s1.spec.kind === 'activity'
        && s1.spec.compensation
        && exactHit.meta.spec.kind === 'activity'
        && !exactHit.meta.spec.compensation
      ) {
        issues.push({
          kind: 'removed-compensation-for-completed-activity',
          suspensionPoint: cp.name,
          step: s1.name,
          message: `activity "${s1.name}" had a compensation in v1 that was removed in v2; a failure after resuming "${cp.name}" would leak uncompensated state`,
        })
      }
    }

    // Check if v2 inserted any new step BEFORE the suspension point!
    if (v2Cp) {
      for (let j = 0; j < v2Cp.index; j++) {
        if (!matchedV2Indices.has(j)) {
          const inserted = v2.steps[j]!
          issues.push({
            kind: 'inserted-step-before-suspension',
            suspensionPoint: cp.name,
            step: inserted.name,
            message: `v2 inserted new ${inserted.kind} "${inserted.name}" at index ${j} before suspension point "${cp.name}"; in-flight v1 executions lack a journal entry for it and will execute it unexpectedly on replay`,
          })
        }
      }
    }
  }

  return issues
}

/**
 * Prove safe in-flight evolution from workflow `v1` to `v2`:
 *   1. Checks durable journal & suspension-point compatibility (`checkWorkflowJournalCompatibility`).
 *   2. Proves via `core/evolve.ts`'s `proveMigration` that EVERY reachable v1 state (including every paused
 *      `DurableClock`/`DurableDeferred` state) migrates into v2's inductive invariants and remains inductive under v2!
 *   3. Optionally runs `diffRules` when `compareFlag` is provided.
 */
export function proveWorkflowMigration(
  v1: WorkflowModel,
  v2: WorkflowModel,
  opts: WorkflowMigrationOptions = {},
): WorkflowMigrationResult {
  const renamed = opts.renamedSteps ?? {}
  const journalIssues = checkWorkflowJournalCompatibility(v1, v2, renamed)
  const journalCompatible = journalIssues.length === 0

  if (!journalCompatible) {
    return {
      safe: false,
      proven: false,
      checked: false,
      journalCompatible: false,
      journalIssues,
      reason: `incompatible durable journal evolution (${journalIssues.length} issue(s)): ${journalIssues[0]!.message}`,
    }
  }

  // Build auto-mapping from v1 durable state -> v2 state.
  // Because replay starts from `pc = 0` on restart/deploy upgrade (or preserves `pc` when prefix matches 1:1):
  // If v2 adds steps AFTER all v1 steps (common safe evolution!), a v1 state with `status == completed`
  // stays `completed` at `v2.steps.length`, while an active/paused v1 state keeps its exact `pc` (or restarts at 0 with journal intact!).
  const v1ByMappedName = new Map<string, WorkflowStepMeta>()
  for (const m of v1.steps) v1ByMappedName.set(`${m.kind}:${renamed[m.name] ?? m.name}`, m)

  const v1Vars = new Set(Object.keys(v1.rule.machine.state))
  const v2Vars = Object.keys(v2.rule.machine.state)

  const autoMigrate = (env: Any): Record<string, TermLike> => {
    const out: Record<string, TermLike> = {}
    for (const key of v2Vars) {
      if (key === 'pc') {
        // Completed v1 stays completed at v2's final pc; active v1 resets pc to 0 (durable replay) OR keeps pc if prefix identical
        const prefixIdentical = v1.steps.every((s1, i) => {
          const s2 = v2.steps[i]
          return !!s2 && s2.kind === s1.kind && s2.name === (renamed[s1.name] ?? s1.name)
        })
        if (prefixIdentical && v2.steps.length === v1.steps.length) {
          out['pc'] = env.pc
        } else if (prefixIdentical && v2.steps.length > v1.steps.length) {
          // Completed v1 executions stay completed at N2; in-flight executions keep their pc (already <= N1 < N2)!
          out['pc'] = when(env.status.eq(WORKFLOW_STATUS.completed), lit(v2.steps.length), env.pc)
        } else {
          out['pc'] = when(env.status.eq(WORKFLOW_STATUS.completed), lit(v2.steps.length), lit(0))
        }
        continue
      }
      if (key === 'status' || key === 'clock' || key === 'crashes' || key === 'reserved' || key === 'guard_approved') {
        out[key] = v1Vars.has(key) ? env[key] : lit(0)
        continue
      }
      // Step-scoped durable variable: map via step meta name (honoring `renamedSteps`)
      let mapped: TermLike | undefined
      for (const s2 of v2.steps) {
        const s1 = v1ByMappedName.get(`${s2.kind}:${s2.name}`)
        if (!s1) continue
        const prefix2 = s2.kind === 'activity' ? `act_${s2.id}_` : s2.kind === 'sleep' ? `clk_${s2.id}_` : `def_${s2.id}_`
        const prefix1 = s1.kind === 'activity' ? `act_${s1.id}_` : s1.kind === 'sleep' ? `clk_${s1.id}_` : `def_${s1.id}_`
        if (key.startsWith(prefix2)) {
          const k1 = prefix1 + key.slice(prefix2.length)
          if (v1Vars.has(k1)) { mapped = env[k1]; break }
        }
        if (s2.kind === 'activity' && key === `comp_${s2.id}_ran` && v1Vars.has(`comp_${s1.id}_ran`)) {
          mapped = env[`comp_${s1.id}_ran`]
          break
        }
      }
      out[key] = mapped ?? lit(0)
    }
    if (opts.migrate) Object.assign(out, opts.migrate(env))
    return out
  }

  // Note: if v2 appends new steps after v1, an already-completed v1 execution stays `status == completed`
  // with `pc == v2.steps.length`, so `v2`'s pcInvariants for newly-appended steps shouldn't claim they ran
  // for legacy completed v1 executions. Filter v2 pcInvariants for steps appended after v1 when `v2 > v1`!
  const appendedIds = new Set(v2.steps.filter(s2 => !v1ByMappedName.has(`${s2.kind}:${s2.name}`)).map(s2 => s2.name))
  const v2Invs = v2.steps.length > v1.steps.length
    ? v2.pcInvariants.filter(l => ![...appendedIds].some(nm => l.name.includes(`"${nm}"`)))
    : [...v2.pcInvariants]

  const migration = proveMigration(v1.rule, v2.rule, {
    v1Laws: [...v1.pcInvariants, ...v1.laws, ...(opts.v1Laws ?? [])],
    v2Laws: [...v2Invs, ...v2.laws, ...(opts.v2Laws ?? [])],
    migrate: autoMigrate,
    prove: {search: false, ...opts.prove},
  })

  const diff = opts.compareFlag
    ? diffRules(v1.rule, v2.rule, {
      compare: opts.compareFlag,
      stateMap: autoMigrate,
      oldLaws: [...v1.pcInvariants, ...v1.laws],
      newLaws: [...v2Invs, ...v2.laws],
      ...(opts.prove ? {prove: opts.prove} : {}),
    })
    : undefined

  return {
    safe: journalCompatible && migration.proven && migration.checked,
    proven: migration.proven,
    checked: migration.checked,
    journalCompatible,
    journalIssues,
    migration,
    ...(diff ? {diff} : {}),
    ...(migration.proven && migration.checked ? {} : {reason: migration.why ?? 'live-state migration invariant check failed'}),
  }
}

// --- Differential runtime conformance against real Effect v4 (`effect/workflow`) & v3 (`@effect/workflow`) ----------

export type WorkflowRuntimeModules = {
  readonly effect: Mod
  readonly workflow: Mod
}

export type WorkflowScenario = {
  readonly name: string
  /** Optional crash injection right after the N-th activity execution completes (0-indexed). */
  readonly crashAfterStep?: number
  /** Per-activity outcome override (`true` = succeed, `false` = fail). Defaults to `true`. */
  readonly activityOutcomes?: Readonly<Record<string, boolean>>
  /** Per-activity guard override (`true` = allow, `false` = deny). Defaults to `true`. */
  readonly guardOutcomes?: Readonly<Record<string, boolean>>
  /** Per-deferred external resolution (`'succeed' | 'fail' | 'timeout'`). */
  readonly deferredOutcomes?: Readonly<Record<string, 'succeed' | 'fail' | 'timeout'>>
}

export type WorkflowConformanceResult = {
  readonly ok: boolean
  readonly version: 'v4' | 'v3'
  readonly scenariosChecked: number
  readonly stepsChecked: number
  readonly crashesReplayed: number
  readonly failure?: string
}

/**
 * Run a workflow model beside REAL Effect v4 (`effect/workflow`) or Effect v3 (`@effect/workflow`) execution!
 *
 * Uses a real `WorkflowEngine.makeUnsafe(...)` backed by a durable in-memory journal that faithfully executes
 * `Workflow.make`, `Activity.make`, `Workflow.withCompensation`, `DurableClock.sleep`, and `DurableDeferred.await`,
 * and supports real mid-workflow crash-and-replay cycles from the persisted journal.
 *
 * Compares:
 *   - Every activity's actual runtime execution count (`act_<name>_execs`),
 *   - Every compensation's actual runtime execution count & LIFO order (`comp_<name>_ran`),
 *   - Terminal status (`completed`, `compensated`, `failed`, `escalated`),
 *   - Resource conservation (`reserved`)
 * against the proven `gdp-wired` state machine!
 */
export async function workflowConforms(
  wf: WorkflowModel,
  runtime: WorkflowRuntimeModules,
  scenarios?: readonly WorkflowScenario[],
): Promise<WorkflowConformanceResult> {
  const {effect: E, workflow: W} = runtime
  const v4 = 'TxRef' in E
  const version: 'v4' | 'v3' = v4 ? 'v4' : 'v3'

  const defaultScenarios: WorkflowScenario[] = [
    {name: 'happy-path'},
    ...wf.steps.map((_, i) => ({name: `crash-after-step-${i}`, crashAfterStep: i})),
    ...wf.steps
      .filter(m => m.spec.kind === 'activity' && m.spec.canFail)
      .map(m => ({name: `fail-at-${m.name}`, activityOutcomes: {[m.name]: false}})),
    ...wf.steps
      .filter(m => m.spec.kind === 'activity' && m.spec.requiresGuard)
      .map(m => ({name: `guard-denied-${m.name}`, guardOutcomes: {[m.name]: false}})),
    ...wf.steps
      .filter(m => m.spec.kind === 'await')
      .flatMap(m => [
        {name: `deferred-fail-${m.name}`, deferredOutcomes: {[m.name]: 'fail' as const}},
        ...(m.spec.kind === 'await' && m.spec.timeoutMs !== undefined
          ? [{name: `deferred-timeout-${m.name}`, deferredOutcomes: {[m.name]: 'timeout' as const}}]
          : []),
      ]),
  ]

  const list = scenarios && scenarios.length > 0 ? scenarios : defaultScenarios
  const runMachine = interpret(wf.rule.machine)
  const ps = wf.rule.encodeParams({} as never)

  let scenariosChecked = 0
  let stepsChecked = 0
  let crashesReplayed = 0

  for (const sc of list) {
    // 1. Step the formal gdp-wired rule through this exact scenario
    const ruleInputs = new Set(wf.rule.machine.inputs)
    let st = runMachine.init(ps)
    const stepRule = (inp: Record<string, unknown>) => {
      const filtered = Object.fromEntries(Object.entries(inp).filter(([k]) => ruleInputs.has(k)))
      st = runMachine.step(ps, st, wf.rule.encodeInput(filtered as never))
      stepsChecked++
    }

    let crashedOnce = false
    for (let guardIter = 0; guardIter < wf.steps.length * 6 + 32; guardIter++) {
      const dec = wf.rule.decode(st) as Record<string, number>
      if (dec.status! >= WORKFLOW_STATUS.completed) break

      if (dec.status === WORKFLOW_STATUS.compensating) {
        stepRule({op: 'step', dt: 0, outcome: 1, target: 0, guard_ok: 1})
        continue
      }

      const pc = dec.pc!
      const m = wf.steps[pc]!

      if (sc.crashAfterStep !== undefined && !crashedOnce && pc === sc.crashAfterStep + 1) {
        stepRule({op: 'crash', dt: 0, outcome: 1, target: 0, guard_ok: 1})
        crashedOnce = true
        continue
      }

      if (m.spec.kind === 'activity') {
        const allowGuard = sc.guardOutcomes?.[m.name] !== false ? 1 : 0
        const succeed = sc.activityOutcomes?.[m.name] !== false ? 1 : 0
        stepRule({op: 'step', dt: 0, outcome: succeed, target: 0, guard_ok: allowGuard})
      } else if (m.spec.kind === 'sleep') {
        const done = dec[`clk_${m.id}_done`]!
        const sched = dec[`clk_${m.id}_sched`]!
        if (done === 0 && sched === 0) {
          stepRule({op: 'step', dt: 0, outcome: 1, target: 0, guard_ok: 1})
        } else if (done === 0 && dec.clock! < dec[`clk_${m.id}_wake`]!) {
          stepRule({op: 'tick', dt: dec[`clk_${m.id}_wake`]! - dec.clock!, outcome: 1, target: 0, guard_ok: 1})
        } else {
          stepRule({op: 'step', dt: 0, outcome: 1, target: 0, guard_ok: 1})
        }
      } else {
        const dState = dec[`def_${m.id}_state`]!
        const mode = sc.deferredOutcomes?.[m.name] ?? 'succeed'
        if (dState === 0 && mode === 'timeout' && m.spec.timeoutMs !== undefined) {
          const sched = dec[`def_${m.id}_sched`]!
          if (sched === 0) {
            stepRule({op: 'step', dt: 0, outcome: 1, target: 0, guard_ok: 1})
          } else if (dec.clock! < dec[`def_${m.id}_deadline`]!) {
            stepRule({op: 'tick', dt: dec[`def_${m.id}_deadline`]! - dec.clock!, outcome: 1, target: 0, guard_ok: 1})
          } else {
            stepRule({op: 'step', dt: 0, outcome: 1, target: 0, guard_ok: 1})
          }
        } else if (dState === 0) {
          stepRule({op: 'resolve', dt: 0, outcome: mode === 'fail' ? 2 : 1, target: m.index, guard_ok: 1})
        } else {
          stepRule({op: 'step', dt: 0, outcome: 1, target: 0, guard_ok: 1})
        }
      }
    }

    const expected = wf.rule.decode(st) as Record<string, number>

    // 2. Run the REAL Effect v4 or v3 workflow engine on the same scenario!
    const actExecs: Record<string, number> = {}
    const compExecs: Record<string, number> = {}
    const compOrder: string[] = []
    let realReserved = 0
    for (const m of wf.steps) {
      if (m.spec.kind === 'activity') {
        actExecs[m.name] = 0
        if (m.spec.compensation) compExecs[m.name] = 0
      }
    }

    // Durable journal shared across crash+replay invocations (models real WorkflowEngine persistence!)
    const activityJournal = new Map<string, Mod>()
    const deferredStore = new Map<string, Mod>()
    const clockDone = new Set<string>()
    let injectedCrashDone = false
    let realEscalated = false
    let completedStepsInRun = 0

    const makeWorkflowDef = () => {
      const payload = {runId: E.Schema.String}
      const idempotencyKey = (p: {runId: string}) => p.runId
      if (v4) {
        return W.Workflow.make(wf.name, {
          payload,
          idempotencyKey,
          success: E.Schema.String,
          error: E.Schema.String,
        })
      }
      return W.Workflow.make({
        name: wf.name,
        payload,
        idempotencyKey,
        success: E.Schema.String,
        error: E.Schema.String,
      })
    }

    const wfDef = makeWorkflowDef()

    // Build real WorkflowEngine via `WorkflowEngine.makeUnsafe` backed by the durable journal
    // so both v4 `effect/workflow` and v3 `@effect/workflow` execute their real `Activity.make`,
    // `Workflow.withCompensation`, `DurableClock`, and `DurableDeferred` code paths!
    const registered = new Map<string, (payload: object, executionId: string) => Mod>()
    const results = new Map<string, Mod>()

    const engineLayer = E.Layer.succeed(
      W.WorkflowEngine.WorkflowEngine,
      W.WorkflowEngine.makeUnsafe({
        register: (w: Mod, execute: (payload: object, executionId: string) => Mod) =>
          E.Effect.sync(() => {
            registered.set(v4 ? w._tag : w.name, execute)
          }),
        execute: (w: Mod, opts: {executionId: string, payload: object, discard: boolean}) =>
          E.Effect.gen(function* () {
            const key = v4 ? w._tag : w.name
            const handler = registered.get(key)!
            // Replay loop: simulates real durable engine re-running the workflow on suspension or crash!
            for (let attempt = 0; attempt < wf.steps.length * 4 + 16; attempt++) {
              completedStepsInRun = 0
              const scope = yield* E.Scope.make()
              const instance = W.WorkflowEngine.WorkflowInstance.initial(w, opts.executionId)
              instance.scope = scope
              const eff = W.Workflow.intoResult(handler(opts.payload, opts.executionId))
              const provided = v4
                ? E.Effect.provideService(eff, W.WorkflowEngine.WorkflowInstance, instance)
                : E.Effect.provideService(eff, W.WorkflowEngine.WorkflowInstance, instance)
              const res = yield* provided
              results.set(opts.executionId, res)
              if (res._tag === 'Complete') {
                return opts.discard ? undefined : res
              }
              // Suspended (crash, clock wakeup, or deferred resolution): loop replays from top using durable journal!
            }
            return opts.discard ? undefined : results.get(opts.executionId)
          }),
        poll: (_w: Mod, executionId: string) =>
          E.Effect.sync(() => (v4 ? E.Option.fromUndefinedOr(results.get(executionId)) : results.get(executionId))),
        interrupt: () => E.Effect.void,
        ...(v4 ? {interruptUnsafe: () => E.Effect.void} : {}),
        resume: () => E.Effect.void,
        activityExecute: (activity: Mod, _attempt: number) =>
          E.Effect.gen(function* () {
            const name: string = activity.name
            const stepMeta = wf.steps.find(m => m.spec.kind === 'activity' && m.name === name)
            const unmemoized = stepMeta?.spec.kind === 'activity' && stepMeta.spec.unmemoized
            if (!unmemoized && activityJournal.has(name)) {
              return new W.Workflow.Complete({exit: activityJournal.get(name)!})
            }
            // Give the activity its own child WorkflowInstance + scope so completing the activity
            // never closes the parent workflow's compensation scope!
            const parent = yield* W.WorkflowEngine.WorkflowInstance
            const child = W.WorkflowEngine.WorkflowInstance.initial(parent.workflow, parent.executionId)
            const res = yield* E.Effect.provideService(
              W.Workflow.intoResult(activity.executeEncoded),
              W.WorkflowEngine.WorkflowInstance,
              child,
            )
            if (res._tag === 'Complete' && !unmemoized) {
              activityJournal.set(name, res.exit)
            }
            return res
          }),
        deferredResult: (deferred: Mod) =>
          E.Effect.sync(() => {
            const hit = deferredStore.get(deferred.name)
            return v4 ? E.Option.fromUndefinedOr(hit) : hit
          }),
        deferredDone: (opts: {deferredName: string, exit: Mod}) =>
          E.Effect.sync(() => {
            if (!deferredStore.has(opts.deferredName)) {
              deferredStore.set(opts.deferredName, opts.exit)
            }
          }),
        scheduleClock: (_w: Mod, opts: {clock: Mod}) =>
          E.Effect.sync(() => {
            // Advance durable clock immediately and complete the clock's underlying deferred!
            const cname: string = opts.clock.name
            clockDone.add(cname)
            const dName: string = opts.clock.deferred.name
            if (!deferredStore.has(dName)) {
              deferredStore.set(dName, E.Exit.void)
            }
          }),
      }),
    )

    const workflowLayer = wfDef.toLayer(
      E.Effect.fnUntraced(function* () {
        for (let i = 0; i < wf.steps.length; i++) {
          const m = wf.steps[i]!

          // Inject a REAL mid-workflow crash & replay if requested!
          if (sc.crashAfterStep !== undefined && !injectedCrashDone && i === sc.crashAfterStep + 1) {
            injectedCrashDone = true
            crashesReplayed++
            const inst = yield* W.WorkflowEngine.WorkflowInstance
            return yield* W.Workflow.suspend(inst)
          }

          if (m.spec.kind === 'activity') {
            const spec = m.spec
            const allowGuard = sc.guardOutcomes?.[m.name] !== false
            if (spec.requiresGuard && !allowGuard) {
              return yield* E.Effect.fail(`guard_denied:${m.name}`)
            }
            const act = W.Activity.make({
              name: m.name,
              success: E.Schema.String,
              error: E.Schema.String,
              execute: E.Effect.gen(function* () {
                actExecs[m.name] = (actExecs[m.name] ?? 0) + 1
                const succeed = sc.activityOutcomes?.[m.name] !== false
                if (spec.canFail && !succeed) {
                  return yield* E.Effect.fail(`activity_failed:${m.name}`)
                }
                if (spec.resourceAmount) realReserved += spec.resourceAmount
                return `ok:${m.name}`
              }),
            })

            if (spec.compensation) {
              yield* wfDef.withCompensation(act, () =>
                E.Effect.sync(() => {
                  compExecs[m.name] = (compExecs[m.name] ?? 0) + 1
                  compOrder.push(m.name)
                  if (spec.resourceAmount) realReserved -= spec.resourceAmount
                }),
              )
            } else {
              yield* act
            }
          } else if (m.spec.kind === 'sleep') {
            yield* W.DurableClock.sleep({
              name: m.name,
              duration: E.Duration.millis(m.spec.durationMs),
              inMemoryThreshold: E.Duration.zero,
            })
          } else {
            const dSpec = m.spec
            const def = W.DurableDeferred.make(m.name, {
              success: E.Schema.String,
              error: E.Schema.String,
            })
            const mode = sc.deferredOutcomes?.[m.name] ?? 'succeed'
            if (mode === 'timeout' && dSpec.timeoutMs !== undefined) {
              // Simulate durable clock timeout winning the race before deferred resolves
              yield* W.DurableClock.sleep({
                name: `${m.name}$timeout`,
                duration: E.Duration.millis(dSpec.timeoutMs),
                inMemoryThreshold: E.Duration.zero,
              })
              const onTimeout = dSpec.onTimeout ?? 'escalate'
              if (onTimeout === 'escalate') {
                realEscalated = true
                return 'escalated'
              }
              return yield* E.Effect.fail(`timeout:${m.name}`)
            }
            // Pre-deliver or deliver on first suspension!
            if (!deferredStore.has(def.name)) {
              const tok = yield* W.DurableDeferred.token(def)
              if (mode === 'fail') {
                yield* W.DurableDeferred.fail(def, {token: tok, error: `deferred_failed:${m.name}`})
              } else {
                yield* W.DurableDeferred.succeed(def, {token: tok, value: `resolved:${m.name}`})
              }
            }
            yield* W.DurableDeferred.await(def)
          }
          completedStepsInRun++
        }
        return 'done'
      }),
    )

    const program = wfDef.execute({runId: `${sc.name}`}).pipe(
      E.Effect.exit,
      E.Effect.provide(E.Layer.provideMerge(workflowLayer, engineLayer)),
    )

    const exit = await E.Effect.runPromise(program)
    void completedStepsInRun

    // 3. Compare REAL Effect workflow outcome, activity exec counts, compensation counts & LIFO order against the rule!
    for (const m of wf.steps) {
      if (m.spec.kind !== 'activity') continue
      const wantExecs = expected[`act_${m.id}_execs`]!
      const gotExecs = actExecs[m.name]!
      if (wantExecs !== gotExecs) {
        return {
          ok: false,
          version,
          scenariosChecked,
          stepsChecked,
          crashesReplayed,
          failure: `[${version}/${sc.name}] activity "${m.name}" executed ${gotExecs} time(s) on Effect, rule expected ${wantExecs}`,
        }
      }
      if (m.spec.compensation) {
        const wantComp = expected[`comp_${m.id}_ran`]!
        const gotComp = compExecs[m.name]!
        if (wantComp !== gotComp) {
          return {
            ok: false,
            version,
            scenariosChecked,
            stepsChecked,
            crashesReplayed,
            failure: `[${version}/${sc.name}] compensation "${m.name}" ran ${gotComp} time(s) on Effect, rule expected ${wantComp}`,
          }
        }
      }
    }

    // Verify strict LIFO compensation order
    const compIndices = compOrder.map(nm => wf.steps.findIndex(m => m.spec.kind === 'activity' && m.name === nm))
    for (let k = 1; k < compIndices.length; k++) {
      if (compIndices[k]! >= compIndices[k - 1]!) {
        return {
          ok: false,
          version,
          scenariosChecked,
          stepsChecked,
          crashesReplayed,
          failure: `[${version}/${sc.name}] compensations ran out of LIFO order: ${compOrder.join(' -> ')}`,
        }
      }
    }

    const gotSuccess = E.Exit.isSuccess(exit) as boolean
    const wantStatus = expected.status!
    const gotStatus = realEscalated
      ? WORKFLOW_STATUS.escalated
      : gotSuccess
        ? WORKFLOW_STATUS.completed
        : compOrder.length > 0
          ? WORKFLOW_STATUS.compensated
          : WORKFLOW_STATUS.failed

    if (gotStatus !== wantStatus) {
      return {
        ok: false,
        version,
        scenariosChecked,
        stepsChecked,
        crashesReplayed,
        failure: `[${version}/${sc.name}] terminal status on Effect was ${gotStatus}, rule expected ${wantStatus}`,
      }
    }

    if ('reserved' in expected && realReserved !== expected.reserved) {
      return {
        ok: false,
        version,
        scenariosChecked,
        stepsChecked,
        crashesReplayed,
        failure: `[${version}/${sc.name}] net reserved resource on Effect was ${realReserved}, rule expected ${expected.reserved}`,
      }
    }

    scenariosChecked++
  }

  return {ok: true, version, scenariosChecked, stepsChecked, crashesReplayed}
}

// --- Extracting formal `WorkflowModel` directly from real Effect v4 / v3 TypeScript source --------------------------

export type ExtractWorkflowOptions = WorkflowDeterminismOptions & {
  /** Select a specific workflow by name when a file defines several. */
  readonly workflow?: string
  /** File name when passing raw TypeScript source code as a string. */
  readonly file?: string
  /** Require static determinism audit to be clean before building the formal model (default: `true`). */
  readonly requireDeterministic?: boolean
  /** Mark specific activity names as irreversible or guarded in the extracted formal model. */
  readonly irreversible?: readonly string[]
  readonly guarded?: readonly string[]
  /** Attach per-deferred DurableClock timeout metadata if the workflow races deferreds against timers. */
  readonly deferredTimeouts?: Readonly<Record<string, {readonly timeoutMs: number, readonly onTimeout?: 'escalate' | 'fail' | 'compensate'}>>
  /** Attach resource amounts reserved/released by compensatable activities (for saga conservation laws). */
  readonly resourceAmounts?: Readonly<Record<string, number>>
}

export type ExtractedWorkflow = {
  readonly ok: boolean
  readonly workflow?: WorkflowModel
  readonly summary?: WorkflowAuditSummary
  readonly audit: WorkflowDeterminismReport
  readonly refusals: readonly {readonly where: string, readonly what: string}[]
}

function astStepToSpec(step: WorkflowStepAst, opts: ExtractWorkflowOptions): WorkflowStepSpec {
  if (step.kind === 'activity') {
    const irreversible = opts.irreversible?.includes(step.name) ?? false
    const requiresGuard = opts.guarded?.includes(step.name) ?? false
    const resourceAmount = opts.resourceAmounts?.[step.name]
    return {
      kind: 'activity',
      name: step.name,
      ...(step.canFail ? {canFail: true} : {}),
      ...(step.hasCompensation ? {compensation: true} : {}),
      ...(irreversible ? {irreversible: true} : {}),
      ...(requiresGuard ? {requiresGuard: true} : {}),
      ...(resourceAmount !== undefined ? {resourceAmount} : {}),
    }
  }
  if (step.kind === 'sleep') {
    return {
      kind: 'sleep',
      name: step.name,
      durationMs: step.durationMs && step.durationMs >= 1 ? Math.round(step.durationMs) : 1000,
    }
  }
  const timeout = opts.deferredTimeouts?.[step.name]
  return {
    kind: 'await',
    name: step.name,
    ...(timeout ? {timeoutMs: timeout.timeoutMs, ...(timeout.onTimeout ? {onTimeout: timeout.onTimeout} : {})} : {}),
  }
}

/**
 * Extract a formal `WorkflowModel` directly from real Effect v4 (`effect/workflow`) or Effect v3 (`@effect/workflow`)
 * TypeScript source code or files, running `auditWorkflowDeterminism` first and failing closed on replay-determinism
 * violations unless `requireDeterministic: false`.
 */
export function extractWorkflow(source: string | TsFilesInput, opts: ExtractWorkflowOptions = {}): ExtractedWorkflow {
  const audit = typeof source === 'string'
    ? auditWorkflowSourceDeterminism(source, {...opts, ...(opts.file ? {file: opts.file} : {})})
    : auditWorkflowDeterminism(source, opts)

  const candidates = opts.workflow
    ? audit.workflows.filter(w => w.workflow === opts.workflow)
    : audit.workflows

  if (candidates.length === 0) {
    return {
      ok: false,
      audit,
      refusals: [{where: opts.file ?? 'input.ts', what: opts.workflow ? `no workflow named "${opts.workflow}" found` : 'no Workflow.make + handler registration found'}],
    }
  }
  if (candidates.length > 1) {
    return {
      ok: false,
      audit,
      refusals: [{where: candidates[0]!.file, what: `several workflows found (${candidates.map(w => w.workflow).join(', ')}): pass { workflow: '<name>' }`}],
    }
  }

  const summary = candidates[0]!
  const refusals: {where: string, what: string}[] = []

  if (opts.requireDeterministic !== false && summary.violations.length > 0) {
    for (const v of summary.violations) {
      refusals.push({where: `${v.location.file}:${v.location.line}:${v.location.column}`, what: `${v.kind}: ${v.message}`})
    }
    return {ok: false, summary, audit, refusals}
  }

  if (summary.steps.length === 0) {
    return {
      ok: false,
      summary,
      audit,
      refusals: [{where: `${summary.file}:${summary.line}`, what: `workflow "${summary.workflow}" contains no durable Activity, DurableClock, or DurableDeferred steps`}],
    }
  }

  const dynamicSteps = summary.steps.filter(s => s.dynamicName)
  if (dynamicSteps.length > 0) {
    return {
      ok: false,
      summary,
      audit,
      refusals: dynamicSteps.map(s => ({
        where: `${s.location.file}:${s.location.line}`,
        what: `step "${s.name}" has a dynamic name (static step names are required to lift a workflow into a formal rule)`,
      })),
    }
  }

  try {
    const wf = workflowRule({
      name: summary.workflow,
      steps: summary.steps.map(s => astStepToSpec(s, opts)),
    })
    return {ok: true, workflow: wf, summary, audit, refusals: []}
  } catch (err) {
    return {
      ok: false,
      summary,
      audit,
      refusals: [{where: `${summary.file}:${summary.line}`, what: err instanceof Error ? err.message : String(err)}],
    }
  }
}
