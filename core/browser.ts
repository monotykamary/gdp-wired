// Pure zero-dependency Browser & Web Worker entrypoint for `gdp-wired` (`gdp-wired/browser`).
//
// Exports the full pure TypeScript core — DSL builders, statecharts, machine interpreter/compiler, composition,
// distributed system combinators, automatic prover, invariant/liveness/nontermination inference, interchange checker,
// TLA+ / Everystate integration, and the async Web Worker client/handler — with zero `node:*` imports, zero unguarded
// `process` access, and zero runtime dependencies. Composes client-side with `everystate` WASM.
export * from './dsl.ts'
export {chart, Chart, type StateNode, type Transition} from './chart.ts'
export {
  type C, type E, type Fn, type Law, type Machine, type MapUpdate, type Request, type State,
  compileJs, evalC, evalE, interpret,
} from './machine.ts'
export {agree, count, ever, ghost, interleave, product, refinement, refinementSides, side, steps, total} from './compose.ts'
export {asRule, clocked, contend, delivery, expiry, expires, inEnv, isolation, lift, system, time} from './system.ts'
export {type Found as InferredLaw, type Inferred, type InferOptions, inferLaws} from './infer.ts'
export {type Counted, searchCounted} from './counts.ts'
export {type Fairness, type Ring, type RingVerdict, findRing, leadsByTerms, refutedBy} from './live.ts'
export {type NeverEndsOptions, type NeverEndsVerdict, findNeverEnds} from './nonterm.ts'
export {type BmcOptions, type BoundedRun, bmcFits, findBoundedRun} from './bmc.ts'
export {proveKInduction} from './kind.ts'
export {
  type CheckWithEverystateOptions,
  type CheckWithEverystateResult,
  type CheckWithTlaTsOptions,
  type TlaTsCheckOptions,
  type ConformSpec,
  type ConformWithEverystateOptions,
  type ConformWithEverystateResult,
  type DomainBound,
  type EverystateCheckFn,
  type EverystateCheckInput,
  type EverystateCheckOutput,
  type EverystateCheckResult,
  type EverystateConformFn,
  type EverystateConformInput,
  type EverystateConformResult,
  type EverystateHook,
  type EverystateHookOptions,
  type EverystateLasso,
  type EverystateObservation,
  type EverystateReplayResult,
  type EverystateSimulateOptions,
  type EverystateTraceStep,
  type FalsifiedRun,
  type FalsifyWithEverystateResult,
  type SampleStatesOptions,
  type SeededLasso,
  type SeededLoopLasso,
  type TlaEmission,
  type TlaFairness,
  type TlaTarget,
  type ToTlaOptions,
  type TraceOptions,
  type TraceRecorder,
  type TraceRecorderOptions,
  type VetCandidatesResult,
  checkWithEverystate,
  checkWithTlaTs,
  conformLogWithEverystate,
  conformWithEverystate,
  createTraceRecorder,
  encodePartialObservation,
  falsifyMachineWithEverystate,
  falsifyWithEverystate,
  findLassoWithEverystate,
  findLoopLassoWithEverystate,
  replayEverystateTrace,
  sampleStatesWithEverystate,
  toTla,
  traceToJsonl,
  traceToObservations,
  vetCandidatesWithEverystate,
} from './tla.ts'
export {
  type AsyncCallTarget,
  type GdpWorkerClient,
  type GdpWorkerPayload,
  type GdpWorkerRequest,
  type GdpWorkerResponse,
  type GdpWorkerRuntime,
  type WorkerCheckOptions,
  type WorkerCheckWithEverystateResult,
  type WorkerConformOptions,
  type WorkerConformWithEverystateResult,
  type WorkerEverystateOptions,
  type WorkerFalsifyWithEverystateResult,
  type WorkerInferOptions,
  type WorkerLeadsToOptions,
  type WorkerLike,
  type WorkerMessageEventLike,
  type WorkerNeverEndsOptions,
  type WorkerPortLike,
  type WorkerProveOptions,
  type WorkerTlaEmission,
  attachWorker,
  checkDocumentAsync,
  checkWithEverystateAsync,
  conformWithEverystateAsync,
  createAsyncProver,
  createWorkerClient,
  falsifyWithEverystateAsync,
  handleWorkerRequest,
  inferLawsAsync,
  proveLeadsToAsync,
  proveMachineAsync,
  proveNeverEndsAsync,
  proveStepsAsync,
} from './worker.ts'
export {check, checkCountedLaws, checkLaws, checkRecur, checkStepLaws} from '../kernel/kernel.ts'
export {proveLaws, proveLiveness, proveStepLaws} from '../kernel/prove.ts'
export {
  type Certificate as InterchangeCertificate,
  type Claim as InterchangeClaim,
  type Document as InterchangeDocument,
  type Report as InterchangeReport,
  checkCertificate,
  checkDocument,
  fromInterchange,
  goalsOf,
  toInterchange,
} from '../interchange/check.ts'
