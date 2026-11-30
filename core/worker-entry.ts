// Default Web Worker bootstrap for `gdp-wired` (bundled to `dist/browser/gdp-wired-worker.js`).
// For composing `everystate` WASM inside the same worker, import `{attachWorker}` from `gdp-wired/worker` (or
// `gdp-wired/browser`) in your own worker module and pass `{everystateCheck: check, everystateConform: conform}`.
import {attachWorker} from './worker.ts'

attachWorker()
