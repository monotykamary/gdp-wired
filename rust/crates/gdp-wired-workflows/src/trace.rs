//! Offline JSONL trace conformance checker (`conform_trace`) matching `core/trace.ts`.
//!
//! Parses a JSONL execution trace, replays every step through `gdp_wired_ir::{init_state, allowed,
//! step_state}`, checks every `Law` at the initial state and every subsequent state, and verifies
//! any logged state (or flag) observations against the reference semantics.

use gdp_wired_ir::{Env, Law, Machine, Request, SAFE_MAX, State, allowed, eval_law, init_state, step_state};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TraceFailureKind {
    Parse,
    Params,
    Init,
    Input,
    Disallowed,
    Mismatch,
    Law,
    Eval,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceFailure {
    pub step: usize,
    pub line: Option<usize>,
    pub kind: TraceFailureKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub field: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub law: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actual: Option<String>,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceConformanceReport {
    pub ok: bool,
    pub steps: usize,
    pub params: Env,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub final_state: Option<State>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failure: Option<TraceFailure>,
}

fn parse_u64_nat(v: &serde_json::Value, ctx: &str) -> Result<u64, String> {
    let n = v
        .as_u64()
        .ok_or_else(|| format!("{ctx}: expected non-negative integer, got {v}"))?;
    if n > SAFE_MAX as u64 {
        return Err(format!("{ctx}: value {n} exceeds SAFE_MAX"));
    }
    Ok(n)
}

fn parse_env_obj(obj: &serde_json::Map<String, serde_json::Value>, ctx: &str) -> Result<Env, String> {
    let mut env = Env::new();
    for (k, v) in obj {
        env.insert(k.clone(), parse_u64_nat(v, &format!("{ctx}.{k}"))?);
    }
    Ok(env)
}

fn parse_u64_map(
    obj: &serde_json::Map<String, serde_json::Value>,
    ctx: &str,
) -> Result<BTreeMap<u64, u64>, String> {
    let mut out = BTreeMap::new();
    for (k_str, v) in obj {
        let k = k_str
            .parse::<u64>()
            .map_err(|_| format!("{ctx}: map key `{k_str}` is not a valid u64"))?;
        if k > SAFE_MAX as u64 {
            return Err(format!("{ctx}: map key {k} exceeds SAFE_MAX"));
        }
        let val = parse_u64_nat(v, &format!("{ctx}[{k}]"))?;
        out.insert(k, val);
    }
    Ok(out)
}

fn parse_request(m: &Machine, val: &serde_json::Value) -> Result<Request, String> {
    let obj = val
        .as_object()
        .ok_or_else(|| "input/request must be a JSON object".to_string())?;

    let is_structured_request = obj.get("scalars").is_some_and(|v| v.is_object())
        && !m.inputs.iter().any(|x| x == "scalars")
        && obj.keys().all(|k| k == "scalars" || k == "maps");

    if is_structured_request {
        let mut req = Request::default();
        if let Some(sc) = obj.get("scalars").and_then(|v| v.as_object()) {
            req.scalars = parse_env_obj(sc, "input.scalars")?;
        }
        if let Some(ms) = obj.get("maps") {
            let ms_obj = ms
                .as_object()
                .ok_or_else(|| "input.maps must be a JSON object".to_string())?;
            for (mname, mval) in ms_obj {
                let inner = mval
                    .as_object()
                    .ok_or_else(|| format!("input.maps.{mname} must be a JSON object"))?;
                req.maps
                    .insert(mname.clone(), parse_u64_map(inner, &format!("input.maps.{mname}"))?);
            }
        }
        return Ok(req);
    }

    // Flat format: `{"c": 3}` (plus optional map inputs `{"q1": {"0": 1}}`)
    let mut req = Request::default();
    for (k, v) in obj {
        if let Some(inner) = v.as_object() {
            req.maps
                .insert(k.clone(), parse_u64_map(inner, &format!("input.{k}"))?);
        } else {
            req.scalars
                .insert(k.clone(), parse_u64_nat(v, &format!("input.{k}"))?);
        }
    }
    Ok(req)
}

struct StateMismatch {
    field: String,
    expected: String,
    actual: String,
    message: String,
}

fn compare_map_entries(
    mname: &str,
    actual_cells: Option<&BTreeMap<u64, u64>>,
    actual_default: u64,
    expected_obj: &serde_json::Map<String, serde_json::Value>,
) -> Result<(), StateMismatch> {
    let exp_cells = parse_u64_map(expected_obj, mname).map_err(|msg| StateMismatch {
        field: mname.to_string(),
        expected: format!("{expected_obj:?}"),
        actual: format!("{actual_cells:?}"),
        message: msg,
    })?;
    for (&k, &exp_v) in &exp_cells {
        let act_v = actual_cells
            .and_then(|c| c.get(&k).copied())
            .unwrap_or(actual_default);
        if act_v != exp_v {
            return Err(StateMismatch {
                field: format!("{mname}[{k}]"),
                expected: exp_v.to_string(),
                actual: act_v.to_string(),
                message: format!("map `{mname}[{k}]`: expected {exp_v}, got {act_v}"),
            });
        }
    }
    if let Some(cells) = actual_cells {
        for (&k, &act_v) in cells {
            let exp_v = exp_cells.get(&k).copied().unwrap_or(actual_default);
            if act_v != exp_v {
                return Err(StateMismatch {
                    field: format!("{mname}[{k}]"),
                    expected: exp_v.to_string(),
                    actual: act_v.to_string(),
                    message: format!("map `{mname}[{k}]`: expected {exp_v}, got {act_v}"),
                });
            }
        }
    }
    Ok(())
}

fn compare_state(actual: &State, expected_val: &serde_json::Value) -> Result<(), StateMismatch> {
    let obj = expected_val.as_object().ok_or_else(|| StateMismatch {
        field: "state".to_string(),
        expected: expected_val.to_string(),
        actual: format!("{actual:?}"),
        message: "logged state must be a JSON object".to_string(),
    })?;

    let is_structured_state = obj.get("scalars").is_some_and(|v| v.is_object())
        && !actual.scalars.contains_key("scalars")
        && obj
            .keys()
            .all(|k| matches!(k.as_str(), "scalars" | "maps" | "defaults" | "history" | "last"));

    if is_structured_state {
        if let Some(sc) = obj.get("scalars").and_then(|v| v.as_object()) {
            for (k, v) in sc {
                let exp = parse_u64_nat(v, &format!("state.scalars.{k}")).map_err(|msg| {
                    StateMismatch {
                        field: k.clone(),
                        expected: v.to_string(),
                        actual: format!("{:?}", actual.scalars.get(k)),
                        message: msg,
                    }
                })?;
                match actual.scalars.get(k) {
                    Some(&act) if act == exp => {}
                    other => {
                        let act_str = other
                            .map(|x| x.to_string())
                            .unwrap_or_else(|| "missing".to_string());
                        return Err(StateMismatch {
                            field: k.clone(),
                            expected: exp.to_string(),
                            actual: act_str.clone(),
                            message: format!("scalar `{k}`: expected {exp}, got {act_str}"),
                        });
                    }
                }
            }
        }
        if let Some(defs) = obj.get("defaults").and_then(|v| v.as_object()) {
            for (mname, v) in defs {
                let exp = parse_u64_nat(v, &format!("state.defaults.{mname}")).map_err(|msg| {
                    StateMismatch {
                        field: format!("defaults.{mname}"),
                        expected: v.to_string(),
                        actual: format!("{:?}", actual.defaults.get(mname)),
                        message: msg,
                    }
                })?;
                let act = actual.defaults.get(mname).copied().unwrap_or(0);
                if act != exp {
                    return Err(StateMismatch {
                        field: format!("defaults.{mname}"),
                        expected: exp.to_string(),
                        actual: act.to_string(),
                        message: format!("map default `{mname}`: expected {exp}, got {act}"),
                    });
                }
            }
        }
        if let Some(ms) = obj.get("maps").and_then(|v| v.as_object()) {
            for (mname, mval) in ms {
                let exp_map = mval.as_object().ok_or_else(|| StateMismatch {
                    field: mname.clone(),
                    expected: mval.to_string(),
                    actual: format!("{:?}", actual.maps.get(mname)),
                    message: format!("logged map `{mname}` must be a JSON object"),
                })?;
                let def = actual.defaults.get(mname).copied().unwrap_or(0);
                compare_map_entries(mname, actual.maps.get(mname), def, exp_map)?;
            }
        }
        return Ok(());
    }

    // Flat state format: `{"s": 4, "used": {"42": 1}}`
    for (k, v) in obj {
        if let Some(exp_map) = v.as_object() {
            if !actual.maps.contains_key(k) {
                return Err(StateMismatch {
                    field: k.clone(),
                    expected: v.to_string(),
                    actual: "missing".to_string(),
                    message: format!("unknown map field `{k}` in logged state"),
                });
            }
            let def = actual.defaults.get(k).copied().unwrap_or(0);
            compare_map_entries(k, actual.maps.get(k), def, exp_map)?;
        } else {
            let exp = parse_u64_nat(v, &format!("state.{k}")).map_err(|msg| StateMismatch {
                field: k.clone(),
                expected: v.to_string(),
                actual: format!("{:?}", actual.scalars.get(k)),
                message: msg,
            })?;
            match actual.scalars.get(k) {
                Some(&act) if act == exp => {}
                other => {
                    let act_str = other
                        .map(|x| x.to_string())
                        .unwrap_or_else(|| "missing".to_string());
                    return Err(StateMismatch {
                        field: k.clone(),
                        expected: exp.to_string(),
                        actual: act_str.clone(),
                        message: format!("field `{k}`: expected {exp}, got {act_str}"),
                    });
                }
            }
        }
    }
    Ok(())
}

fn compare_flags(
    flags_env: &Env,
    expected_val: &serde_json::Value,
) -> Result<(), StateMismatch> {
    let obj = expected_val.as_object().ok_or_else(|| StateMismatch {
        field: "flags".to_string(),
        expected: expected_val.to_string(),
        actual: String::new(),
        message: "logged flags must be a JSON object".to_string(),
    })?;
    for (fname, v) in obj {
        let exp = v.as_bool().ok_or_else(|| StateMismatch {
            field: format!("flags.{fname}"),
            expected: v.to_string(),
            actual: String::new(),
            message: format!("logged flag `{fname}` must be a boolean"),
        })?;
        let key = format!("?{fname}");
        match flags_env.get(&key) {
            Some(&act_num) => {
                let act = act_num != 0;
                if act != exp {
                    return Err(StateMismatch {
                        field: format!("flags.{fname}"),
                        expected: exp.to_string(),
                        actual: act.to_string(),
                        message: format!("flag `{fname}`: expected {exp}, got {act}"),
                    });
                }
            }
            None => {
                return Err(StateMismatch {
                    field: format!("flags.{fname}"),
                    expected: exp.to_string(),
                    actual: "missing".to_string(),
                    message: format!("unknown flag `{fname}` in logged trace"),
                });
            }
        }
    }
    Ok(())
}

fn is_header_object(obj: &serde_json::Map<String, serde_json::Value>) -> bool {
    (obj.contains_key("params") || obj.contains_key("init"))
        && !obj.contains_key("input")
        && !obj.contains_key("request")
}

/// Replay a JSONL execution trace against `m`, checking `allowed`, every `Law` at every state,
/// and any logged state/flag observations.
pub fn conform_trace(
    m: &Machine,
    params: &Env,
    jsonl: &str,
    laws: &[Law],
) -> TraceConformanceReport {
    let mut header_params = Env::new();
    let mut header_init: Option<serde_json::Value> = None;
    let mut header_line: Option<usize> = None;
    let mut step_lines: Vec<(usize, serde_json::Map<String, serde_json::Value>)> = Vec::new();
    let mut seen_any = false;

    for (idx, raw_line) in jsonl.lines().enumerate() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let line_no = idx + 1;
        let parsed: serde_json::Value = match serde_json::from_str(trimmed) {
            Ok(v) => v,
            Err(e) => {
                return TraceConformanceReport {
                    ok: false,
                    steps: 0,
                    params: params.clone(),
                    final_state: None,
                    failure: Some(TraceFailure {
                        step: 0,
                        line: Some(line_no),
                        kind: TraceFailureKind::Parse,
                        field: None,
                        law: None,
                        expected: None,
                        actual: None,
                        message: format!("line {line_no}: invalid JSON ({e})"),
                    }),
                };
            }
        };
        let Some(obj) = parsed.as_object() else {
            return TraceConformanceReport {
                ok: false,
                steps: 0,
                params: params.clone(),
                final_state: None,
                failure: Some(TraceFailure {
                    step: 0,
                    line: Some(line_no),
                    kind: TraceFailureKind::Parse,
                    field: None,
                    law: None,
                    expected: None,
                    actual: None,
                    message: format!("line {line_no}: expected a JSON object"),
                }),
            };
        };

        if !seen_any && is_header_object(obj) {
            seen_any = true;
            header_line = Some(line_no);
            if let Some(pv) = obj.get("params") {
                let Some(po) = pv.as_object() else {
                    return TraceConformanceReport {
                        ok: false,
                        steps: 0,
                        params: params.clone(),
                        final_state: None,
                        failure: Some(TraceFailure {
                            step: 0,
                            line: Some(line_no),
                            kind: TraceFailureKind::Parse,
                            field: Some("params".into()),
                            law: None,
                            expected: None,
                            actual: None,
                            message: format!("line {line_no}: header `params` must be an object"),
                        }),
                    };
                };
                match parse_env_obj(po, "header.params") {
                    Ok(env) => header_params = env,
                    Err(msg) => {
                        return TraceConformanceReport {
                            ok: false,
                            steps: 0,
                            params: params.clone(),
                            final_state: None,
                            failure: Some(TraceFailure {
                                step: 0,
                                line: Some(line_no),
                                kind: TraceFailureKind::Params,
                                field: Some("params".into()),
                                law: None,
                                expected: None,
                                actual: None,
                                message: format!("line {line_no}: {msg}"),
                            }),
                        };
                    }
                }
            }
            if let Some(iv) = obj.get("init") {
                header_init = Some(iv.clone());
            }
            continue;
        }
        seen_any = true;

        if is_header_object(obj) {
            return TraceConformanceReport {
                ok: false,
                steps: 0,
                params: params.clone(),
                final_state: None,
                failure: Some(TraceFailure {
                    step: 0,
                    line: Some(line_no),
                    kind: TraceFailureKind::Parse,
                    field: None,
                    law: None,
                    expected: None,
                    actual: None,
                    message: format!(
                        "line {line_no}: params/init header is only allowed on the first non-empty line"
                    ),
                }),
            };
        }

        if obj.contains_key("input") && obj.contains_key("request") {
            return TraceConformanceReport {
                ok: false,
                steps: 0,
                params: params.clone(),
                final_state: None,
                failure: Some(TraceFailure {
                    step: 0,
                    line: Some(line_no),
                    kind: TraceFailureKind::Parse,
                    field: None,
                    law: None,
                    expected: None,
                    actual: None,
                    message: format!("line {line_no}: give either `input` or `request`, not both"),
                }),
            };
        }
        if !obj.contains_key("input") && !obj.contains_key("request") {
            return TraceConformanceReport {
                ok: false,
                steps: 0,
                params: params.clone(),
                final_state: None,
                failure: Some(TraceFailure {
                    step: 0,
                    line: Some(line_no),
                    kind: TraceFailureKind::Parse,
                    field: None,
                    law: None,
                    expected: None,
                    actual: None,
                    message: format!("line {line_no}: step record must contain `input` or `request`"),
                }),
            };
        }
        step_lines.push((line_no, obj.clone()));
    }

    // Merge header params with caller-supplied params (caller params take precedence).
    let mut effective_params = header_params;
    for (k, &v) in params {
        effective_params.insert(k.clone(), v);
    }

    let mut st = match init_state(m, &effective_params) {
        Ok(s) => s,
        Err(e) => {
            return TraceConformanceReport {
                ok: false,
                steps: 0,
                params: effective_params,
                final_state: None,
                failure: Some(TraceFailure {
                    step: 0,
                    line: header_line,
                    kind: TraceFailureKind::Params,
                    field: None,
                    law: None,
                    expected: None,
                    actual: None,
                    message: format!("initial state failed: {e}"),
                }),
            };
        }
    };

    // Check every law at the initial state.
    for law in laws {
        match eval_law(law, &effective_params, &st, m) {
            Ok(true) => {}
            Ok(false) => {
                return TraceConformanceReport {
                    ok: false,
                    steps: 0,
                    params: effective_params,
                    final_state: Some(st),
                    failure: Some(TraceFailure {
                        step: 0,
                        line: header_line,
                        kind: TraceFailureKind::Law,
                        field: None,
                        law: Some(law.name.clone()),
                        expected: Some("true".into()),
                        actual: Some("false".into()),
                        message: format!("initial state violates law `{}`", law.name),
                    }),
                };
            }
            Err(e) => {
                return TraceConformanceReport {
                    ok: false,
                    steps: 0,
                    params: effective_params,
                    final_state: Some(st),
                    failure: Some(TraceFailure {
                        step: 0,
                        line: header_line,
                        kind: TraceFailureKind::Eval,
                        field: None,
                        law: Some(law.name.clone()),
                        expected: None,
                        actual: None,
                        message: format!("error evaluating law `{}` at init: {e}", law.name),
                    }),
                };
            }
        }
    }

    // Compare logged initial state if present.
    if let Some(ref exp_init) = header_init {
        if let Err(mm) = compare_state(&st, exp_init) {
            return TraceConformanceReport {
                ok: false,
                steps: 0,
                params: effective_params,
                final_state: Some(st),
                failure: Some(TraceFailure {
                    step: 0,
                    line: header_line,
                    kind: TraceFailureKind::Init,
                    field: Some(mm.field),
                    law: None,
                    expected: Some(mm.expected),
                    actual: Some(mm.actual),
                    message: format!("initial state mismatch: {}", mm.message),
                }),
            };
        }
    }

    // Replay every step.
    for (idx, (line_no, obj)) in step_lines.iter().enumerate() {
        let step_num = idx + 1;
        let inp_val = obj.get("input").or_else(|| obj.get("request")).unwrap();
        let req = match parse_request(m, inp_val) {
            Ok(r) => r,
            Err(msg) => {
                return TraceConformanceReport {
                    ok: false,
                    steps: idx,
                    params: effective_params,
                    final_state: Some(st),
                    failure: Some(TraceFailure {
                        step: step_num,
                        line: Some(*line_no),
                        kind: TraceFailureKind::Input,
                        field: None,
                        law: None,
                        expected: None,
                        actual: None,
                        message: format!("step {step_num} (line {line_no}): {msg}"),
                    }),
                };
            }
        };

        match allowed(m, &effective_params, &st, &req) {
            Ok(true) => {}
            Ok(false) => {
                return TraceConformanceReport {
                    ok: false,
                    steps: idx,
                    params: effective_params,
                    final_state: Some(st),
                    failure: Some(TraceFailure {
                        step: step_num,
                        line: Some(*line_no),
                        kind: TraceFailureKind::Disallowed,
                        field: None,
                        law: None,
                        expected: Some("allowed".into()),
                        actual: Some("disallowed".into()),
                        message: format!(
                            "step {step_num} (line {line_no}): request disallowed by machine assumptions"
                        ),
                    }),
                };
            }
            Err(e) => {
                return TraceConformanceReport {
                    ok: false,
                    steps: idx,
                    params: effective_params,
                    final_state: Some(st),
                    failure: Some(TraceFailure {
                        step: step_num,
                        line: Some(*line_no),
                        kind: TraceFailureKind::Eval,
                        field: None,
                        law: None,
                        expected: None,
                        actual: None,
                        message: format!(
                            "step {step_num} (line {line_no}): error checking allowed: {e}"
                        ),
                    }),
                };
            }
        }

        let (next_st, flags_env) = match step_state(m, &effective_params, &st, &req) {
            Ok(res) => res,
            Err(e) => {
                return TraceConformanceReport {
                    ok: false,
                    steps: idx,
                    params: effective_params,
                    final_state: Some(st),
                    failure: Some(TraceFailure {
                        step: step_num,
                        line: Some(*line_no),
                        kind: TraceFailureKind::Eval,
                        field: None,
                        law: None,
                        expected: None,
                        actual: None,
                        message: format!("step {step_num} (line {line_no}): step error: {e}"),
                    }),
                };
            }
        };

        // Check every law on post-step state.
        for law in laws {
            match eval_law(law, &effective_params, &next_st, m) {
                Ok(true) => {}
                Ok(false) => {
                    return TraceConformanceReport {
                        ok: false,
                        steps: step_num,
                        params: effective_params,
                        final_state: Some(next_st),
                        failure: Some(TraceFailure {
                            step: step_num,
                            line: Some(*line_no),
                            kind: TraceFailureKind::Law,
                            field: None,
                            law: Some(law.name.clone()),
                            expected: Some("true".into()),
                            actual: Some("false".into()),
                            message: format!(
                                "step {step_num} (line {line_no}): violates law `{}`",
                                law.name
                            ),
                        }),
                    };
                }
                Err(e) => {
                    return TraceConformanceReport {
                        ok: false,
                        steps: step_num,
                        params: effective_params,
                        final_state: Some(next_st),
                        failure: Some(TraceFailure {
                            step: step_num,
                            line: Some(*line_no),
                            kind: TraceFailureKind::Eval,
                            field: None,
                            law: Some(law.name.clone()),
                            expected: None,
                            actual: None,
                            message: format!(
                                "step {step_num} (line {line_no}): error evaluating law `{}`: {e}",
                                law.name
                            ),
                        }),
                    };
                }
            }
        }

        // Check logged flags if present.
        if let Some(exp_flags) = obj.get("flags") {
            if let Err(mm) = compare_flags(&flags_env, exp_flags) {
                return TraceConformanceReport {
                    ok: false,
                    steps: step_num,
                    params: effective_params,
                    final_state: Some(next_st),
                    failure: Some(TraceFailure {
                        step: step_num,
                        line: Some(*line_no),
                        kind: TraceFailureKind::Mismatch,
                        field: Some(mm.field),
                        law: None,
                        expected: Some(mm.expected),
                        actual: Some(mm.actual),
                        message: format!("step {step_num} (line {line_no}): {}", mm.message),
                    }),
                };
            }
        }

        // Check logged state if present (`state` or `after`).
        if let Some(exp_state) = obj.get("state").or_else(|| obj.get("after")) {
            if let Err(mm) = compare_state(&next_st, exp_state) {
                return TraceConformanceReport {
                    ok: false,
                    steps: step_num,
                    params: effective_params,
                    final_state: Some(next_st),
                    failure: Some(TraceFailure {
                        step: step_num,
                        line: Some(*line_no),
                        kind: TraceFailureKind::Mismatch,
                        field: Some(mm.field),
                        law: None,
                        expected: Some(mm.expected),
                        actual: Some(mm.actual),
                        message: format!("step {step_num} (line {line_no}): {}", mm.message),
                    }),
                };
            }
        }

        st = next_st;
    }

    TraceConformanceReport {
        ok: true,
        steps: step_lines.len(),
        params: effective_params,
        final_state: Some(st),
        failure: None,
    }
}

pub fn format_trace_report(report: &TraceConformanceReport) -> String {
    if report.ok {
        let noun = if report.steps == 1 { "step" } else { "steps" };
        format!("ok ({} {noun} conformed)", report.steps)
    } else if let Some(f) = &report.failure {
        format!("FAIL ({:?}): {}", f.kind, f.message)
    } else {
        "FAIL".to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{RuleBuilder, when};

    fn budget_rule() -> (Machine, Law) {
        let mut r = RuleBuilder::new("budget");
        let b = r.param("b");
        let c = r.input("c");
        let s = r.state("s", 0);
        r.pre(b.gt(0));
        r.assume(c.gt(0));
        let allow = r.flag("allow", (s.clone() + c.clone()).at_most(b.clone()));
        r.set_state(&s, when(allow, s.clone() + c, s.clone()));
        let law = r.law("within_budget", s.at_most(b));
        (r.build(), law)
    }

    #[test]
    fn conform_trace_passes_valid_flat_jsonl() {
        let (m, law) = budget_rule();
        let jsonl = r#"
{"params": {"b": 10}, "init": {"s": 0}}
{"input": {"c": 4}, "state": {"s": 4}}
{"input": {"c": 7}, "state": {"s": 4}}
{"input": {"c": 6}, "state": {"s": 10}}
"#;
        let rep = conform_trace(&m, &Env::new(), jsonl, &[law]);
        assert!(rep.ok, "expected ok, got: {:?}", rep.failure);
        assert_eq!(rep.steps, 3);
        assert_eq!(rep.final_state.as_ref().unwrap().scalars.get("s"), Some(&10));
    }

    #[test]
    fn conform_trace_detects_state_mismatch_disallowed_and_law_violation() {
        let (m, law) = budget_rule();

        // State mismatch
        let bad_state = r#"
{"params": {"b": 10}}
{"input": {"c": 4}, "state": {"s": 5}}
"#;
        let rep = conform_trace(&m, &Env::new(), bad_state, std::slice::from_ref(&law));
        assert!(!rep.ok);
        assert_eq!(rep.failure.as_ref().unwrap().kind, TraceFailureKind::Mismatch);
        assert_eq!(rep.failure.as_ref().unwrap().field.as_deref(), Some("s"));

        // Disallowed input (c == 0 violates assume c > 0)
        let disallowed = r#"
{"params": {"b": 10}}
{"input": {"c": 0}}
"#;
        let rep2 = conform_trace(&m, &Env::new(), disallowed, &[law]);
        assert!(!rep2.ok);
        assert_eq!(rep2.failure.as_ref().unwrap().kind, TraceFailureKind::Disallowed);

        // Law violation (stricter unheld law s <= 3)
        let strict_law = Law::new("strict", gdp_wired_ir::C::le(gdp_wired_ir::E::var("s"), gdp_wired_ir::E::konst(3)));
        let valid_trace = r#"
{"params": {"b": 10}}
{"input": {"c": 4}, "state": {"s": 4}}
"#;
        let rep3 = conform_trace(&m, &Env::new(), valid_trace, &[strict_law]);
        assert!(!rep3.ok);
        assert_eq!(rep3.failure.as_ref().unwrap().kind, TraceFailureKind::Law);
        assert_eq!(rep3.failure.as_ref().unwrap().law.as_deref(), Some("strict"));
    }
}
