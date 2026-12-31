#!/usr/bin/env python3
"""Compact Python Closed-Loop Counterexample-Guided Heuristic Learning (CEGHL) loop.

Demonstrates calling `gdp-wired` as a millisecond safety/invariant oracle from Python:
minimized `search` + `minimizeRun` counterexample traces steer surgical code-level
repairs of a zero-NN thermal/concurrency interlock controller until `kernel/kernel.ts`
accepts every invariant and step law, followed by verified throughput optimization.
"""

from __future__ import annotations

import json
import math
import pathlib
import subprocess
import sys
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent
ORACLE_CLI = HERE / "oracle-cli.ts"

INITIAL_POLICY: dict[str, Any] = {
    "name": "py-naive-v0",
    "capacityGuard": False,
    "capacityMargin": 0,
    "thermalGuard": True,
    "thermalPerJob": 1,
    "thermalReserve": 0,
    "accountShedOnDeny": False,
}


def query_oracle(policy: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run(
        ["bun", str(ORACLE_CLI)],
        input=json.dumps(policy),
        text=True,
        capture_output=True,
        check=True,
    )
    return json.loads(proc.stdout.strip().splitlines()[-1])


def repair_policy(policy: dict[str, Any], oracle: dict[str, Any], step: int) -> tuple[dict[str, Any], str]:
    cex = oracle.get("counterexample")
    nxt = dict(policy)
    if not cex:
        nxt.update(
            name=f"py-fallback-v{step}",
            capacityGuard=True,
            thermalGuard=True,
            thermalPerJob=max(policy["thermalPerJob"] + 1, 3),
            accountShedOnDeny=True,
        )
        return nxt, "fallback conservative tightening"

    law = cex["law"]
    if law == "withinCapacity":
        nxt["name"] = f"py-cap-v{step}"
        if not policy["capacityGuard"]:
            nxt["capacityGuard"] = True
            nxt["capacityMargin"] = 2
        else:
            nxt["capacityMargin"] = policy["capacityMargin"] + 1
        return nxt, f"repaired withinCapacity from {cex['minimizedLength']}-step minimized trace"

    if law == "noThermalRunaway":
        vs = cex.get("violatingStep") or {}
        d_temp = max(1, (vs.get("after", {}).get("temp", 0) - vs.get("before", {}).get("temp", 0)))
        batch = max(1, vs.get("batch", 1))
        inferred_slope = max(policy["thermalPerJob"] + 1, math.ceil(d_temp / batch))
        nxt.update(
            name=f"py-thermal-v{step}",
            thermalGuard=True,
            thermalPerJob=inferred_slope,
            thermalReserve=max(policy["thermalReserve"], 3),
        )
        return nxt, f"repaired noThermalRunaway (inferred heat/job={inferred_slope} from minimized trace)"

    if law == "requestConservation":
        nxt.update(name=f"py-conserve-v{step}", accountShedOnDeny=True)
        return nxt, f"repaired requestConservation from {cex['minimizedLength']}-step minimized trace"

    nxt.update(name=f"py-tighten-v{step}", thermalReserve=policy["thermalReserve"] + 1)
    return nxt, f"tightened guard for {law}"


def main() -> int:
    policy = dict(INITIAL_POLICY)
    history: list[dict[str, Any]] = []

    # Phase 1: Counterexample-guided repair until kernel-proven
    for step in range(8):
        oracle = query_oracle(policy)
        if oracle["proven"] and oracle["checked"]:
            history.append({"step": step, "phase": "repair", "policy": policy, "oracle": oracle, "note": "kernel-proven"})
            break
        nxt, note = repair_policy(policy, oracle, step + 1)
        history.append({"step": step, "phase": "repair", "policy": policy, "oracle": oracle, "note": note})
        policy = nxt
    else:
        print(json.dumps({"error": "failed to converge to kernel-proven policy", "history": history}))
        return 1

    # Phase 2: Verified throughput optimization (only promote kernel-proven improvements)
    champion = dict(policy)
    champion_oracle = history[-1]["oracle"]
    for label, patch in [
        ("zero-cap-margin", {"name": "py-opt-cap0", "capacityMargin": 0}),
        ("zero-therm-reserve", {"name": "py-opt-therm0", "thermalReserve": 0}),
        ("unsafe-slope-probe", {"name": "py-probe-unsafe", "thermalPerJob": max(1, champion["thermalPerJob"] - 1)}),
    ]:
        trial = {**champion, **patch}
        trial_oracle = query_oracle(trial)
        cur_rate = (champion_oracle.get("workload") or {}).get("admitRate", 0.0)
        new_rate = (trial_oracle.get("workload") or {}).get("admitRate", 0.0)
        if trial_oracle["proven"] and trial_oracle["checked"] and trial_oracle["redTeamSafe"] and new_rate >= cur_rate:
            champion = trial
            champion_oracle = trial_oracle
            note = f"promoted {label}: admitRate {cur_rate} -> {new_rate}"
        else:
            note = f"rejected {label}: proven={trial_oracle['proven']}"
        history.append({"step": len(history), "phase": "optimize", "policy": trial, "oracle": trial_oracle, "note": note})

    out = {
        "proven": bool(champion_oracle["proven"] and champion_oracle["checked"] and champion_oracle["redTeamSafe"]),
        "policy": champion,
        "workload": champion_oracle.get("workload"),
        "iterations": len(history),
        "notes": [h["note"] for h in history],
    }
    print(json.dumps(out, indent=2))
    return 0 if out["proven"] else 1


if __name__ == "__main__":
    sys.exit(main())
