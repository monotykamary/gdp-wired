"""Each IC3Syn port against its TLA+ source, one protocol a 2 vCPU, 4 GB slot (a boat item, or a Modal container):
everystate (default, zero JVM, `-lncheck final`) or Java TLC (`--checker tlc`, reference mode for formal published
audits; `--checker both` cross-checks both) on the Endive spec (at 8b6f2ab) with the port's cfg (check.ts --cfg), and
check.ts's BFS of the port and of its broken variant on the same instance.

    python3 research/protocols/ic3syn/tlc.py --only id,id --out runs/ic3syn/<name> [--ms 120000] [--checker everystate|tlc|both] [--backend boat|auto|modal]
    modal run research/protocols/ic3syn/tlc.py --only id,id --out runs/ic3syn/<name> [--checker everystate|tlc|both]

--backend boat (the default) runs each protocol as a boat item (supercomputer/fanout.py; Temurin 17 from the image's
langs layer only needed for --checker tlc|both, Endive and optional tla2tools.jar fetched once per VM into
~/.cache/gdp-wired/tlc), auto falls back to Modal, modal is `modal run`'s. <out>/results.jsonl: one JSON line per
protocol, everystate/TLC's distinct states, depth, edges and verdict beside the port's states, depth and `bad` count.
"""
import json
import os
import pathlib
import re
import shlex
import shutil
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
GDP = HERE.parents[2] if len(HERE.parents) > 2 else HERE  # (in the container the file is /root/tlc.py)
def _local_modal_stub():
    class _Img:
        @staticmethod
        def debian_slim(**_kw): return _Img()
        def apt_install(self, *_a): return self
        def run_commands(self, *_a): return self
        def env(self, *_a): return self
        def add_local_dir(self, *_a, **_kw): return self

    class _App:
        def __init__(self, *_a, **_kw): pass
        def function(self, **_kw): return lambda f: f
        def local_entrypoint(self): return lambda f: f

    return type("modal", (), {"Image": _Img, "App": _App})()


try:
    import modal
    if not hasattr(modal, "Image"):
        raise ImportError("shadowed local modal directory")
except ImportError:  # plain python3, --backend boat or local: no modal package required
    import sys
    try:
        sys.path.insert(0, str(GDP / "supercomputer"))
        from agent import modal_stub
        modal = modal_stub()
    except ImportError:
        modal = _local_modal_stub()
ENDIVE = "8b6f2abd1988eeb308f965813635e9871f253e2d"
image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "unzip", "git", "ca-certificates", "openjdk-17-jre-headless")
    .run_commands(
        "curl -fsSL https://bun.sh/install | bash",
        f"git clone -q https://github.com/will62794/endive.git /endive && cd /endive && git checkout -q {ENDIVE}",
        "curl -fsSL -o /tla2tools.jar https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar",
    )
    .env({"PATH": "/root/.bun/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"})
    .add_local_dir(GDP, "/src/gdp-wired", ignore=[".git/**", "**/.git", "**/node_modules/**", "**/runs/**", "supercomputer/**", "modal/**", "modal", "private/**", "vendor/**", "lean-kernel/**", "docs/**", "static/**", "examples/**", "packages/**"])
)
app = modal.App("gdp-wired-laneA-tlc", image=image)
JAR = "https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar"
BOAT = {"path": ["/usr/lib/jvm/temurin-17/bin"]}
VALID_CHECKERS = ("everystate", "tlc", "both")


def assets(need_jar: bool = True) -> tuple[str, str | None]:
    """Endive's checkout and (when `need_jar` is true) TLC's jar: the Modal image's, else fetched once per boat VM
    (Endive's benchmarks at the commit, and optionally the jar of the release), each item a copy of its own."""
    if os.path.exists("/endive"):
        return "/endive", ("/tla2tools.jar" if need_jar else None)
    tag = f"{ENDIVE[:12]}-v1.8.0" if need_jar else f"{ENDIVE[:12]}-endive"
    d = pathlib.Path.home() / ".cache" / "gdp-wired" / "tlc" / tag
    if not (d / "ok").exists():
        tmp = d.parent / f".{d.name}.{os.getpid()}"
        jar_step = f" && curl -fsSL --retry 5 -o {tmp}/tla2tools.jar {JAR}" if need_jar else ""
        subprocess.run(["bash", "-c", f"set -e; rm -rf {tmp}; mkdir -p {tmp}/endive && curl -fsSL --retry 5 https://codeload.github.com/will62794/endive/tar.gz/{ENDIVE}"
                        f" | tar xz -C {tmp}/endive --strip-components 1 endive-{ENDIVE}/benchmarks{jar_step} && touch {tmp}/ok"], check=True)
        try:
            tmp.rename(d)
        except OSError:  # (another item got there first)
            subprocess.run(["rm", "-rf", str(tmp)])
    return str(d / "endive"), (str(d / "tla2tools.jar") if need_jar else None)


def sh(cmd: str, cwd: str, limit: int) -> tuple[int, str]:
    p = subprocess.run(["bash", "-c", f"timeout -s KILL {limit} {cmd}"], cwd=cwd, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def dot_edges(dot_path: str) -> int | None:
    """Count distinct directed non-self-loop edges from a TLC / everystate `-dump dot` DiskGraph file."""
    try:
        seen = set()
        with open(dot_path) as f:
            for line in f:
                e = re.match(r"\s*(-?\d+) -> (-?\d+)", line)
                if e and e.group(1) != e.group(2):
                    seen.add((e.group(1), e.group(2)))
        return len(seen)
    except OSError:
        return None


def find_everystate(src: str) -> list[str]:
    """Locate the native `everystate` binary without requiring a JVM."""
    env_bin = os.environ.get("EVERYSTATE_BIN")
    if env_bin and os.path.exists(env_bin):
        return [os.path.abspath(env_bin)]
    for candidate in (os.path.join(src, "node_modules", ".bin", "everystate"), str(GDP / "node_modules" / ".bin" / "everystate")):
        if os.path.exists(candidate):
            return [os.path.abspath(candidate)]
    which = shutil.which("everystate")
    if which:
        return [which]
    return ["bunx", "everystate"]


def run_everystate(work_dir: str, module: str, cfg_path: str, src: str, limit: int = 600, dot_prefix: str = "/tmp/graph-es") -> dict:
    """Run no-JVM `everystate` with `-deadlock -workers 2 -lncheck final -dump dot -json`."""
    bin_cmd = " ".join(shlex.quote(x) for x in find_everystate(src))
    cmd = (f"{bin_cmd} -deadlock -workers 2 -lncheck final -dump dot {shlex.quote(dot_prefix)} -json "
           f"-config {shlex.quote(cfg_path)} {shlex.quote(module + '.tla')}")
    code, text = sh(cmd, work_dir, limit)
    payload = None
    for line in reversed(text.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                payload = json.loads(s)
                break
            except json.JSONDecodeError:
                pass
    if isinstance(payload, dict):
        status = payload.get("status")
        res: dict = {
            "states": payload.get("distinct"),
            "depth": payload.get("depth"),
            "generated": payload.get("generated"),
            "status": status,
            "violated": status in ("invariant", "invariant-init", "action-property", "liveness"),
            "exit": code,
        }
    else:
        res = {"states": None, "depth": None, "violated": False, "exit": code}
    edges = dot_edges(f"{dot_prefix}.dot")
    if edges is not None:
        res["edges"] = edges
    if res["states"] is None or code not in (0, 12, 13):
        res["tail"] = text[-1200:]
    return res


def run_tlc(work_dir: str, module: str, cfg_path: str, jar: str, limit: int = 600, dot_prefix: str = "/tmp/graph") -> dict:
    """Reference Java TLC 1.8.0 runner (kept for formal published audits and cross-checking)."""
    cmd = (f"java -Xmx3g -XX:+UseParallelGC -cp {shlex.quote(jar)} tlc2.TLC -deadlock -workers 2 "
           f"-metadir /tmp/meta -dump dot {shlex.quote(dot_prefix)} -config {shlex.quote(cfg_path)} {shlex.quote(module + '.tla')}")
    code, text = sh(cmd, work_dir, limit)
    m = re.findall(r"([\d,]+) distinct states found", text)
    d = re.search(r"depth of the complete state graph search is (\d+)", text)
    res: dict = {
        "states": int(m[-1].replace(",", "")) if m else None,
        "depth": int(d.group(1)) if d else None,
        "violated": bool(re.search(r"Invariant \S+ is violated", text)),
        "exit": code,
    }
    edges = dot_edges(f"{dot_prefix}.dot")
    if edges is not None:
        res["edges"] = edges
    if not m or code not in (0, 12):
        res["tail"] = text[-1200:]
    return res


@app.function(scaledown_window=2, cpu=2.0, memory=4096, timeout=1500)
def one(pid: str, ms: int, checker: str = "everystate") -> dict:
    if checker not in VALID_CHECKERS:
        raise ValueError(f"checker must be one of {VALID_CHECKERS}, got {checker!r}")
    out: dict = {"id": pid, "checker": checker}
    src = "/src/gdp-wired" if os.path.exists("/src/gdp-wired") else str(GDP)
    subprocess.run(["mkdir", "-p", "/tmp/cfg"])
    code, text = sh(f"bun research/protocols/ic3syn/check.ts --only '{pid}' --cfg /tmp/cfg", src, 60)
    meta = next((json.loads(l) for l in text.splitlines() if l.startswith("{")), None)
    if not meta:
        return {**out, "error": text[-1500:]}
    if meta.get("module"):
        need_jar = checker in ("tlc", "both")
        endive, jar = assets(need_jar=need_jar)
        subprocess.run(["bash", "-c", f"rm -rf /tmp/w && cp -r {shlex.quote(endive)}/benchmarks /tmp/w"])
        for fix in meta["fix"]:
            subprocess.run(["bash", "-c", fix], cwd="/tmp/w")
        cfg_path = f"/tmp/cfg/{pid}.cfg"
        if checker in ("everystate", "both"):
            out["everystate"] = run_everystate("/tmp/w", meta["module"], cfg_path, src)
        if checker in ("tlc", "both"):
            assert jar is not None
            out["tlc"] = run_tlc("/tmp/w", meta["module"], cfg_path, jar)
        if checker == "both":
            es, tl = out["everystate"], out["tlc"]
            out["agree"] = (
                es.get("states") == tl.get("states")
                and es.get("edges") == tl.get("edges")
                and es.get("violated") == tl.get("violated")
            )
    for broken in (False, True):
        code, text = sh(f"bun research/protocols/ic3syn/check.ts --only '{pid}' --ms {ms}{' --broken' if broken else ' --edges'}", src, ms // 1000 + 60)
        line = next((json.loads(l) for l in text.splitlines() if l.startswith("{")), None)
        out["broken" if broken else "port"] = line if line else {"error": text[-1500:], "exit": code}
    return out


@app.local_entrypoint()
def main(only: str, out: str, ms: int = 120000, checker: str = "everystate"):
    import sys
    sys.path.insert(0, str(GDP / "supercomputer"))
    import fanout
    run(fanout.ModalEx(app), only, out, ms, checker)


def run(ex, only: str, out: str, ms: int = 120000, checker: str = "everystate"):
    if checker not in VALID_CHECKERS:
        raise ValueError(f"checker must be one of {VALID_CHECKERS}, got {checker!r}")
    ids = [x for x in only.split(",") if x]
    path = pathlib.Path(out) / "results.jsonl"
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        with path.open("w") as f:
            for r in ex.starmap(one, [(i, ms, checker) for i in ids]):
                r = r if isinstance(r, dict) else {"error": repr(r)[:800]}
                f.write(json.dumps(r) + "\n")
                f.flush()
                print(json.dumps(r)[:600])
    finally:
        ex.close()


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(GDP / "supercomputer"))
    import fanout
    if not any(a == "--backend" or a.startswith("--backend=") for a in sys.argv[1:]):
        sys.argv[1:1] = ["--backend", "boat"]  # (boat by default; auto and modal on request)
    fanout.cli(run, __file__, __doc__)
