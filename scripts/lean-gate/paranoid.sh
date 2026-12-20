#!/usr/bin/env bash
# Opt-in independent Lean replay audit ("paranoia mode").
# Always runs Lean 4.37.1's bundled `leanchecker --fresh <Module>` in the given
# project directory (or `lake env leanchecker --fresh <Module>` when lakefile.lean
# is present). If an external formally-consistent checker (`con-leche` or `con-ron`)
# and `lean4export` are present on PATH, exports and cross-checks the module too.
# Never required by default CI; intended for release-grade independent audits.
set -euo pipefail

if [ "$#" -lt 1 ]; then
  echo "usage: $0 <Module> [project-dir]" >&2
  exit 2
fi

module="$1"
dir="${2:-.}"
cd "$dir"

if [ -f lakefile.lean ] || [ -f lakefile.toml ]; then
  echo "[paranoid] running: lake env leanchecker --fresh $module"
  lake env leanchecker --fresh "$module"
else
  libdir=$(lean --print-libdir)
  echo "[paranoid] running: leanchecker --fresh $module"
  LEAN_PATH="${LEAN_PATH:-$PWD}:$libdir" leanchecker --fresh "$module"
fi

if command -v lean4export >/dev/null 2>&1; then
  export_file=$(mktemp "${TMPDIR:-/tmp}/gdp-lean-export.XXXXXX.export")
  trap 'rm -f "$export_file"' EXIT
  if [ -f lakefile.lean ] || [ -f lakefile.toml ]; then
    lake env lean4export "$module" > "$export_file"
  else
    libdir=$(lean --print-libdir)
    LEAN_PATH="${LEAN_PATH:-$PWD}:$libdir" lean4export "$module" > "$export_file"
  fi
  for checker in con-leche con-ron; do
    if command -v "$checker" >/dev/null 2>&1; then
      echo "[paranoid] running external checker: $checker $export_file"
      "$checker" "$export_file"
    else
      echo "[paranoid] optional external checker not installed (skipped): $checker"
    fi
  done
else
  echo "[paranoid] lean4export not on PATH; skipped optional con-leche/con-ron pass"
fi
