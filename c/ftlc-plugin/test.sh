#!/usr/bin/env sh
# End-to-end test runner for the gdp-wired FTLC native compiler plugin.
# Usage:
#   sh c/ftlc-plugin/test.sh <path-to-ftlc-plugins> [path-to-libgdp_wired_ffi.so]
set -eu

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)
TDIR="$SCRIPT_DIR/tests"
FTLC_P=${1:-/tmp/ftlc-src/ftlc-plugins}
PROVER_LIB=${2:-${GDP_PROVER_LIB:-}}
if [ -z "$PROVER_LIB" ] && [ -f "$REPO_ROOT/rust/target/release/libgdp_wired_ffi.so" ]; then
    PROVER_LIB="$REPO_ROOT/rust/target/release/libgdp_wired_ffi.so"
fi
if [ -z "$PROVER_LIB" ] && [ -f "/tmp/gdp-cargo-target/release/libgdp_wired_ffi.so" ]; then
    PROVER_LIB="/tmp/gdp-cargo-target/release/libgdp_wired_ffi.so"
fi

OUT_DIR=${TMPDIR:-/tmp}/gdp-ftlc-plugin-tests
rm -rf "$OUT_DIR" && mkdir -p "$OUT_DIR"

now_ms() {
    python3 -c 'import time; print(int(time.perf_counter()*1000))' 2>/dev/null || echo 0
}

echo "=== 1. Strict C23 target (__load .gdp.json + .gdpcert compile-time kernel verify) ==="
"$FTLC_P" -std=c23 -O3 "$TDIR/test_c23.c" -o "$OUT_DIR/test_c23"
"$OUT_DIR/test_c23"

echo "=== 2. C++23 target (constexpr __load, __import .gdp, verified digest, shield, trust report) ==="
"$FTLC_P" -std=c++23 -O3 "$TDIR/test_cxx23.cpp" -o "$OUT_DIR/test_cxx23"
"$OUT_DIR/test_cxx23"
test -f "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
echo "C++23 trust report:"
cat "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"schema": "gdp-wired/ftlc-trust-report/v1"' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"zero_solver_trust": true' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"name": "check_state"' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"digest_verified": true' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"flag": "ok"' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"

echo "=== 3. C++26 contracts target (-std=c++26, __import .gdp26 with pre/post contracts) ==="
"$FTLC_P" -std=c++26 -O3 "$TDIR/test_cxx26.cpp" -o "$OUT_DIR/test_cxx26"
"$OUT_DIR/test_cxx26"
test -f "$OUT_DIR/test_cxx26.out/gdp_trust_report.json"
grep -q '"name": "spend26"' "$OUT_DIR/test_cxx26.out/gdp_trust_report.json"

echo "=== 4. Negative compile test: tampered __load MUST FAIL BUILD ==="
if "$FTLC_P" -std=c++23 "$TDIR/test_tampered_load.cpp" -o "$OUT_DIR/should_fail_1" 2>"$OUT_DIR/fail1.err"; then
    echo "ERROR: tampered __load unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail1.err"
grep -q "gdp-wired kernel rejected" "$OUT_DIR/fail1.err"

echo "=== 5. Negative compile test: tampered __import MUST FAIL BUILD ==="
if "$FTLC_P" -std=c++23 "$TDIR/test_tampered_import.cpp" -o "$OUT_DIR/should_fail_2" 2>"$OUT_DIR/fail2.err"; then
    echo "ERROR: tampered __import unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail2.err"
grep -q "gdp __import refused" "$OUT_DIR/fail2.err"

echo "=== 6. Negative compile test: malformed [[gdp::verified]] MUST FAIL BUILD ==="
if "$FTLC_P" -std=c++23 "$TDIR/test_bad_attr.cpp" -o "$OUT_DIR/should_fail_3" 2>"$OUT_DIR/fail3.err"; then
    echo "ERROR: bad [[gdp::verified]] unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail3.err"
grep -q "SHA-256" "$OUT_DIR/fail3.err"

echo "=== 7. Negative compile test: unguarded [[gdp::shield]] (annotation theater) MUST FAIL BUILD ==="
if "$FTLC_P" -std=c++23 "$TDIR/test_unshielded_attr.cpp" -o "$OUT_DIR/should_fail_4" 2>"$OUT_DIR/fail4.err"; then
    echo "ERROR: unguarded [[gdp::shield]] unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail4.err"
grep -q "annotation theater rejected" "$OUT_DIR/fail4.err"

echo "=== 8. Negative compile test: unverified [[gdp::verified(sha256:0000...)]] MUST FAIL BUILD ==="
if "$FTLC_P" -std=c++23 "$TDIR/test_unverified_digest.cpp" -o "$OUT_DIR/should_fail_5" 2>"$OUT_DIR/fail5.err"; then
    echo "ERROR: unverified [[gdp::verified]] digest unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail5.err"
grep -q "NOT kernel-verified" "$OUT_DIR/fail5.err"

echo "=== 9. Negative compile test: raw unproved .gdp without prover MUST FAIL CLOSED ==="
if env -u GDP_PROVER_LIB -u GDP_PROVER_CLI GDP_PROOF_CACHE=off \
    "$FTLC_P" -std=c++23 "$TDIR/test_raw_gdp.cpp" -o "$OUT_DIR/should_fail_6" 2>"$OUT_DIR/fail6.err"; then
    echo "ERROR: proof-less .gdp compiled without prover!" >&2
    exit 1
fi
cat "$OUT_DIR/fail6.err"
grep -q "GDP_PROVER_LIB" "$OUT_DIR/fail6.err"

if [ -z "$PROVER_LIB" ] || [ ! -f "$PROVER_LIB" ]; then
    echo "=== SKIPPING DIRECT-PROVE TESTS (pass libgdp_wired_ffi.so as arg 2 or GDP_PROVER_LIB) ==="
    exit 0
fi

CACHE_DIR="$OUT_DIR/proof-cache"
rm -rf "$CACHE_DIR"

echo "=== 10. Direct compile-time proving (.gdpspec cold prove via GDP_PROVER_LIB + kernel verify) ==="
T0=$(now_ms)
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++23 -O3 "$TDIR/test_direct_prove.cpp" -o "$OUT_DIR/test_direct_cold"
T1=$(now_ms)
COLD_MS=$((T1 - T0))
echo "Cold direct-prove compile time: ${COLD_MS} ms"
"$OUT_DIR/test_direct_cold"
test -f "$OUT_DIR/test_direct_cold.out/gdp_trust_report.json"
cat "$OUT_DIR/test_direct_cold.out/gdp_trust_report.json"
grep -q '"mode": "direct_prove"' "$OUT_DIR/test_direct_cold.out/gdp_trust_report.json"
grep -q '"kernel_verified": true' "$OUT_DIR/test_direct_cold.out/gdp_trust_report.json"
grep -q '"prover_backend": "dlopen"' "$OUT_DIR/test_direct_cold.out/gdp_trust_report.json"

echo "=== 11. Direct compile-time proving (.gdpspec warm cache hit + kernel re-verify) ==="
T2=$(now_ms)
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++23 -O3 "$TDIR/test_direct_prove.cpp" -o "$OUT_DIR/test_direct_warm"
T3=$(now_ms)
WARM_MS=$((T3 - T2))
echo "Warm cached compile time: ${WARM_MS} ms (cold was ${COLD_MS} ms)"
"$OUT_DIR/test_direct_warm"
grep -q '"cache_hit": true' "$OUT_DIR/test_direct_warm.out/gdp_trust_report.json"
grep -q '"kernel_verified": true' "$OUT_DIR/test_direct_warm.out/gdp_trust_report.json"

echo "=== 12. Zero-Cache-Trust: tampered cache file MUST be rejected by kernel ==="
for cf in "$CACHE_DIR"/*.cert.json; do
    python3 -c '
import sys
p = sys.argv[1]
s = open(p).read()
t = s.replace("\"input\",0", "\"input\",999", 1)
assert t != s, "expected proof input step in cached cert"
open(p, "w").write(t)
' "$cf"
done
if env -u GDP_PROVER_LIB -u GDP_PROVER_CLI GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++23 "$TDIR/test_direct_prove.cpp" -o "$OUT_DIR/should_fail_cache" 2>"$OUT_DIR/fail_cache.err"; then
    echo "ERROR: tampered cache file was trusted without kernel verification!" >&2
    exit 1
fi
echo "Zero-Cache-Trust confirmed (tampered cache rejected when prover absent):"
cat "$OUT_DIR/fail_cache.err"
# With prover present, tampered cache is rejected & transparently re-proved + kernel-verified
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++23 -O3 "$TDIR/test_direct_prove.cpp" -o "$OUT_DIR/test_direct_healed"
"$OUT_DIR/test_direct_healed"

echo "=== 13. Direct compile-time proving with C++26 contracts (.gdpspec26) ==="
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++26 -O3 "$TDIR/test_direct_prove_cxx26.cpp" -o "$OUT_DIR/test_direct_cxx26"
"$OUT_DIR/test_direct_cxx26"

echo "=== 14. Proof-less .gdp auto-proved via GDP_PROVER_LIB ==="
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++23 -O3 "$TDIR/test_raw_gdp.cpp" -o "$OUT_DIR/test_raw_gdp"
"$OUT_DIR/test_raw_gdp"

echo "=== 15. Negative compile test: refuted .gdpspec MUST print law + counterexample + guard repair ==="
if GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE=off \
    "$FTLC_P" -std=c++23 "$TDIR/test_refuted_spec.cpp" -o "$OUT_DIR/should_fail_refuted" 2>"$OUT_DIR/fail_refuted.err"; then
    echo "ERROR: refuted .gdpspec unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail_refuted.err"
grep -q "never_over" "$OUT_DIR/fail_refuted.err"
grep -q "minimal counterexample" "$OUT_DIR/fail_refuted.err"
grep -q "params=" "$OUT_DIR/fail_refuted.err"
grep -q "final_state=" "$OUT_DIR/fail_refuted.err"
grep -q "suggested guard for flag 'ok'" "$OUT_DIR/fail_refuted.err"

echo "=== 16. Negative compile test: conflicting multi-rule .gdpconflicts MUST FAIL BUILD ==="
if GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE=off \
    "$FTLC_P" -std=c++23 "$TDIR/test_conflicts_fail.cpp" -o "$OUT_DIR/should_fail_conflicts" 2>"$OUT_DIR/fail_conflicts.err"; then
    echo "ERROR: conflicting .gdpconflicts unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail_conflicts.err"
grep -q "rogue_burst vs safe_spend" "$OUT_DIR/fail_conflicts.err"
grep -q "under_cap" "$OUT_DIR/fail_conflicts.err"
grep -q "witness=" "$OUT_DIR/fail_conflicts.err"

echo "=== 17. Positive multi-rule .gdpconflicts (__load + __import + runtime checks) ==="
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++23 -O3 "$TDIR/test_conflicts_pass.cpp" -o "$OUT_DIR/test_conflicts_pass"
"$OUT_DIR/test_conflicts_pass"
test -f "$OUT_DIR/test_conflicts_pass.out/gdp_trust_report.json"
cat "$OUT_DIR/test_conflicts_pass.out/gdp_trust_report.json"
grep -q '"conflict_free": true' "$OUT_DIR/test_conflicts_pass.out/gdp_trust_report.json"
grep -q '"entry_count": 2' "$OUT_DIR/test_conflicts_pass.out/gdp_trust_report.json"

echo "=== 18. Strict ISO C23 native __import (budget.gdp + budget.gdpspec + trust report) ==="
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c23 -O3 "$TDIR/test_c23_import.c" -o "$OUT_DIR/test_c23_import"
"$OUT_DIR/test_c23_import"
test -f "$OUT_DIR/test_c23_import.out/gdp_trust_report.json"

echo "=== 19. Direct compile-time decision proving (.gdpfun with div/mod + choice gate) ==="
GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE="$CACHE_DIR" \
    "$FTLC_P" -std=c++23 -O3 "$TDIR/test_decision.cpp" -o "$OUT_DIR/test_decision"
"$OUT_DIR/test_decision"
test -f "$OUT_DIR/test_decision.out/gdp_trust_report.json"
grep -q '"mode": "direct_prove"' "$OUT_DIR/test_decision.out/gdp_trust_report.json"

echo "=== 20. Negative compile test: refuted .gdpfun MUST FAIL BUILD ==="
if GDP_PROVER_LIB="$PROVER_LIB" GDP_PROOF_CACHE=off \
    "$FTLC_P" -std=c++23 "$TDIR/test_decision_refuted.cpp" -o "$OUT_DIR/should_fail_decision" 2>"$OUT_DIR/fail_decision.err"; then
    echo "ERROR: refuted .gdpfun unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail_decision.err"
grep -q "rem_lt_3_false" "$OUT_DIR/fail_decision.err"
echo "Strict C23 __import trust report:"
cat "$OUT_DIR/test_c23_import.out/gdp_trust_report.json"
grep -q '"zero_solver_trust": true' "$OUT_DIR/test_c23_import.out/gdp_trust_report.json"
grep -q 'budget.gdp"' "$OUT_DIR/test_c23_import.out/gdp_trust_report.json"
grep -q 'budget.gdpspec"' "$OUT_DIR/test_c23_import.out/gdp_trust_report.json"
grep -q '"kernel_verified": true' "$OUT_DIR/test_c23_import.out/gdp_trust_report.json"

echo "=== 21. GDP_PROVER_CLI fallback (safe argv fork/execvp without dlopen) ==="
cat << 'PYEOF' > "$OUT_DIR/prover_cli.py"
import ctypes, os, sys
lib = ctypes.CDLL(sys.argv[1])
lib.gdp_wired_alloc.argtypes = [ctypes.c_size_t]
lib.gdp_wired_alloc.restype = ctypes.c_void_p
lib.gdp_wired_free.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
lib.gdp_wired_free.restype = None
lib.gdp_wired_call.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t)]
lib.gdp_wired_call.restype = ctypes.c_void_p
req = sys.stdin.buffer.read()
rbuf = lib.gdp_wired_alloc(len(req))
ctypes.memmove(rbuf, req, len(req))
out_len = ctypes.c_size_t(0)
resp_ptr = lib.gdp_wired_call(rbuf, len(req), ctypes.byref(out_len))
lib.gdp_wired_free(rbuf, len(req))
resp = ctypes.string_at(resp_ptr, out_len.value)
lib.gdp_wired_free(resp_ptr, out_len.value)
sys.stdout.buffer.write(resp)
PYEOF
env -u GDP_PROVER_LIB GDP_PROVER_CLI="python3 $OUT_DIR/prover_cli.py $PROVER_LIB" GDP_PROOF_CACHE=off \
    "$FTLC_P" -std=c++23 -O3 "$TDIR/test_raw_gdp.cpp" -o "$OUT_DIR/test_cli_fallback"
"$OUT_DIR/test_cli_fallback"
grep -q '"prover_backend": "cli"' "$OUT_DIR/test_cli_fallback.out/gdp_trust_report.json"

echo "=== ALL 21 FTLC PLUGIN TESTS PASSED ==="
