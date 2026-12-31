#!/usr/bin/env sh
# End-to-end test runner for the gdp-wired FTLC native compiler plugin.
# Usage: sh c/ftlc-plugin/test.sh <path-to-ftlc-plugins>
set -eu

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
TDIR="$SCRIPT_DIR/tests"
FTLC_P=${1:-/tmp/ftlc-src/ftlc-plugins}
OUT_DIR=${TMPDIR:-/tmp}/gdp-ftlc-plugin-tests
rm -rf "$OUT_DIR" && mkdir -p "$OUT_DIR"

echo "=== 1. Strict C23 target (__load .gdp.json + .gdpcert compile-time kernel verify) ==="
"$FTLC_P" -std=c23 -O3 "$TDIR/test_c23.c" -o "$OUT_DIR/test_c23"
"$OUT_DIR/test_c23"

echo "=== 2. C++23 target (constexpr __load, static_assert, __import .gdp, attributes, trust report) ==="
"$FTLC_P" -std=c++23 -O3 "$TDIR/test_cxx23.cpp" -o "$OUT_DIR/test_cxx23"
"$OUT_DIR/test_cxx23"
test -f "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
echo "C++23 trust report:"
cat "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"schema": "gdp-wired/ftlc-trust-report/v1"' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"name": "check_state"' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"
grep -q '"flag": "ok"' "$OUT_DIR/test_cxx23.out/gdp_trust_report.json"

echo "=== 3. C++26 contracts target (-std=c++26, __import .gdp26 with pre/post contracts, trust report) ==="
"$FTLC_P" -std=c++26 -O3 "$TDIR/test_cxx26.cpp" -o "$OUT_DIR/test_cxx26"
"$OUT_DIR/test_cxx26"
test -f "$OUT_DIR/test_cxx26.out/gdp_trust_report.json"
echo "C++26 trust report:"
cat "$OUT_DIR/test_cxx26.out/gdp_trust_report.json"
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

echo "=== 6. Negative compile test: bad [[gdp::verified]] MUST FAIL BUILD ==="
if "$FTLC_P" -std=c++23 "$TDIR/test_bad_attr.cpp" -o "$OUT_DIR/should_fail_3" 2>"$OUT_DIR/fail3.err"; then
    echo "ERROR: bad [[gdp::verified]] unexpectedly compiled!" >&2
    exit 1
fi
cat "$OUT_DIR/fail3.err"
grep -q "SHA-256" "$OUT_DIR/fail3.err"

echo "=== ALL FTLC PLUGIN TESTS PASSED ==="
