#!/usr/bin/env bash
set -euo pipefail
out=${SUPERCOMPUTER_OUTPUT_DIR:?}
exec > >(tee "$out/pipeline.log") 2>&1
node=/opt/node/bin/node
"$node" --version
cd research/polyregular
"$node" pipeline-tests.ts
export LEAN_PATH=. ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0
lean --version
for m in Square Pipeline; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
check_pair() {
  local name=$1 left=$2 right=$3 expected=$4
  "$node" cli.ts prove "$left" "$right" > "$out/$name.json"
  cat "$out/$name.json"
  test "$("$node" cli.ts check "$left" "$right" "$out/$name.json")" = "$expected"
  "$node" cli.ts lean "$left" "$right" "$out/$name.json" > "$name.lean"
  cp "$name.lean" "$out/"
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
}
check_pair Agree '["square","not","reverse"]' '["reverseCopy","reverse","not"]' equivalent
check_pair Order '["square"]' '["square","reverse"]' different
check_pair Constant '["square","one","reverse"]' '["reverseCopy","zero","not","id"]' equivalent
check_pair Single '["square"]' '["reverseCopy","zero"]' different
# Alter only the proposed witness. A genuine disagreement is no longer present.
sed 's/\[false,true\]/[false]/g' Order.lean > Invalid.lean
if lean Invalid.lean > "$out/invalid.log" 2>&1; then
  echo 'Unexpected acceptance of a false claim' >&2
  exit 1
fi
grep -q 'decide' "$out/invalid.log"
echo 'Rejected altered Lean witness'
for m in Pipeline Agree Order Constant Single; do
  leanchecker --fresh "$m"
  echo "Fresh replay passed for $m"
done
