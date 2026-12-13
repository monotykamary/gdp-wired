#!/usr/bin/env bash
set -euo pipefail
out=${SUPERCOMPUTER_OUTPUT_DIR:?}
exec > >(tee "$out/source.log") 2>&1
bun install --frozen-lockfile
cd research/polyregular
node=/opt/node/bin/node
"$node" --version
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0 LEAN_PATH=.
lean --version
for m in Square Pipeline Lowering; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
source_cli() {
  "$node" --experimental-transform-types source-cli.ts "$@"
}
test_pair() {
  local name=$1 left=copy-example.ts#$2 right=copy-example.ts#$3 expected=$4
  source_cli prove "$left" "$right" > "$out/$name.json"
  test "$(source_cli check "$left" "$right" "$out/$name.json")" = "{\"kind\":\"$expected\",\"translation\":\"unchecked\"}"
  source_cli lean "$left" "$right" "$out/$name.json" > "$name.lean"
  cp "$name.lean" "$out/"
  echo "$left vs $right ($expected)"
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
}
test_pair Same a b equivalent
test_pair Different a reversed different
test_pair Paired b paired equivalent
test_pair Constant a constant different
"$node" --experimental-transform-types source-tests.ts
"$node" pipeline-tests.ts
# Only the right source plan is changed, leaving the original IR proof intact.
sed 's/source \[.not\] .square \[\]/source [] .square []/' Same.lean > BadPlan.lean
if lean BadPlan.lean > "$out/BadPlan.log" 2>&1; then
  echo 'Unexpected acceptance of an altered plan' >&2
  exit 1
fi
grep -qi 'type mismatch' "$out/BadPlan.log"
echo 'Rejected an altered operation in the source theorem'
for m in Lowering Same Different Paired Constant; do
  leanchecker --fresh "$m"
  echo "Fresh replay passed for $m"
done
