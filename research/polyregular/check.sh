#!/usr/bin/env bash
set -euo pipefail
src=$PWD/research/polyregular
out=${SUPERCOMPUTER_OUTPUT_DIR:?}
exec > >(tee "$out/check.log") 2>&1
/opt/node/bin/node --version
rev=98ce848503b3b3ff7bdedc6eb031255165e49cb6
echo "$rev"
work=$(mktemp -d)
cd "$work"
curl -fsSL --retry 3 "https://codeload.github.com/VictorTaelin/polyregular-lean/tar.gz/$rev" -o source.tgz
echo '59f9ca63c6fabe1301b212a6a5d411a5823286d8ed5f5fbad5ed02cc219c4939  source.tgz' | sha256sum -c -
tar xzf source.tgz --strip-components=1
lean --version
sh check.sh 6
echo "Compiled $(ls .build/*.olean | wc -l) modules"
export LEAN_PATH=.build
leanchecker --fresh General

if [[ ${1:-} == bridge ]]; then
  mkdir local
  cd local
  export ELAN_TOOLCHAIN="$(cat ../lean-toolchain)"
  export LEAN_PATH=.:../.build
  for m in Grid Square FiniteReader Axis SquareView SquareQueries CertifiedSquare Relabel; do
    if [[ -e ../.build/$m.olean ]]; then
      echo "Module $m conflicts with an upstream import" >&2
      exit 1
    fi
    echo "Checking $m"
    cp "$src/$m.lean" .
    lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$out/$m.log"
    leanchecker --fresh "$m"
  done
  echo "Fresh replay passed for all bridge modules"
fi
