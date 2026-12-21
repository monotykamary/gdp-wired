#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
command -v rustup || export PATH="/opt/cargo/bin:$PATH"
export FORGE_HOME="$(mktemp -d)"
curl -fsSL https://raw.githubusercontent.com/0xtlt/forge/v0.2.3/install.sh -o "$FORGE_HOME/install.sh"
echo "6c23918e72a0b7cbc67081f886b7841bc2a308c47bd9803e5db0546713cbe44b  $FORGE_HOME/install.sh" | sha256sum -c -
sh "$FORGE_HOME/install.sh" --version v0.2.3
forge_bin="$FORGE_HOME/bin/forge"
"$forge_bin" doctor
export RUSTUP_TOOLCHAIN=1.100.1
export FORGE_NO_LLVM_FALLBACK=1
rustc -V
bun install --frozen-lockfile
cd rust
cargo fetch --locked

if [[ ${1:-} == bench ]]; then
  rustup target add wasm32-unknown-unknown
  src=crates/gdp-wired-ffi/src/lib.rs
  backup=$(mktemp)
  cat "$src" > "$backup"
  trap 'cat "$backup" > "$src"' EXIT
  for tool in "$forge_bin" cargo; do
    export CARGO_TARGET_DIR="$PWD/target/$(basename "$tool")"
    echo "Testing $tool"
    for pass in cold warm comment edit; do
      echo "$pass"
      if [[ $pass == comment ]]; then echo "// benchmark" >> "$src"; fi
      if [[ $pass == edit ]]; then
        echo '#[no_mangle] pub extern "C" fn benchmark_increment(x: u32) -> u32 { x.wrapping_add(1) }' >> "$src"
      fi
      time "$tool" build --locked --release -p gdp-wired-ffi
    done
    cat "$backup" > "$src"
    bun ../supercomputer/forge-bench.ts "$CARGO_TARGET_DIR/release/libgdp_wired_ffi.so"
    time "$tool" build --locked --release -p gdp-wired-ffi --target wasm32-unknown-unknown
    wasm="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/gdp_wired_ffi.wasm"
    ls -l "$wasm"
    bun ../supercomputer/forge-bench.ts "$wasm"
  done
  exit 0
fi

# Keep each compiler's artifacts separate. Run both even if one fails.
compare_builder() (
  local tool=$1
  export CARGO_TARGET_DIR="$PWD/target/$(basename "$tool")"
  echo "Testing $tool"
  time "$tool" build --locked --release -p gdp-wired-ffi -p gdp-wired-interchange || return 1
  export GDP_WIRED_RUST_LIB="$CARGO_TARGET_DIR/release/libgdp_wired_ffi.so"
  ls -l "$GDP_WIRED_RUST_LIB" "$CARGO_TARGET_DIR/release/gdp-wired-check" || return 1
  (cd .. && bun test core/rust-bridge.test.ts) || return 1
  time "$tool" test --locked --workspace
)

status=0
compare_builder "$forge_bin" || status=1
compare_builder cargo || status=1
exit "$status"
