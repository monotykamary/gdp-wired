#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.cargo/bin:$PATH"
command -v rustup >/dev/null 2>&1 || export PATH="/opt/cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.101.0
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal --no-self-update
export PATH="$(dirname "$(rustup which cargo)"):$PATH"
rustc --version

# Install cargo-portable
PORTABLE_HOME="$(mktemp -d)"
curl --proto '=https' --tlsv1.2 -LsSf \
  https://github.com/messense/cargo-portable/releases/download/v0.11.0/cargo-portable-x86_64-unknown-linux-gnu.tar.xz \
  -o "$PORTABLE_HOME/cargo-portable.tar.xz"
echo "5ca7323436ea698c27852e2ec97a7a658f2dcda5dfe47488ba88e6b8b4b07d81  $PORTABLE_HOME/cargo-portable.tar.xz" | sha256sum -c -
tar -xJf "$PORTABLE_HOME/cargo-portable.tar.xz" -C "$PORTABLE_HOME" --strip-components=1
export PATH="$PORTABLE_HOME:$PATH"
cargo portable --version

# Install Rust cross-targets + warm cargo-portable caches
rustup target add \
  aarch64-apple-darwin \
  x86_64-apple-darwin \
  x86_64-unknown-linux-musl \
  aarch64-unknown-linux-musl \
  x86_64-unknown-linux-gnu \
  aarch64-unknown-linux-gnu \
  x86_64-pc-windows-gnullvm \
  aarch64-pc-windows-gnullvm \
  wasm32-unknown-unknown

cargo portable prepare \
  --target aarch64-apple-darwin \
  --target x86_64-apple-darwin \
  --target x86_64-unknown-linux-musl \
  --target aarch64-unknown-linux-musl \
  --target x86_64-unknown-linux-gnu.2.17 \
  --target aarch64-unknown-linux-gnu.2.17 \
  --target x86_64-pc-windows-gnullvm \
  --target aarch64-pc-windows-gnullvm

bun install --frozen-lockfile
(cd rust && cargo fetch --locked)

echo "Host release build, TS bridge and workspace tests"
bun scripts/build-rust-core.ts
bun test core/rust-bridge.test.ts
time cargo test --manifest-path rust/Cargo.toml --locked --workspace

echo "Six-target build, ABI audits and WASM"
bun scripts/build-rust-core.ts --all-targets --audit --wasm --outdir rust/target/portable

echo "=== Phase 3: Verify Linux x64 portable artifacts directly ==="
rust/target/portable/gdp-wired-check-linux-x64 --help || true
GDP_WIRED_RUST_LIB="$PWD/rust/target/portable/libgdp_wired_ffi-linux-x64.so" bun test core/rust-bridge.test.ts
ls -lh rust/target/portable/
