#!/usr/bin/env bash
# End-to-end verification of Prism Forge (0xtlt/forge v0.2.3, zero-LLVM) + cargo-portable (v0.9.1):
#   1. Install Prism Forge v0.2.3 (checksum-verified) and cargo-portable v0.9.1.
#   2. Verify Prism Forge builds & passes the full Rust workspace test suite (including all unsafe
#      verification suites) AND the TypeScript FFI bridge with FORGE_NO_LLVM_FALLBACK=1.
#   3. Cross-compile `gdp-wired-check` and `gdp-wired-ffi` across all 6 desktop/server targets
#      (darwin-arm64, darwin-x64, linux-x64, linux-arm64, win32-x64, win32-arm64) + wasm32 using
#      `scripts/build-rust-core.ts --all-targets --audit --wasm` (Prism Forge + cargo-portable env
#      + cargo portable build + cargo portable audit).
set -euo pipefail

export PATH="$HOME/.cargo/bin:$PATH"
command -v rustup >/dev/null 2>&1 || export PATH="/opt/cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.100.1

# 1. Install Prism Forge v0.2.3 (checksum-verified, mirroring supercomputer/forge.sh)
export FORGE_HOME="$(mktemp -d)"
curl -fsSL https://raw.githubusercontent.com/0xtlt/forge/v0.2.3/install.sh -o "$FORGE_HOME/install.sh"
echo "6c23918e72a0b7cbc67081f886b7841bc2a308c47bd9803e5db0546713cbe44b  $FORGE_HOME/install.sh" | sha256sum -c -
sh "$FORGE_HOME/install.sh" --version v0.2.3
export PATH="$FORGE_HOME/bin:$PATH"
rforge --version || forge --version
forge doctor

# 2. Install cargo-portable v0.9.1
PORTABLE_HOME="$(mktemp -d)"
curl --proto '=https' --tlsv1.2 -LsSf \
  https://github.com/messense/cargo-portable/releases/download/v0.9.1/cargo-portable-x86_64-unknown-linux-gnu.tar.xz \
  -o "$PORTABLE_HOME/cargo-portable.tar.xz"
tar -xJf "$PORTABLE_HOME/cargo-portable.tar.xz" -C "$PORTABLE_HOME" --strip-components=1
export PATH="$PORTABLE_HOME:$PATH"
cargo portable --version

# 3. Install Rust cross-targets + warm cargo-portable caches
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

echo "=== Phase 1: Host release build + TS bridge + full workspace tests under Prism Forge (FORGE_NO_LLVM_FALLBACK=1) ==="
export GDP_RUST_BUILDER=forge
export FORGE_NO_LLVM_FALLBACK=1
bun scripts/build-rust-core.ts
bun test core/rust-bridge.test.ts
time forge test --manifest-path rust/Cargo.toml --locked --workspace

echo "=== Phase 2: 6-target + WASM portable cross-build & audit (Prism Forge + cargo-portable) ==="
export GDP_RUST_BUILDER=auto
bun scripts/build-rust-core.ts --all-targets --audit --wasm --outdir rust/target/portable

echo "=== Phase 3: Verify Linux x64 portable artifacts directly ==="
rust/target/portable/gdp-wired-check-linux-x64 --help || true
GDP_WIRED_RUST_LIB="$PWD/rust/target/portable/libgdp_wired_ffi-linux-x64.so" bun test core/rust-bridge.test.ts
ls -lh rust/target/portable/
