#!/usr/bin/env bash
# gdp-wired's supercomputer image: `supercomputer image build` runs this on a fresh Ubuntu 24.04 GCE VM
# (or Instabox box) and saves the custom GCE image named in supercomputer.toml.
# All toolchains are installed into system-wide /opt/* directories with a+rX permissions and /usr/local/bin
# symlinks so any SSH user (local gcloud user OR GitHub Actions WIF service account) finds every tool.
set -euo pipefail

# Base packages + bun 1.5.0 + Lean 4.37.1 (system-wide in /opt/bun and /opt/elan)
sudo apt-get update -y -q
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -q curl unzip git ca-certificates xz-utils zstd bzip2 coreutils jq python3-pip

sudo mkdir -p /opt/bun /opt/elan && sudo chown "$(id -un)" /opt/bun /opt/elan
BUN_INSTALL=/opt/bun curl -fsSL https://bun.sh/install | BUN_INSTALL=/opt/bun bash -s bun-v1.5.0
ELAN_HOME=/opt/elan curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | ELAN_HOME=/opt/elan sh -s -- -y --no-modify-path --default-toolchain leanprover/lean4:v4.37.1
for b in bun bunx; do sudo ln -sf "/opt/bun/bin/$b" "/usr/local/bin/$b"; done
for b in lean lake elan; do sudo ln -sf "/opt/elan/bin/$b" "/usr/local/bin/$b"; done
sudo chmod -R a+rX /opt/bun /opt/elan
ELAN_HOME=/opt/elan /opt/elan/bin/lean --version
/opt/bun/bin/bun --version

# Node.js 24.22.1 in /opt/node, first on the PATH
NODE_VER="v24.22.1"
TARBALL="node-${NODE_VER}-linux-x64.tar.xz"
curl -fsSL --retry 6 --retry-all-errors --retry-delay 5 -o "/tmp/${TARBALL}" "https://nodejs.org/dist/${NODE_VER}/${TARBALL}"
curl -fsSL --retry 6 --retry-all-errors --retry-delay 5 -o /tmp/SHASUMS256.txt "https://nodejs.org/dist/${NODE_VER}/SHASUMS256.txt"
(cd /tmp && awk -v f="${TARBALL}" '$2 == f {found=1; print} END {exit !found}' SHASUMS256.txt | sha256sum -c -)
sudo rm -rf /opt/node && sudo mkdir -p /opt/node
sudo tar -xJf "/tmp/${TARBALL}" -C /opt/node --strip-components=1
sudo chown -R root:root /opt/node
sudo chmod -R a+rX /opt/node
rm -f "/tmp/${TARBALL}" /tmp/SHASUMS256.txt
for b in node npm npx corepack; do
  if [ -x "/opt/node/bin/$b" ]; then
    sudo ln -sf "/opt/node/bin/$b" "/usr/local/bin/$b"
  fi
done
test "$(/opt/node/bin/node --version)" = "${NODE_VER}"
env -i HOME=/tmp PATH=/opt/node/bin:/usr/local/bin:/usr/bin:/bin node --version | grep -qx "${NODE_VER}"

# The language sweep's toolchains (Ruby and Prism, Elixir, clang 18 & 19, JDK 21 & Temurin 17,
# kotlinc 2.4.21, Swift 6.3.3, Rust 1.101.0 + cargo-portable 0.11.0, Go 1.27.1, FTLC, Solidity solc/anvil, LiteLLM)
export DEBIAN_FRONTEND=noninteractive
get() { curl -fsSL --retry 6 --retry-all-errors --retry-delay 5 -o "$2" "$1"; }
sudo apt-get update -y -q
sudo -E apt-get install -y -q ruby ruby-dev build-essential elixir clang-18 libclang-rt-18-dev clang g++-14 libstdc++-14-dev libc6-dev unzip pkg-config binutils \
  libcurl4-openssl-dev libedit2 libncurses-dev libpython3-dev libsqlite3-0 libxml2-dev libz3-dev zlib1g-dev tzdata python3-venv
sudo gem install -q --no-document prism
ruby -e 'require "prism"; puts Prism::VERSION'

# clang 19 for the C and C++ front ends, first on PATH; clang 18 in /usr/lib/llvm-18/bin for "image": "runner"
. /etc/os-release
curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key | sudo tee /etc/apt/trusted.gpg.d/apt.llvm.org.asc > /dev/null
echo "deb http://apt.llvm.org/$VERSION_CODENAME/ llvm-toolchain-$VERSION_CODENAME-19 main" | sudo tee /etc/apt/sources.list.d/llvm.list
sudo apt-get update -y -q && sudo -E apt-get install -y -q clang-19
sudo ln -sf /usr/bin/clang-19 /usr/local/bin/clang && sudo ln -sf /usr/bin/clang++-19 /usr/local/bin/clang++
clang --version | head -1; /usr/lib/llvm-18/bin/clang --version | head -1

# JDK 21 and kotlinc 2.4.21, Temurin 17 (runner image)
sudo mkdir -p /opt/jdk /usr/lib/jvm/temurin-17 && sudo chown "$(id -un)" /opt/jdk /usr/lib/jvm/temurin-17
get "https://api.adoptium.net/v3/binary/latest/21/ga/linux/x64/jdk/hotspot/normal/eclipse" /tmp/jdk21.tgz && tar xzf /tmp/jdk21.tgz -C /opt/jdk --strip-components=1
get "https://api.adoptium.net/v3/binary/latest/17/ga/linux/x64/jdk/hotspot/normal/eclipse" /tmp/jdk17.tgz && tar xzf /tmp/jdk17.tgz -C /usr/lib/jvm/temurin-17 --strip-components=1
get https://github.com/JetBrains/kotlin/releases/download/v2.4.21/kotlin-compiler-2.4.21.zip /tmp/kotlinc.zip && sudo unzip -q -o /tmp/kotlinc.zip -d /opt
rm -f /tmp/jdk21.tgz /tmp/jdk17.tgz /tmp/kotlinc.zip
sudo ln -sf /opt/kotlinc/bin/kotlinc /usr/local/bin/kotlinc
sudo chmod -R a+rX /opt/jdk /usr/lib/jvm/temurin-17 /opt/kotlinc
/opt/jdk/bin/javac -version; /usr/lib/jvm/temurin-17/bin/javac -version

# Swift 6.3.3 for Ubuntu 24.04
sudo mkdir -p /opt/swift && sudo chown "$(id -un)" /opt/swift
get "https://download.swift.org/swift-6.3.3-release/ubuntu2404/swift-6.3.3-RELEASE/swift-6.3.3-RELEASE-ubuntu24.04.tar.gz" /tmp/swift.tgz && tar xzf /tmp/swift.tgz -C /opt/swift --strip-components=1 && rm /tmp/swift.tgz
sudo chmod -R a+rX /opt/swift
/opt/swift/usr/bin/swift --version 2>&1 | head -1

# Go 1.27.1 (system-wide in /opt/go so extract-go and cli tests run without runtime downloads)
sudo rm -rf /opt/go && sudo mkdir -p /opt/go && sudo chown "$(id -un)" /opt/go
get "https://go.dev/dl/go1.27.1.linux-amd64.tar.gz" /tmp/go.tgz && tar xzf /tmp/go.tgz -C /opt/go --strip-components=1 && rm /tmp/go.tgz
sudo chmod -R a+rX /opt/go
sudo ln -sf /opt/go/bin/go /usr/local/bin/go && sudo ln -sf /opt/go/bin/gofmt /usr/local/bin/gofmt
/opt/go/bin/go version

# FTLC (latest release in /opt/ftlc)
sudo mkdir -p /opt/ftlc && sudo chown "$(id -un)" /opt/ftlc
FTLC_INSTALL=/opt/ftlc curl -fsSL https://ftlc.sh | FTLC_INSTALL=/opt/ftlc bash
sudo chmod -R a+rX /opt/ftlc
sudo ln -sf /opt/ftlc/bin/ftlc /usr/local/bin/ftlc
/opt/ftlc/bin/ftlc --version

# Rust 1.101.0, minimal, system-wide in /opt/rustup and /opt/cargo
sudo mkdir -p /opt/rustup /opt/cargo && sudo chown "$(id -un)" /opt/rustup /opt/cargo
curl -sSf https://sh.rustup.rs | RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo sh -s -- -y --no-modify-path --profile minimal --default-toolchain 1.101.0
for b in cargo rustc rustdoc; do sudo ln -sf "$(ls -d /opt/rustup/toolchains/1.101.0-*/bin)/$b" /usr/local/bin/$b; done
sudo chmod -R a+rX /opt/rustup /opt/cargo
env -i HOME=/tmp PATH=/usr/local/bin:/usr/bin:/bin cargo --version | grep '^cargo '

# cargo-portable 0.11.0 for cross-builds and ABI audits
curl --proto '=https' --tlsv1.2 -LsSf \
  https://github.com/messense/cargo-portable/releases/download/v0.11.0/cargo-portable-x86_64-unknown-linux-gnu.tar.xz \
  -o /tmp/cargo-portable.tar.xz
echo "5ca7323436ea698c27852e2ec97a7a658f2dcda5dfe47488ba88e6b8b4b07d81  /tmp/cargo-portable.tar.xz" | sha256sum -c -
sudo mkdir -p /opt/cargo-portable
sudo tar -xJf /tmp/cargo-portable.tar.xz -C /opt/cargo-portable --strip-components=1
sudo chmod -R a+rX /opt/cargo-portable
sudo ln -sf /opt/cargo-portable/cargo-portable /usr/local/bin/cargo-portable
rm -f /tmp/cargo-portable.tar.xz
cargo portable --version

# solc 0.8.28 and anvil 1.5.1
sudo mkdir -p /opt/sol /opt/foundry && sudo chown "$(id -un)" /opt/sol /opt/foundry
get https://github.com/ethereum/solidity/releases/download/v0.8.28/solc-static-linux /opt/sol/solc && chmod +x /opt/sol/solc
get https://github.com/foundry-rs/foundry/releases/download/v1.5.1/foundry_v1.5.1_linux_amd64.tar.gz /tmp/foundry.tgz && tar xzf /tmp/foundry.tgz -C /opt/foundry && rm /tmp/foundry.tgz
sudo chmod -R a+rX /opt/sol /opt/foundry
/opt/sol/solc --version | tail -1; /opt/foundry/anvil --version | head -1

# LiteLLM's Python: uv, its pinned dependencies, and world-readable system site-packages
sudo pip install --break-system-packages -q uv
sudo uv pip install --system --break-system-packages -q 'litellm[proxy]==1.106.6'
for d in $(python3 -c 'import site; print(" ".join(site.getsitepackages()))'); do
  [ -d "$d" ] && sudo chmod -R a+rX "$d"
done
python3 -c 'import litellm.proxy.auth.auth_checks; print("litellm deps ok")'
