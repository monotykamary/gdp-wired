#!/usr/bin/env bash
# gdp-wired's instabox image: `supercomputer image build` runs this on a fresh box of [instabox] template (instabox's
# `ci`: Ubuntu 24.04 with GitHub's runner image, whose clang, JDK and Swift the native CI shards are checked against)
# and saves the snapshot supercomputer.toml names. What the boat image's layers installed, in one script.
set -euo pipefail

# bun and Lean 4.37.1 by elan
sudo apt-get update -y -q
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -q curl unzip git ca-certificates xz-utils zstd bzip2 coreutils python3-pip
# as modal/run.py's image: bun (the version that image has) and Lean 4.37.1 by elan
curl -fsSL https://bun.sh/install | bash -s bun-v1.5.0
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.37.1
~/.elan/bin/lean --version
~/.bun/bin/bun --version

# Node.js 24.22.1 in /opt/node, first on the PATH
NODE_VER="v24.22.1"
TARBALL="node-${NODE_VER}-linux-x64.tar.xz"
curl -fsSL --retry 6 --retry-all-errors --retry-delay 5 -o "/tmp/${TARBALL}" "https://nodejs.org/dist/${NODE_VER}/${TARBALL}"
curl -fsSL --retry 6 --retry-all-errors --retry-delay 5 -o /tmp/SHASUMS256.txt "https://nodejs.org/dist/${NODE_VER}/SHASUMS256.txt"
(cd /tmp && awk -v f="${TARBALL}" '$2 == f {found=1; print} END {exit !found}' SHASUMS256.txt | sha256sum -c -)
sudo rm -rf /opt/node && sudo mkdir -p /opt/node
sudo tar -xJf "/tmp/${TARBALL}" -C /opt/node --strip-components=1
sudo chown -R root:root /opt/node
rm -f "/tmp/${TARBALL}" /tmp/SHASUMS256.txt
for b in node npm npx corepack; do
  if [ -x "/opt/node/bin/$b" ]; then
    sudo ln -sf "/opt/node/bin/$b" "/usr/local/bin/$b"
  fi
done
test "$(/opt/node/bin/node --version)" = "${NODE_VER}"
env -i HOME=/tmp PATH=/opt/node/bin:/usr/local/bin:/usr/bin:/bin node --version | grep -qx "${NODE_VER}"

# The language sweep's toolchains (research/langs/*/*-setup.sh: Ruby and Prism, Elixir, clang 19, a JDK 21 and
# kotlinc 2.4.21, Swift, Rust), Solidity's solc and anvil (research/sol), LiteLLM's Python, and the runner image's own
# (clang 18 with its sanitizer runtime, which C Safety's ASan/UBSan replays link, GCC 14's libstdc++, Temurin 17) for "image": "runner" jobs.
export DEBIAN_FRONTEND=noninteractive
get() { curl -fsSL --retry 6 --retry-all-errors --retry-delay 5 -o "$2" "$1"; }  # (a large download whole, or again)
sudo apt-get update -y -q
sudo -E apt-get install -y -q ruby ruby-dev build-essential elixir clang-18 libclang-rt-18-dev clang g++-14 libstdc++-14-dev libc6-dev unzip pkg-config binutils \
  libcurl4-openssl-dev libedit2 libncurses-dev libpython3-dev libsqlite3-0 libxml2-dev libz3-dev zlib1g-dev tzdata python3-venv
sudo gem install -q --no-document prism
ruby -e 'require "prism"; puts Prism::VERSION'
# clang 19 for the C and C++ front ends (clang-setup.sh's), first on the PATH; the runner image's clang 18 in /usr/lib/llvm-18/bin
. /etc/os-release
curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key | sudo tee /etc/apt/trusted.gpg.d/apt.llvm.org.asc > /dev/null
echo "deb http://apt.llvm.org/$VERSION_CODENAME/ llvm-toolchain-$VERSION_CODENAME-19 main" | sudo tee /etc/apt/sources.list.d/llvm.list
sudo apt-get update -y -q && sudo -E apt-get install -y -q clang-19
sudo ln -sf /usr/bin/clang-19 /usr/local/bin/clang && sudo ln -sf /usr/bin/clang++-19 /usr/local/bin/clang++
clang --version | head -1; /usr/lib/llvm-18/bin/clang --version | head -1
# JDK 21 and kotlinc 2.4.21 (jvm-setup.sh's), Temurin 17 (the runner image's)
sudo mkdir -p /opt/jdk /usr/lib/jvm/temurin-17 && sudo chown "$(id -un)" /opt/jdk /usr/lib/jvm/temurin-17
get "https://api.adoptium.net/v3/binary/latest/21/ga/linux/x64/jdk/hotspot/normal/eclipse" /tmp/jdk21.tgz && tar xzf /tmp/jdk21.tgz -C /opt/jdk --strip-components=1
get "https://api.adoptium.net/v3/binary/latest/17/ga/linux/x64/jdk/hotspot/normal/eclipse" /tmp/jdk17.tgz && tar xzf /tmp/jdk17.tgz -C /usr/lib/jvm/temurin-17 --strip-components=1
get https://github.com/JetBrains/kotlin/releases/download/v2.4.21/kotlin-compiler-2.4.21.zip /tmp/kotlinc.zip && sudo unzip -q -o /tmp/kotlinc.zip -d /opt
rm -f /tmp/jdk21.tgz /tmp/jdk17.tgz /tmp/kotlinc.zip
sudo ln -sf /opt/kotlinc/bin/kotlinc /usr/local/bin/kotlinc
/opt/jdk/bin/javac -version; /usr/lib/jvm/temurin-17/bin/javac -version
# Swift 6.3.3 for this Ubuntu (swift-setup.sh's, which names Debian 12's)
sudo mkdir -p /opt/swift && sudo chown "$(id -un)" /opt/swift
get "https://download.swift.org/swift-6.3.3-release/ubuntu2404/swift-6.3.3-RELEASE/swift-6.3.3-RELEASE-ubuntu24.04.tar.gz" /tmp/swift.tgz && tar xzf /tmp/swift.tgz -C /opt/swift --strip-components=1 && rm /tmp/swift.tgz
/opt/swift/usr/bin/swift --version 2>&1 | head -1
# Rust, minimal stable, for every user: the toolchain's own cargo, rustc and rustdoc linked into /usr/local/bin (rustup's
# proxies answered as rustup outside the installing user's home); rust-setup.sh then finds cargo
sudo mkdir -p /opt/rustup /opt/cargo && sudo chown "$(id -un)" /opt/rustup /opt/cargo
curl -sSf https://sh.rustup.rs | RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo sh -s -- -y --no-modify-path --profile minimal --default-toolchain stable
for b in cargo rustc rustdoc; do sudo ln -sf "$(ls -d /opt/rustup/toolchains/stable-*/bin)/$b" /usr/local/bin/$b; done
# (~/.cargo and ~/.rustup are the ci image's own Rust: left as they are)
env -i HOME=/tmp PATH=/usr/local/bin:/usr/bin:/bin cargo --version | grep '^cargo '
# Prism Forge v0.2.3 (zero-LLVM Rust backend) & cargo-portable v0.9.1 (portable 6-target cross-builds + audit)
curl -fsSL https://raw.githubusercontent.com/0xtlt/forge/v0.2.3/install.sh -o /tmp/forge-install.sh
echo "6c23918e72a0b7cbc67081f886b7841bc2a308c47bd9803e5db0546713cbe44b  /tmp/forge-install.sh" | sha256sum -c -
sh /tmp/forge-install.sh --version v0.2.3
rm -f /tmp/forge-install.sh
~/.forge/bin/rforge --version
curl --proto '=https' --tlsv1.2 -LsSf \
  https://github.com/messense/cargo-portable/releases/download/v0.9.1/cargo-portable-x86_64-unknown-linux-gnu.tar.xz \
  -o /tmp/cargo-portable.tar.xz
sudo mkdir -p /opt/cargo-portable
sudo tar -xJf /tmp/cargo-portable.tar.xz -C /opt/cargo-portable --strip-components=1
sudo ln -sf /opt/cargo-portable/cargo-portable /usr/local/bin/cargo-portable
rm -f /tmp/cargo-portable.tar.xz
cargo portable --version
# solc 0.8.28 and anvil 1.5.1 (research/sol/sol-setup.sh's, pinned as research/sol/DESIGN.md measured them on Modal), so
# core/extract-sol.test.ts, core/sol/harness.py and the Solidity measure jobs run on boat
sudo mkdir -p /opt/sol /opt/foundry && sudo chown "$(id -un)" /opt/sol /opt/foundry
get https://github.com/ethereum/solidity/releases/download/v0.8.28/solc-static-linux /opt/sol/solc && chmod +x /opt/sol/solc
get https://github.com/foundry-rs/foundry/releases/download/v1.5.1/foundry_v1.5.1_linux_amd64.tar.gz /tmp/foundry.tgz && tar xzf /tmp/foundry.tgz -C /opt/foundry && rm /tmp/foundry.tgz
/opt/sol/solc --version | tail -1; /opt/foundry/anvil --version | head -1
# LiteLLM's Python: uv, its pinned dependencies, and the system site directory the user installs into (uv pip install --system)
sudo pip install --break-system-packages -q uv
for d in $(python3 -c 'import site; print(" ".join(site.getsitepackages()))') /usr/local/bin; do sudo mkdir -p "$d"; sudo chown -R "$(id -un)" "$d"; done
uv pip install --system --break-system-packages -q 'litellm[proxy]==1.106.6'
python3 -c 'import litellm.proxy.auth.auth_checks; print("litellm deps ok")'
