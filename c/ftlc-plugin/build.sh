#!/usr/bin/env sh
# Build ftlc-plugins with the gdp-wired native compiler plugin (c/ftlc-plugin/gdp_plugin.cpp)
# backed directly by the pure ISO C23 trusted kernel (c/src/gdp_wired_kernel.c).
#
# Usage:
#   sh c/ftlc-plugin/build.sh [--ftlc-src <dir>] [--out <bin>] [--no-patch] [--static]
#
# Keeps FTLC's upstream source completely outside this git repository (default: /tmp/ftlc-src).
# By default on Linux, links ftlc-plugins with -fdlopen so GDP_PROVER_LIB (libgdp_wired_ffi.so)
# can be dlopen'd in-process at compile time. Pass --static for a pure-static CLI-only build.
set -eu

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)
FTLC_BIN=${FTLC:-ftlc}
FTLC_SRC=${FTLC_SRC:-/tmp/ftlc-src}
OUT_BIN=""
APPLY_PATCH=1
FORCE_STATIC=0

while [ $# -gt 0 ]; do
    case "$1" in
        --ftlc-src) FTLC_SRC="$2"; shift 2 ;;
        --out)      OUT_BIN="$2"; shift 2 ;;
        --no-patch) APPLY_PATCH=0; shift ;;
        --static)   FORCE_STATIC=1; shift ;;
        *) echo "usage: sh c/ftlc-plugin/build.sh [--ftlc-src <dir>] [--out <bin>] [--no-patch] [--static]" >&2; exit 2 ;;
    esac
done

FTLC_PATH=$(command -v "$FTLC_BIN" 2>/dev/null || true)
if [ -z "$FTLC_PATH" ] && [ -x "$HOME/.ftlc/bin/ftlc" ]; then
    FTLC_PATH="$HOME/.ftlc/bin/ftlc"
fi
if [ -z "$FTLC_PATH" ]; then
    echo "error: ftlc not found on PATH (install via: curl -fsSL https://ftlc.sh | bash)" >&2
    exit 1
fi

VER=$("$FTLC_PATH" --version 2>&1 || true)
echo "[gdp-ftlc-plugin] host ftlc: $VER"
case "$VER" in
    *"0.5.9"*|*"0.5.1"*|*"0.6."*|"ftlc 1."*) ;;
    *) echo "warning: gdp_plugin.cpp targets FTLC >= 0.5.9 (detected: $VER)" >&2 ;;
esac

if [ ! -d "$FTLC_SRC/.git" ]; then
    echo "[gdp-ftlc-plugin] cloning rysana-os/ftlc into $FTLC_SRC ..."
    rm -rf "$FTLC_SRC"
    git clone --depth 1 https://github.com/rysana-os/ftlc.git "$FTLC_SRC"
fi

[ -n "$OUT_BIN" ] || OUT_BIN="$FTLC_SRC/ftlc-plugins"

# Optional surgical patches for FTLC 0.5.9 (skip with --no-patch for stock compatibility):
# 1. Compound loader suffix patch: lets __load("*.gdp.json") coexist with json.cpp's ".json".
# 2. C23 __import patch: unlocks __import("*.gdp" / "*.gdpspec" / "*.gdpconflicts") in strict -std=c23 TUs.
PATCH_LOADER="$SCRIPT_DIR/patches/ftlc-0.5.9-compound-loader.patch"
PATCH_C23_IMP="$SCRIPT_DIR/patches/ftlc-0.5.9-c23-import.patch"
if [ "$APPLY_PATCH" -eq 1 ]; then
    if [ -f "$PATCH_LOADER" ]; then
        if grep -q 'best_len' "$FTLC_SRC/src/plugin/plugin.cpp" && grep -q 'base.find' "$FTLC_SRC/src/plugin/load.cpp"; then
            echo "[gdp-ftlc-plugin] compound-loader patch already applied."
        else
            echo "[gdp-ftlc-plugin] applying compound-loader patch (longest-suffix find_loader)..."
            git -C "$FTLC_SRC" apply "$PATCH_LOADER"
        fi
    fi
    if [ -f "$PATCH_C23_IMP" ]; then
        if grep -q 'bool unit_cxx = true;' "$FTLC_SRC/src/driver/main.cpp"; then
            echo "[gdp-ftlc-plugin] c23-import patch already applied."
        else
            echo "[gdp-ftlc-plugin] applying c23-import patch (native strict C23 __import)..."
            git -C "$FTLC_SRC" apply "$PATCH_C23_IMP"
        fi
    fi
fi

mkdir -p "$FTLC_SRC/plugins/gdp"
cp "$SCRIPT_DIR/gdp_plugin.cpp" "$FTLC_SRC/plugins/gdp/gdp_plugin.cpp"

# Register stock FTLC plugins + gdp plugin
cat << 'EOF' > "$FTLC_SRC/plugins/ftlc_plugins.inc"
#include "data/json.cpp"
#include "data/csv.cpp"
#include "data/toml.cpp"
#include "sql/sql.cpp"
#include "regex/re.cpp"
#include "si/si.cpp"
#include "soa/soa.cpp"
#include "layout/layout.cpp"
#include "gdp/gdp_plugin.cpp"
EOF

cd "$FTLC_SRC"
flags="-std=c++23 -O3"
link_mode=""
case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
        target=x64-linux skip=
        if [ "$FORCE_STATIC" -eq 1 ]; then link_mode="-static"; else link_mode="-fdlopen"; fi
        ;;
    Linux-aarch64)
        target=a64-linux skip=simd
        flags="$flags -DFTL_ARCH_A64 -DFTL_OS_LINUX -fsigned-char"
        if [ "$FORCE_STATIC" -eq 1 ]; then link_mode=""; else link_mode="-fdlopen"; fi
        ;;
    Darwin-arm64)
        target=a64-macos skip=simd
        flags="$flags -DFTL_ARCH_A64 -DFTL_OS_MACOS"
        ;;
    *) echo "unsupported host $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac

mkdir -p build/gen
"$FTLC_PATH" $flags src/tools/mkembed.cpp -o build/mkembed
build/mkembed src build/gen "$target"
"$FTLC_PATH" $flags -Isrc -Ibuild/gen src/tools/mkimage.cpp -o build/mkimage
build/mkimage build/gen/libimage.bin build/gen/libimage_embed.cpp

echo "[gdp-ftlc-plugin] compiling ftlc-plugins ($link_mode) with gdp_plugin.cpp + c/src/gdp_wired_kernel.c ..."
"$FTLC_PATH" $flags -DFTLC_PLUGINS \
    -Isrc -Iplugins -Ibuild/gen -I"$REPO_ROOT/c/include" \
    src/unity.cpp "$REPO_ROOT/c/src/gdp_wired_kernel.c" \
    $link_mode -o "$OUT_BIN"

echo "[gdp-ftlc-plugin] registered plugins:"
"$OUT_BIN" --plugins
