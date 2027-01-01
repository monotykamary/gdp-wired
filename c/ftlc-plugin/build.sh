#!/usr/bin/env sh
# Build ftlc-plugins with the gdp-wired native compiler plugin (c/ftlc-plugin/gdp_plugin.cpp)
# backed directly by the pure ISO C23 trusted kernel (c/src/gdp_wired_kernel.c).
#
# Usage:
#   sh c/ftlc-plugin/build.sh [options]
#
# Options:
#   --ftlc-src <dir>     FTLC source directory (default: /tmp/ftlc-src-<ver> or /tmp/ftlc-src)
#   --ftlc-ref <ref>     FTLC release tag/branch to fetch if --ftlc-src is absent
#                        (default: matches installed host `ftlc --version`)
#   --out <bin>          Output binary path (default: <ftlc-src>/ftlc-plugins)
#   --no-patch           Build against unmodified stock FTLC (skip optional enhancements)
#   --require-patches    Fail closed if optional FTLC patches cannot be applied
#   --static             Pure-static CLI-only build on Linux (no -fdlopen)
#   --rtmemo             Run upstream FTLC precompiled-runtime training pass for faster compiles
#
# Version-agnostic design:
#   - Accepts any FTLC >= 0.5.9 (real semver check).
#   - Downloads the official release source tarball matching the installed host `ftlc` version
#     (falling back to git clone --branch <ver>, then default branch HEAD) to avoid host/source skew.
#   - Uses semantic, line-number-independent feature probing (`c/ftlc-plugin/patch_ftlc.py`) so
#     line-number drift across FTLC releases never breaks builds, and degrades gracefully to stock
#     FTLC if upstream internals change (unless --require-patches is passed).
#   - Preserves/discovers upstream stock plugins dynamically instead of hardcoding plugin lists.
set -eu

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)
FTLC_BIN=${FTLC:-ftlc}
FTLC_SRC=${FTLC_SRC:-}
FTLC_REF=${FTLC_REF:-}
OUT_BIN=""
APPLY_PATCH=1
REQUIRE_PATCHES=0
FORCE_STATIC=0
USE_RTMEMO=0

usage() {
    cat >&2 << 'EOF'
usage: sh c/ftlc-plugin/build.sh [--ftlc-src <dir>] [--ftlc-ref <ref>] [--out <bin>] [--no-patch] [--require-patches] [--static] [--rtmemo]
EOF
    exit 2
}

while [ $# -gt 0 ]; do
    case "$1" in
        --ftlc-src)        [ $# -ge 2 ] || usage; FTLC_SRC="$2"; shift 2 ;;
        --ftlc-ref)        [ $# -ge 2 ] || usage; FTLC_REF="$2"; shift 2 ;;
        --out)             [ $# -ge 2 ] || usage; OUT_BIN="$2"; shift 2 ;;
        --no-patch)        APPLY_PATCH=0; shift ;;
        --require-patches) REQUIRE_PATCHES=1; shift ;;
        --static)          FORCE_STATIC=1; shift ;;
        --rtmemo)          USE_RTMEMO=1; shift ;;
        -h|--help)         usage ;;
        *)                 usage ;;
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
case "$FTLC_PATH" in /*) ;; *) FTLC_PATH="$PWD/$FTLC_PATH" ;; esac

VER_OUT=$("$FTLC_PATH" --version 2>&1 || true)
VER_LINE=$(printf '%s\n' "$VER_OUT" | head -n 1)
echo "[gdp-ftlc-plugin] host ftlc: $VER_LINE"

# Extract first X.Y.Z semver from `ftlc --version` and compare >= 0.5.9
HOST_SEMVER=$(printf '%s\n' "$VER_LINE" | sed -nE 's/.*([0-9]+\.[0-9]+\.[0-9]+).*/\1/p' | head -n 1)
semver_ge_059() {
    [ -n "$1" ] || return 1
    old_ifs=$IFS; IFS=.; set -- $1; IFS=$old_ifs
    maj=${1:-0}; min=${2:-0}; pat=${3:-0}
    [ "$maj" -gt 0 ] && return 0
    [ "$min" -gt 5 ] && return 0
    [ "$min" -eq 5 ] && [ "$pat" -ge 9 ] && return 0
    return 1
}
if [ -n "$HOST_SEMVER" ]; then
    if ! semver_ge_059 "$HOST_SEMVER"; then
        echo "warning: gdp_plugin.cpp targets FTLC >= 0.5.9 (detected: $HOST_SEMVER)" >&2
    fi
else
    echo "warning: could not parse FTLC version from '$VER_LINE' (expected >= 0.5.9)" >&2
fi

REF_TARGET="${FTLC_REF:-$HOST_SEMVER}"
if [ -z "$FTLC_SRC" ]; then
    if [ -n "$REF_TARGET" ]; then
        FTLC_SRC="/tmp/ftlc-src-$REF_TARGET"
    else
        FTLC_SRC="/tmp/ftlc-src"
    fi
fi

# Fetch FTLC source tree if not already present (tarball matching host version first, then git)
if [ ! -f "$FTLC_SRC/src/unity.cpp" ]; then
    rm -rf "$FTLC_SRC"
    mkdir -p "$FTLC_SRC"
    fetched=0
    if [ -n "$REF_TARGET" ] && command -v curl >/dev/null 2>&1; then
        TAR_URL="https://github.com/rysana-os/ftlc/releases/download/${REF_TARGET}/ftlc-${REF_TARGET}-src.tar.gz"
        TMP_TAR="${FTLC_SRC}.tar.gz"
        echo "[gdp-ftlc-plugin] fetching FTLC ${REF_TARGET} source tarball ..."
        if curl -fsSL "$TAR_URL" -o "$TMP_TAR" 2>/dev/null; then
            if tar -xzf "$TMP_TAR" --strip-components=1 -C "$FTLC_SRC" 2>/dev/null && [ -f "$FTLC_SRC/src/unity.cpp" ]; then
                fetched=1
            fi
        fi
        rm -f "$TMP_TAR"
    fi
    if [ "$fetched" -eq 0 ]; then
        rm -rf "$FTLC_SRC"
        if [ -n "$REF_TARGET" ]; then
            echo "[gdp-ftlc-plugin] cloning rysana-os/ftlc (${REF_TARGET}) into $FTLC_SRC ..."
            if git clone --depth 1 --branch "$REF_TARGET" https://github.com/rysana-os/ftlc.git "$FTLC_SRC" 2>/dev/null; then
                fetched=1
            fi
        fi
    fi
    if [ "$fetched" -eq 0 ]; then
        rm -rf "$FTLC_SRC"
        echo "[gdp-ftlc-plugin] cloning rysana-os/ftlc (default branch) into $FTLC_SRC ..."
        git clone --depth 1 https://github.com/rysana-os/ftlc.git "$FTLC_SRC"
    fi
fi

[ -n "$OUT_BIN" ] || OUT_BIN="$FTLC_SRC/ftlc-plugins"

# Optional version-agnostic semantic enhancements (skip with --no-patch for pure stock FTLC)
if [ "$APPLY_PATCH" -eq 1 ]; then
    if command -v python3 >/dev/null 2>&1 && [ -f "$SCRIPT_DIR/patch_ftlc.py" ]; then
        PATCH_ARGS="--ftlc-src $FTLC_SRC"
        if [ "$REQUIRE_PATCHES" -eq 1 ]; then
            python3 "$SCRIPT_DIR/patch_ftlc.py" --ftlc-src "$FTLC_SRC" --strict
        else
            python3 "$SCRIPT_DIR/patch_ftlc.py" --ftlc-src "$FTLC_SRC"
        fi
    else
        echo "[gdp-ftlc-plugin] python3 unavailable; falling back to reference unified diffs ..." >&2
        for p in \
            "$SCRIPT_DIR/patches/ftlc-0.5.9-compound-loader.patch" \
            "$SCRIPT_DIR/patches/ftlc-0.5.9-c23-import.patch"
        do
            [ -f "$p" ] || continue
            if patch -d "$FTLC_SRC" -p1 --dry-run -s < "$p" >/dev/null 2>&1; then
                patch -d "$FTLC_SRC" -p1 -s < "$p"
            elif [ "$REQUIRE_PATCHES" -eq 1 ]; then
                echo "error: failed to apply $p" >&2
                exit 1
            else
                echo "warning: skipping $(basename "$p") (already applied or upstream changed)" >&2
            fi
        done
    fi
fi

mkdir -p "$FTLC_SRC/plugins/gdp"
cp "$SCRIPT_DIR/gdp_plugin.cpp" "$FTLC_SRC/plugins/gdp/gdp_plugin.cpp"

# Dynamically register upstream stock plugins + gdp plugin (avoids hardcoding stock plugin list)
INC_FILE="$FTLC_SRC/plugins/ftlc_plugins.inc"
if [ ! -f "$INC_FILE" ]; then
    # Extract upstream's default plugin list from plugins/build.sh when available, else discover plugins/*/*.cpp
    if [ -f "$FTLC_SRC/plugins/build.sh" ] && command -v python3 >/dev/null 2>&1; then
        python3 - "$FTLC_SRC" "$INC_FILE" << 'PYEOF'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
inc = pathlib.Path(sys.argv[2])
build_sh = (root / "plugins/build.sh").read_text(encoding="utf-8", errors="ignore")
# Match relative plugin paths like data/json.cpp, sql/sql.cpp, etc. referenced in plugins/build.sh
found = []
for m in re.finditer(r'([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\.cpp)\b', build_sh):
    rel = m.group(1)
    if (root / "plugins" / rel).is_file() and rel not in found and not rel.startswith("gdp/"):
        found.append(rel)
if not found:
    for p in sorted((root / "plugins").glob("*/*.cpp")):
        rel = p.relative_to(root / "plugins").as_posix()
        if not rel.startswith("gdp/"):
            found.append(rel)
inc.write_text("".join(f'#include "{rel}"\n' for rel in found), encoding="utf-8")
PYEOF
    else
        : > "$INC_FILE"
        for p in "$FTLC_SRC"/plugins/*/*.cpp; do
            [ -f "$p" ] || continue
            rel="${p#"$FTLC_SRC/plugins/"}"
            case "$rel" in gdp/*) continue ;; esac
            printf '#include "%s"\n' "$rel" >> "$INC_FILE"
        done
    fi
fi
if ! grep -q '"gdp/gdp_plugin.cpp"' "$INC_FILE"; then
    printf '#include "gdp/gdp_plugin.cpp"\n' >> "$INC_FILE"
fi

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

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64
}

mkdir -p build/gen
"$FTLC_PATH" $flags src/tools/mkembed.cpp -o build/mkembed
build/mkembed src build/gen "$target"
"$FTLC_PATH" $flags -Isrc -Ibuild/gen src/tools/mkimage.cpp -o build/mkimage
build/mkimage build/gen/libimage.bin build/gen/libimage_embed.cpp

# Note: -Wno-discarded-qualifiers -Wno-incompatible-pointer-types avoids spurious mixed C++/C TU
# diagnostics in FTLC 0.6.1 when compiling unity.cpp (-std=c++23) alongside C23 gdp_wired_kernel.c
# (gdp_wired_kernel.c itself compiles with zero warnings under pure -std=c23 -Wall -Wextra -Werror).
compile_plugins() {
    memo_flag=${1:-}
    "$FTLC_PATH" $flags $memo_flag -DFTLC_PLUGINS \
        -Wno-discarded-qualifiers -Wno-incompatible-pointer-types \
        -Isrc -Iplugins -Ibuild/gen -I"$REPO_ROOT/c/include" \
        src/unity.cpp "$REPO_ROOT/c/src/gdp_wired_kernel.c" \
        $link_mode -o "$OUT_BIN"
}

echo "[gdp-ftlc-plugin] compiling ftlc-plugins (${link_mode:-default}) with gdp_plugin.cpp + c/src/gdp_wired_kernel.c ..."
if [ "$USE_RTMEMO" -eq 1 ] && [ -f build/gen/ftlc_src_digest.h ] && [ -d src/tools/train ]; then
    digest=$(cut -d '"' -f 2 build/gen/ftlc_src_digest.h)
    if ! grep -q "rtmemo_digest\[\] = \"$digest\"" build/gen/rtmemo.inc 2>/dev/null; then
        compile_plugins ""
        rm -rf build/rtmemo && mkdir -p build/rtmemo && n=0
        for f in src/tools/train/*.c src/tools/train/*.cpp; do
            [ -f "$f" ] || continue
            case ${f##*/} in "$skip".c | "$skip".cpp) continue ;; esac
            for o in -O0 -O3; do
                n=$((n + 1)) && mkdir -p "build/rtmemo/$n"
                (cd build/rtmemo && FTLC_RTMEMO_RECORD="$PWD/$n" FTLC_NOCACHE=1 "$OUT_BIN" $o "$FTLC_SRC/$f" -o /dev/null)
            done
        done
        build/mkembed --rtmemo build/rtmemo build/gen
    fi
    compile_plugins "-DFTLC_RTMEMO_IMAGE=$(sha256_file build/gen/rtmemo.inc)"
else
    compile_plugins ""
fi

echo "[gdp-ftlc-plugin] registered plugins:"
"$OUT_BIN" --plugins
