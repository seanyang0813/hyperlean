#!/usr/bin/env bash
set -euo pipefail

LLVM_PROFDATA=$(command -v llvm-profdata || find "$(rustc --print sysroot)" /usr/bin /usr/lib -name "llvm-profdata*" 2>/dev/null | head -n 1 || true)
if [ -z "$LLVM_PROFDATA" ]; then
    echo "llvm-profdata not found; building standard native release binary" >&2
    RUSTFLAGS="-C target-cpu=native" cargo build --release --locked
    exit 0
fi

CORPUS="${PGO_CORPUS:-}"
PGO_URL="${PGO_URL:-https://github.com/sdiehl/nano-lean/releases/download/pgo-data-2/init.ndjson.gz}"
PGO_SHA256="${PGO_SHA256:-8fd52770281a3416dfd3712a82958a5987cf238bf665c66a56f1b09cd9498c4e}"

TMP_DIR=$(mktemp -d)
trap 'rm -rf "$TMP_DIR"' EXIT

if [ -z "$CORPUS" ] || [ ! -f "$CORPUS" ]; then
    echo "Downloading Lean 4.36.0 Init export for PGO training..." >&2
    curl -sSfL -o "$TMP_DIR/init.ndjson.gz" "$PGO_URL"
    if [ -n "$PGO_SHA256" ] && command -v sha256sum >/dev/null 2>&1; then
        echo "${PGO_SHA256}  $TMP_DIR/init.ndjson.gz" | sha256sum -c - >&2
    fi
    gunzip -c "$TMP_DIR/init.ndjson.gz" > "$TMP_DIR/init.ndjson"
    CORPUS="$TMP_DIR/init.ndjson"
fi

PROF_DIR="$TMP_DIR/prof"
mkdir -p "$PROF_DIR"

RUSTFLAGS="-C target-cpu=native -C profile-generate=$PROF_DIR" cargo build --release --locked
./target/release/hyperlean -j 1 "$CORPUS"
"$LLVM_PROFDATA" merge -o "$TMP_DIR/merged.profdata" "$PROF_DIR"
RUSTFLAGS="-C target-cpu=native -C profile-use=$TMP_DIR/merged.profdata" cargo build --release --locked
