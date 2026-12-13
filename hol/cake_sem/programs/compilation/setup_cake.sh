#!/usr/bin/env bash
# Downloads the CakeML compiler release that matches the CakeML version the
# programs are translated with (see INSTALL.md), links the compiler (cake) and
# puts it in this directory, together with the release's basis_ffi.c. That file
# implements the FFI calls of the basis library, including the raw sockets the
# software switch uses; compile_cake.sh links the compiled programs with it.

set -euo pipefail

CAKEML_VERSION="v3671"
URL="https://github.com/CakeML/cakeml/releases/download/${CAKEML_VERSION}/cake-x64-64.tar.gz"

WORKDIR="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

if command -v curl >/dev/null 2>&1; then
    curl -L --fail -o "$TMP/cake-x64-64.tar.gz" "$URL"
elif command -v wget >/dev/null 2>&1; then
    wget -O "$TMP/cake-x64-64.tar.gz" "$URL"
else
    echo "Error: neither curl nor wget is installed. Install one and re-run." >&2
    exit 1
fi

tar -xzf "$TMP/cake-x64-64.tar.gz" -C "$TMP"
make -C "$TMP/cake-x64-64" cake
cp -f "$TMP/cake-x64-64/cake" "$TMP/cake-x64-64/basis_ffi.c" "$WORKDIR/"
