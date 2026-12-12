#!/usr/bin/env bash
set -euo pipefail
unset CDPATH

if (($# != 0)); then
    printf 'Usage: %s\n' "$0" >&2
    exit 2
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake exe sort-entry-encoding
