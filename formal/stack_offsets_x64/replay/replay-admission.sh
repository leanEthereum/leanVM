#!/usr/bin/env bash
set -euo pipefail
unset CDPATH

project=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)

stub_digest=a383fe100af5c52ec26dbe1efefa26aaef55111e026c76caad752aba6e43324e

if (($# == 0)); then
    check_encoding=0
elif [[ $# == 1 && $1 == --encoding ]]; then
    check_encoding=1
else
    printf 'Usage: %s [--encoding]\n' "$0" >&2
    exit 2
fi

cd -- "$project"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lake build StackOffsetsX64.StubFileBinding
cat > "$work/StubBytes.lean" <<LEAN
import StackOffsetsX64.StubFileBinding

#eval IO.FS.writeBinFile "$work/stub.text" ⟨StackOffsetsX64.Admission.stockStubBytes.toArray⟩
LEAN
lake env lean "$work/StubBytes.lean"
printf '%s  %s\n' "$stub_digest" "$work/stub.text" | sha256sum --check --strict --quiet
printf 'The 555 Lean stub bytes match the pinned linked stub digest.\n'

if ((check_encoding)); then
    if ! grep -qF "let expected := \"$stub_digest\"" cli/AdmissionEncodingReplay.lean; then
        printf 'The encoding replay must use the pinned stub digest.\n' >&2
        exit 1
    fi
    lake exe admission-encoding
fi
