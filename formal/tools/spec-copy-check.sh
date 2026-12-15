#!/usr/bin/env bash
# Checks, with `SpecCopyCheck.lean`, that `stack_offsets_x64`'s copy of the statement's `stackOffsets`, `log2Ceil`
# and `bitLength` (`StackOffsetsX64/StackOffsetsSpec.lean`) holds the statement's kernel declarations, and that
# `stackOffsetsOutcomeUnderSortContracts` and `stackOffsetsReturnsUnderSortContracts` state exactly the golden statement
# that `SpecCopyCheck.lean` writes (`goldenText`).
#
#   bash tools/spec-copy-check.sh FORMAL_DIR
#
# Needs `stack_offsets_x64` built, and `Statement.Keccak` and `Statement.Verifier.Layout` built in `Statement`
# (`lake build Statement.Keccak Statement.Verifier.Layout` there, which builds no generated data). The two projects
# must name one toolchain, since the check loads both projects' compiled modules into one environment.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [ $# != 1 ]; then
  echo "usage: bash tools/spec-copy-check.sh FORMAL_DIR" >&2
  exit 2
fi
formal=$(cd "$1" && pwd)
if ! cmp -s "$formal/Statement/lean-toolchain" "$formal/stack_offsets_x64/lean-toolchain"; then
  echo "error: Statement and stack_offsets_x64 name different toolchains" >&2
  exit 1
fi
cd "$formal/stack_offsets_x64"
project_path=$(lake env printenv LEAN_PATH)
unset LEAN_PATH
lean --run "$here/SpecCopyCheck.lean" same \
  "$formal/Statement/.lake/build/lib/lean:$formal/stack_offsets_x64/.lake/build/lib/lean"
lean --run "$here/SpecCopyCheck.lean" refers "$project_path" StackOffsetsX64.BodySorted \
  StackOffsetsX64.BodySorted.stackOffsetsOutcomeUnderSortContracts \
  StackOffsetsX64.BodySorted.stackOffsetsReturnsUnderSortContracts
