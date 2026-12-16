#!/usr/bin/env bash
# Writes formal/Bridge/rustc/asm/transcript-{aarch64,x86_64}.aligns, the alignment directives of the pinned assembly
# that pad zero bytes, which the ingestion reads beside each assembly file. `Proofs/lean_sig_asm`'s zero_aligns.py
# computes them, by assembling the file (it needs clang and llvm-readelf).
#
# Usage, from anywhere: ingest/aligns.sh [--check]
#   --check   write nothing, and fail if a committed file is not what would be written
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
package=$(cd "$here/.." && pwd)
asm=$(cd "$package/../../Bridge/rustc/asm" && pwd)
zero_aligns=$package/../lean_sig_asm/ingest/zero_aligns.py
generated=$(mktemp -d)
trap 'rm -rf "$generated"' EXIT
status=0
for target in aarch64 x86_64; do
  file=$asm/transcript-$target.aligns
  python3 -I "$zero_aligns" "$asm/transcript-$target.s" "$target" |
    sed '1s|Proofs/lean_sig_asm/ingest/wrappers.sh from zero_aligns.py; `wrappers.sh --check`|Proofs/lean_prover_asm/ingest/aligns.sh from zero_aligns.py; `aligns.sh --check`|' \
      >"$generated/transcript-$target.aligns"
  if [ "${1:-}" = --check ]; then
    diff "$generated/transcript-$target.aligns" "$file" || status=1
  else
    cp "$generated/transcript-$target.aligns" "$file"
  fi
done
exit $status
