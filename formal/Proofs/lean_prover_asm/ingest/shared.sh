#!/usr/bin/env bash
# Runs shared.py on both architectures: the transcript assembly's `keccak_f`, `memcpy` and `memset` have the
# instructions of those `Proofs/lean_sig_asm` proves, and its round constants the same bytes.
#
# Usage, from anywhere: ingest/shared.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
asm=$(cd "$here/../../../Bridge/rustc/asm" && pwd)
for target in aarch64 x86_64; do
  python3 -I "$here/shared.py" "$asm/transcript-$target.s" "$asm/signatures-$target.s"
done
