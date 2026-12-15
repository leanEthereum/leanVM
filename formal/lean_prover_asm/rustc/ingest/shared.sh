#!/usr/bin/env bash
# Runs shared.py on both architectures: the transcript assembly's `keccak_f`, `memcpy` and `memset` have the
# instructions of those `formal/lean_sig_asm` proves, and its round constants the same bytes.
#
# Usage, from anywhere: rustc/ingest/shared.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
package=$(cd "$here/../.." && pwd)
for target in aarch64 x86_64; do
  python3 -I "$here/shared.py" "$package/rustc/asm/transcript-$target.s" \
    "$package/../lean_sig_asm/rustc/asm/signatures-$target.s"
done
