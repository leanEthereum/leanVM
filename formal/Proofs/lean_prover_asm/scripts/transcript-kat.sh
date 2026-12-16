#!/usr/bin/env bash
# The known answers of the prover's transcript: the steps `transcript-kat` takes on `crates/fiat_shamir_prover`'s
# state and the bytes each leaves (`transcript-kat/src/main.rs` gives the lines), which `check-transcript-kat` runs
# the Lean specification on.
#
# Usage, from anywhere:
#   scripts/transcript-kat.sh            # writes transcript_kat.txt
#   scripts/transcript-kat.sh --check    # fails unless transcript_kat.txt is what the crate prints
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
vectors=$here/transcript_kat.txt

print() {
  cargo run --release --quiet --locked --manifest-path "$here/Cargo.toml" -p transcript-kat
}

case ${1:-} in
  "") print > "$vectors" ;;
  --check)
    print | diff -u "$vectors" - > /dev/null || {
      echo "transcript_kat.txt is not what crates/fiat_shamir_prover prints: run scripts/transcript-kat.sh" >&2
      exit 1
    }
    ;;
  *) echo "usage: scripts/transcript-kat.sh [--check]" >&2; exit 2 ;;
esac
