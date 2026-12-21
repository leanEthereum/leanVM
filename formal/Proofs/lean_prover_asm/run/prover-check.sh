#!/usr/bin/env bash
# The prover transcript's checks on its known answers and its end theorems:
#   1. `check-transcript-kat`: the statement's steps and the layout of `StateBytes` on the committed
#      known answers (`scripts/transcript_kat.txt`), with the summary line this script expects.
#   2. The build of the end theorems and the witnesses (`ProverAsm`, `ProverAsmWitness`).
#   3. For x86-64 and AArch64: Lean prints the axioms of the root theorems
#      (`ProverAsm.Transcript.{X64,Arm}.theorems_hold`), of the contract and the two end lemmas of
#      each entry point (`NativeRustcProver{X64,Arm}.Transcript.*_{spec,correct,confined}`) and of
#      the witnesses (`ProverAsm.Witness.{X64,Arm}.*_hypotheses_hold_together`, `theorems_apply`,
#      `ProverAsm.Witness.stateBytes_exists`), requiring `[propext, Classical.choice, Quot.sound]`
#      of each, by name (`[propext]` of `stateBytes_exists`), and no other axiom line.
#
# No prover and no binding links these entry points (`TCB.md`), so no step here links a file. The
# pinned assembly runs on the known answers in `empirical-check.sh`, which links it with a test driver.
#
# Not here: `scripts/transcript-kat.sh --check`, that the known answers are what the crate prints. It
# compiles `crates/fiat_shamir_prover/src/state.rs`, a split of the prover's state that this tree does
# not have (`formal/check-all.sh`, `lean_prover_asm`, says why).
#
# Usage: formal/Proofs/lean_prover_asm/run/prover-check.sh
# `LAKE_BUILD` overrides the build command (default `lake build`), run from `formal/Proofs/lean_prover_asm`.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
read -ra lake_build <<<"${LAKE_BUILD:-lake build}"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "=== 1. check-transcript-kat ==="
(cd "$pkg" && "${lake_build[@]}" check-transcript-kat)
"$pkg/.lake/build/bin/check-transcript-kat" "$pkg/scripts/transcript_kat.txt" | tee "$tmp/kat.log"
expected="summary: 82 lines checked, 0 mismatches"
if [[ "$(tail -n 1 "$tmp/kat.log")" != "$expected" ]]; then
  echo "ERROR: check-transcript-kat's last line is not: $expected" >&2
  exit 1
fi

echo "=== 2. Build the end theorems and the witnesses ==="
(cd "$pkg" && "${lake_build[@]}" ProverAsm ProverAsmWitness)

# check_axioms ARCH: Lean reports the expected axioms for each theorem of ARCH named below, and
# for nothing else.
check_axioms() {
  local arch=$1 lean_file="$tmp/axioms_$1.lean" log_file="$tmp/axioms_$1.log" name entry want
  local names=("ProverAsm.Transcript.$arch.theorems_hold")
  for entry in new observe sample absorb_nonce; do
    names+=("NativeRustcProver$arch.Transcript.${entry}_spec" "NativeRustcProver$arch.Transcript.${entry}_correct"
      "NativeRustcProver$arch.Transcript.${entry}_confined" "ProverAsm.Witness.$arch.${entry}_hypotheses_hold_together")
  done
  names+=("ProverAsm.Witness.$arch.theorems_apply" ProverAsm.Witness.stateBytes_exists)
  {
    printf 'import %s\n' "ProverAsm.Transcript.$arch" "ProverAsm.Witness.$arch" ProverAsm.Witness.Layout
    printf '#print axioms %s\n' "${names[@]}"
  } >"$lean_file"
  (cd "$pkg" && lake env lean "$lean_file") | tee "$log_file"
  for name in "${names[@]}"; do
    want='[propext, Classical.choice, Quot.sound]'
    [[ $name != ProverAsm.Witness.stateBytes_exists ]] || want='[propext]'
    if ! grep -qF "'$name' depends on axioms: $want" "$log_file"; then
      echo "ERROR: $arch: no \`$name\` on $want" >&2
      exit 1
    fi
  done
  if [[ "$(grep -c 'axiom' "$log_file")" -ne ${#names[@]} ]]; then
    echo "ERROR: $arch: axiom lines other than those of ${names[*]}" >&2
    exit 1
  fi
}

for arch in X64 Arm; do
  echo "=== 3. $arch: the axioms of the end theorems and the witnesses ==="
  check_axioms "$arch"
done

echo "=== Prover transcript checks passed ==="
