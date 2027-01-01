#!/usr/bin/env bash
# Times three verifiers on the honest proof of each fixture, in one process on one core: `Bridge/rustc_vm/vm` as cargo compiles
# it (`no_std`), the committed assembly of `Bridge/rustc_vm/build.sh` (`asm`, the code the proofs are about: the baseline CPU,
# no SIMD), and the crate `verifier` (`crate`). Before timing, all three must agree on every fixture and on altered
# copies of its proof.
#
# Usage, from anywhere, on a host of the assembly's architecture:
#   run/timing.sh DIR...              # each DIR an export of fixtures, a directory per case holding `bytecode.bin`,
#                                     # `public_input.bin` and `proof.bin`
#   run/timing.sh --hw-clmul DIR...   # the crate and its assembly with the feature `hw-clmul` (`Bridge/rustc_vm/vm/Cargo.toml`),
#                                     # the assembly written by `Bridge/rustc_vm/build.sh --hw-clmul`, not the committed one
#
# Small programs: `formal/Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh DIR`. Aggregation proofs, from
# `formal/lean_vm`: `LEANVM_GUEST_DIFF=DIR/diff LEANVM_GUEST_EXEC=DIR/exec scripts/target/release/guest-export
# --guest-diff` after `cargo build --release --manifest-path scripts/guest-export/Cargo.toml`, the fixtures in
# `DIR/exec`.
#
# `VM_REPS` runs of each verifier (default 50), `VM_CORE` the core they are pinned to (default 2). Needs cargo, clang
# and an objcopy.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project=$(dirname "$here")
features=()
if [[ ${1:-} == --hw-clmul ]]; then
  features=(--features hw-clmul)
  shift
fi
[[ $# -gt 0 ]] || { echo "usage: $0 [--hw-clmul] DIR..." >&2; exit 2; }

machine=$(uname -m)
objcopy=$(command -v llvm-objcopy || command -v objcopy)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [[ ${#features[@]} -gt 0 ]]; then
  "$project/../../Bridge/rustc_vm/build.sh" --hw-clmul "$out/hw-clmul" >/dev/null
  asm=$out/hw-clmul/vm/asm/vm-$machine.s
else
  asm=$project/../../Bridge/rustc_vm/vm/asm/vm-$machine.s
fi
[[ -f $asm ]] || { echo "no assembly for $machine" >&2; exit 2; }

clang -c -o "$out/vm.o" "$asm"
# The entry under another name, and nothing else global: the assembly's `memcpy` and `memset` stay its own.
"$objcopy" --redefine-sym leanvm_verify=leanvm_verify_asm "$out/vm.o"
"$objcopy" --keep-global-symbol=leanvm_verify_asm "$out/vm.o"

# The repository's flags (`.cargo/config.toml`), which `RUSTFLAGS` replaces, then the assembly.
export RUSTFLAGS="-C target-cpu=native --cfg vm_asm -C link-arg=$out/vm.o"
export VM_REPS=${VM_REPS:-50}
cd "$project/../../Bridge/rustc_vm/vm"
cargo build --release --tests --quiet "${features[@]}"
for fixtures in "$@"; do
  echo "== $fixtures"
  VM_FIXTURES=$fixtures cargo test --release --quiet "${features[@]}" -- --nocapture agrees_with_the_deployed_verifier |
    grep 'cases agree'
  VM_FIXTURES=$fixtures taskset -c "${VM_CORE:-2}" cargo test --release --quiet "${features[@]}" -- --ignored --nocapture timing |
    grep -E '^(fixture|total) |^[a-z0-9-]+ +[0-9]+ '
done
