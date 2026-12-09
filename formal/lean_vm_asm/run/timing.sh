#!/usr/bin/env bash
# Times three verifiers on the honest proof of each fixture, in one process on one core: `rustc/vm` as cargo compiles
# it (`no_std`), the committed assembly of `rustc/build.sh` (`asm`, the code the proofs are about: the baseline CPU,
# no SIMD), and the crate `verifier` (`crate`). Before timing, all three must agree on every fixture and on altered
# copies of its proof.
#
# Usage, from anywhere, on a host of the assembly's architecture:
#   run/timing.sh DIR...      # each DIR an export of fixtures, a directory per case holding `bytecode.bin`,
#                             # `public_input.bin` and `proof.bin`
#
# Small programs: `formal/lean_vm/scripts/export-verifier-fixtures-rust.sh DIR`. Aggregation proofs, from
# `formal/lean_vm`: `LEANVM_GUEST_DIFF=DIR/diff LEANVM_GUEST_EXEC=DIR/exec scripts/target/release/guest-export
# --guest-diff` after `cargo build --release --manifest-path scripts/guest-export/Cargo.toml`, the fixtures in
# `DIR/exec`.
#
# `VM_REPS` runs of each verifier (default 50), `VM_CORE` the core they are pinned to (default 2). Needs cargo, clang
# and an objcopy.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project=$(dirname "$here")
[[ $# -gt 0 ]] || { echo "usage: $0 DIR..." >&2; exit 2; }

machine=$(uname -m)
asm=$project/rustc/vm/asm/vm-$machine.s
[[ -f $asm ]] || { echo "no assembly for $machine" >&2; exit 2; }
objcopy=$(command -v llvm-objcopy || command -v objcopy)

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
clang -c -o "$out/vm.o" "$asm"
# The entry under another name, and nothing else global: the assembly's `memcpy` and `memset` stay its own.
"$objcopy" --redefine-sym leanvm_verify=leanvm_verify_asm --keep-global-symbol=leanvm_verify_asm "$out/vm.o"

# The repository's flags (`.cargo/config.toml`), which `RUSTFLAGS` replaces, then the assembly.
export RUSTFLAGS="-C target-cpu=native --cfg vm_asm -C link-arg=$out/vm.o"
export VM_REPS=${VM_REPS:-50}
cd "$project/rustc/vm"
cargo build --release --tests --quiet
for fixtures in "$@"; do
  echo "== $fixtures"
  VM_FIXTURES=$fixtures cargo test --release --quiet -- --nocapture agrees_with_the_deployed_verifier | grep 'cases agree'
  VM_FIXTURES=$fixtures taskset -c "${VM_CORE:-2}" cargo test --release --quiet -- --ignored --nocapture timing |
    grep -E '^(fixture|total) |^[a-z0-9-]+ +[0-9]+ '
done
