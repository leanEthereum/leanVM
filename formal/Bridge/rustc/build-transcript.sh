#!/usr/bin/env bash
# The prover's Fiat-Shamir state compiled by rustc to x86-64 and AArch64 assembly: `transcript.rs` exports
# `transcript_new`, `transcript_observe`, `transcript_sample` and `transcript_absorb_nonce` in one fat-LTO module with
# `keccak256::keccak_f` and the `memcpy` and `memset` of `mem.rs`. The output is byte for byte the same in every
# checkout, and `SHA256SUMS-transcript` pins it.
#
# Usage, from anywhere:
#   rustc/build-transcript.sh            # writes asm/transcript-*.s, and fails if it is not the assembly SHA256SUMS-transcript pins
#   rustc/build-transcript.sh --check    # rebuilds in two fresh trees and checks against SHA256SUMS-transcript (and asm/, if present)
#   rustc/build-transcript.sh --pin      # writes asm/transcript-*.s and SHA256SUMS-transcript: after a change that moves the assembly, with the proofs
#
# The compiler, its targets and its flags are those of `build.sh`, which says why each is there: the toolchain of
# `rust-toolchain.toml`, plain rustc, every crate's metadata its name, every path remapped, the baseline CPU without
# SIMD or floating-point registers. The two scripts share `asm/`: each writes and compares its own files there.
#
# One flag more, on the entry crate alone: `-Z inline-mir=no`, an unstable option of the pinned compiler, which
# `RUSTC_BOOTSTRAP=1` lets it take. rustc's MIR inliner otherwise copies `keccak256::keccak_f` into each caller of this
# crate, and the Keccak-f proofs of `formal/Proofs/lean_sig_asm` are about the function. `transcript_keccak_f` is the second
# caller that keeps LLVM from doing the same. Without the MIR inliner `keccak_f` is a function of its own here, with
# the instructions of the one in `asm/signatures-*.s` (`Proofs/lean_prover_asm/ingest/shared.py` compares them).
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../../.." && pwd)

RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$here/rust-toolchain.toml")
export RUSTUP_TOOLCHAIN
unset RUSTC_BOOTSTRAP RUSTC_WRAPPER RUSTFLAGS

# Sources relative to the repository, copied into both reproducibility check trees.
sources=(crates/keccak256/src crates/fiat_shamir_prover/src/state.rs formal/Bridge/rustc/mem.rs formal/Bridge/rustc/transcript.rs)

# build SRC OUT: writes the transcript's assembly and its hashes.
build() {
  local src=$1 out=$2 deps sysroot asm target arch cpu
  local targets flags arch_flags
  deps=$(mktemp -d)
  sysroot=$(rustc --print sysroot)
  asm=$out/asm
  targets=(x86_64-unknown-linux-musl aarch64-unknown-linux-musl)
  mkdir -p "$asm"
  for target in "${targets[@]}"; do
    arch=${target%%-*}
    arch_flags=()
    case $arch in
      x86_64) cpu=x86-64 arch_flags=(-C llvm-args=-align-all-functions=4 -C target-feature=-sse,-sse2) ;;
      aarch64) cpu=generic arch_flags=(-C target-feature=-neon) ;;
    esac
    flags=(
      --edition 2024 --target "$target" -C target-cpu="$cpu"
      -C opt-level=3 -C codegen-units=1 -C panic=abort -C debuginfo=0 -C debug-assertions=no -C overflow-checks=no
      --remap-path-prefix="$src/=" --remap-path-prefix="$sysroot=/sysroot" --remap-path-prefix="$deps/=" --remap-path-prefix="$asm/="
      "${arch_flags[@]}"
    )
    (
      cd "$src"
      mkdir -p "$deps/$target"
      flags+=(-L dependency="$deps/$target" --out-dir "$deps/$target")
      rustc "${flags[@]}" --crate-type rlib --crate-name keccak256 -C metadata=keccak256 crates/keccak256/src/lib.rs
      RUSTC_BOOTSTRAP=1 rustc "${flags[@]}" -Z inline-mir=no \
        --crate-type staticlib --crate-name transcript -C metadata=transcript -C lto=fat \
        --extern "keccak256=$deps/$target/libkeccak256.rlib" \
        --emit "link=$deps/$target/libtranscript.a,asm=$asm/transcript-$arch.s" formal/Bridge/rustc/transcript.rs
    )
  done
  rm -rf "$deps"
  (
    cd "$out"
    sha256sum asm/transcript-{aarch64,x86_64}.s
  ) >"$out/SHA256SUMS-transcript"
}

# matches_pin OUT WHAT: OUT's hashes are SHA256SUMS-transcript's.
matches_pin() {
  if diff "$here/SHA256SUMS-transcript" "$1/SHA256SUMS-transcript" >&2; then
    return 0
  fi
  echo "$2: the assembly is not the one SHA256SUMS-transcript pins (above: pinned <, built >)." >&2
  echo "The proofs are about the pinned assembly. After an intentional change, run build-transcript.sh --pin" >&2
  echo "and update the proofs together." >&2
  return 1
}

case ${1:-} in
  "" | --pin)
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    build "$root" "$scratch"
    if [ "${1:-}" = --pin ]; then
      cp "$scratch/SHA256SUMS-transcript" "$here/SHA256SUMS-transcript"
    else
      matches_pin "$scratch" "$root"
    fi
    mkdir -p "$here/asm"
    cp "$scratch"/asm/*.s "$here/asm/"
    cat "$here/SHA256SUMS-transcript"
    ;;
  --check)
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    status=0
    # Two checkouts at different depths, each with its own output directory.
    for tree in "$scratch/a" "$scratch/b/deeper/tree"; do
      for path in "${sources[@]}"; do
        mkdir -p "$(dirname "$tree/$path")"
        cp -R "$root/$path" "$tree/$path"
      done
      build "$tree" "$tree.artifacts"
      if matches_pin "$tree.artifacts" "$tree"; then
        echo "$tree: identical to SHA256SUMS-transcript"
      else
        status=1
      fi
      if [ -d "$here/asm" ]; then
        for built in "$tree.artifacts"/asm/*.s; do
          if ! diff "$here/asm/${built##*/}" "$built"; then
            echo "$tree/asm: DIFFERS from committed assembly" >&2
            status=1
          fi
        done
      fi
    done
    exit $status
    ;;
  *)
    echo "usage: $0 [--check | --pin]" >&2
    exit 2
    ;;
esac
