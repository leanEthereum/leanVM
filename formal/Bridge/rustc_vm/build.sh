#!/usr/bin/env bash
# The no_std leanVM verifier compiled by rustc to x86-64 and AArch64 assembly. `vm/src/lib.rs` exports `leanvm_verify`.
# `run/check.sh` links the output, byte for byte the same in every checkout.
#
# Usage, from anywhere:
#   rustc_vm/build.sh                  # full vm/asm/*.s and SHA256SUMS
#   rustc_vm/build.sh --pin            # the same, under the name `formal/Bridge/rustc/build.sh` gives it
#   rustc_vm/build.sh --check          # rebuilds twice and checks hashes and committed assembly
#   rustc_vm/build.sh --hw-clmul DIR   # with the crate's feature `hw-clmul` (the carry-less product by `pclmulqdq` or
#                                   # `pmull`, `vm/Cargo.toml`), into DIR/vm/asm/*.s and DIR/SHA256SUMS
#
# Needs rustup with the toolchain of `rust-toolchain.toml` and the two targets below (`rustup target add`).
#
# Plain rustc, not cargo: cargo would apply the repository's `.cargo/config.toml` (`target-cpu=native`). Here the
# crate's metadata is its name, every source path is relative to the repository, the sysroot and the output directory
# are remapped, nothing is incremental, and the target CPU is the baseline. `-C lto=fat` on the static library with one
# codegen unit makes the assembly one module holding exactly what the export reaches. The no_std crate aborts on panic;
# `-C panic=abort` leaves out unwinding tables.
#
# No SIMD or floating-point registers: the no_std targets disable them. Kraken models general-purpose registers only.
# `--hw-clmul` is the exception: its carry-less product is inline assembly on two named SIMD registers
# (`vm/src/field.rs`), which the compiled code otherwise leaves alone, so its output is outside what Kraken models.
# The crate defines `memcpy` and `memset` itself (`vm/src/mem.rs`), so the assembly holds every instruction a
# verification runs. The raw assembly is the artifact (`run/check.sh` assembles it): rustc's own object is not emitted,
# as rustc 1.99.1's object and assembly code generation differ under fat LTO.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../../.." && pwd)

RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$here/rust-toolchain.toml")
export RUSTUP_TOOLCHAIN
unset RUSTC_BOOTSTRAP RUSTC_WRAPPER RUSTFLAGS

# The sources, relative to the repository, copied into both reproducibility check trees.
sources=formal/Bridge/rustc_vm/vm/src

# build SRC OUT [RUSTC_FLAG...]: writes the complete assembly and its hashes.
build() {
  local src=$1 out=$2 deps sysroot target arch cpu arch_flags
  shift 2
  deps=$(mktemp -d)
  sysroot=$(rustc --print sysroot)
  mkdir -p "$out/vm/asm"
  for target in x86_64-unknown-none aarch64-unknown-none-softfloat; do
    arch=${target%%-*}
    arch_flags=()
    case $arch in
      # LLVM 23's `.prefalign` is unsupported by the harness's assembler.
      x86_64) cpu=x86-64 arch_flags=(-C llvm-args=-align-all-functions=4) ;;
      aarch64) cpu=generic ;;
    esac
    (
      cd "$src"
      rustc --edition 2024 --target "$target" -C target-cpu="$cpu" \
        -C opt-level=3 -C codegen-units=1 -C panic=abort -C debuginfo=0 -C debug-assertions=no -C overflow-checks=no \
        --remap-path-prefix="$src/=" --remap-path-prefix="$sysroot=/sysroot" --remap-path-prefix="$deps/=" \
        --remap-path-prefix="$out/vm/asm/=" "${arch_flags[@]}" "$@" \
        --crate-type staticlib --crate-name native_vm -C metadata=native_vm -C lto=fat \
        --emit "link=$deps/libnative_vm-$arch.a,asm=$out/vm/asm/vm-$arch.s" "$sources/lib.rs"
    )
  done
  rm -rf "$deps"
  (
    cd "$out"
    sha256sum vm/asm/vm-{aarch64,x86_64}.s
  ) >"$out/SHA256SUMS"
}

case ${1:-} in
  "" | --pin)
    build "$root" "$here"
    cat "$here/SHA256SUMS"
    ;;
  --hw-clmul)
    [[ $# -eq 2 ]] || { echo "usage: $0 --hw-clmul DIR" >&2; exit 2; }
    mkdir -p "$2"
    out=$(cd "$2" && pwd)
    build "$root" "$out" --cfg 'feature="hw-clmul"'
    cat "$out/SHA256SUMS"
    ;;
  --check)
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    status=0
    # Two checkouts at different depths, each with its own output directory.
    for tree in "$scratch/a" "$scratch/b/deeper/tree"; do
      mkdir -p "$(dirname "$tree/$sources")"
      cp -R "$root/$sources" "$tree/$sources"
      build "$tree" "$tree.artifacts"
      if diff "$here/SHA256SUMS" "$tree.artifacts/SHA256SUMS"; then
        echo "$tree: identical to SHA256SUMS"
      else
        echo "$tree: DIFFERS from SHA256SUMS" >&2
        status=1
      fi
      if ! diff -r "$here/vm/asm" "$tree.artifacts/vm/asm"; then
        echo "$tree/vm/asm: DIFFERS from committed assembly" >&2
        status=1
      fi
    done
    exit $status
    ;;
  *)
    echo "usage: $0 [--check | --pin | --hw-clmul DIR]" >&2
    exit 2
    ;;
esac
