#!/usr/bin/env bash
# The `x86v3clmul` tier of the prover compiled to x86-64 assembly: `shim/src/lib.rs` exports `leanvm_prover_prove` and
# `leanvm_prover_execute`, over the tier's `cpu::prove` and `cpu::execute`.
#
# Usage, from anywhere:
#   rustc_prover/build.sh            # shim/asm/prover-x86v3clmul.s and SHA256SUMS
#   rustc_prover/build.sh --check    # rebuilds twice and checks the hashes, and the assembly if it is there
#   rustc_prover/build.sh --undefined  # the symbols the assembly calls and does not define (needs clang)
#
# Needs rustup with the toolchain of `rust-toolchain.toml` and the crates of `Cargo.lock` in cargo's registry.
#
# Cargo, as the release does, with the release's flags: the bindings' x86-64 baseline (`bindings/.cargo/config.toml`)
# and `scripts/tier-rustc`, which adds the tier's target features to the tier's crates (`crates/tiers/generate.sh`).
# `CARGO_ENCODED_RUSTFLAGS` replaces the repository's `.cargo/config.toml` (`target-cpu=native`); with `--target`,
# it leaves out build scripts. The release profile differs from the workspace's in one point, fat LTO, which with one
# codegen unit makes the assembly one module holding exactly what the exports reach, the standard library included.
# The repository's workspace, with the shim its one member, is staged in a scratch directory with links to `crates` and
# `scripts`: cargo hashes a package inside the workspace by its relative path, and one outside by its absolute path,
# which would change every symbol's hash with the checkout's path. Every source path is remapped, the target directory
# is new, nothing is incremental.
#
# The assembly is over the repository's 1 MiB file limit, so it is not committed: `SHA256SUMS` pins it, and this script
# writes it before use.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../../.." && pwd)

RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$here/rust-toolchain.toml")
export RUSTUP_TOOLCHAIN
unset RUSTC_BOOTSTRAP RUSTC_WRAPPER RUSTFLAGS CARGO_BUILD_RUSTFLAGS CARGO_INCREMENTAL CARGO_TARGET_DIR
target=x86_64-unknown-linux-gnu
asm=shim/asm/prover-x86v3clmul.s

# The sources, relative to the repository, copied into both reproducibility check trees.
sources=(Cargo.toml crates scripts/tier-rustc formal/Bridge/rustc_prover/Cargo.lock
  formal/Bridge/rustc_prover/shim/Cargo.toml formal/Bridge/rustc_prover/shim/src)

# build ROOT OUT: compiles ROOT's shim, writes OUT/$asm and OUT/SHA256SUMS.
build() {
  local src=$1 out=$2 tmp ws sysroot registry flags
  tmp=$(mktemp -d)
  ws=$tmp/ws
  mkdir -p "$ws/scripts" "$out/shim/asm"
  awk '/^members = \[/ { print "members = [\"shim\"]"; skip = 1; next } skip && /^\]/ { skip = 0; next } !skip' \
    "$src/Cargo.toml" >"$ws/Cargo.toml"
  cp "$src/formal/Bridge/rustc_prover/Cargo.lock" "$ws/"
  ln -s "$src/formal/Bridge/rustc_prover/shim" "$ws/shim"
  ln -s "$src/crates" "$ws/crates"
  ln -s "$src/scripts/tier-rustc" "$ws/scripts/tier-rustc"
  sysroot=$(rustc --print sysroot)
  registry=${CARGO_HOME:-$HOME/.cargo}/registry/src
  flags=(-C target-cpu=x86-64 -C target-feature=+avx2,+pclmulqdq -C debuginfo=0
    # LLVM 23's `.prefalign` is unsupported by the harness's assembler.
    -C llvm-args=-align-all-functions=4
    --remap-path-prefix="$ws/=" --remap-path-prefix="$sysroot=/sysroot" --remap-path-prefix="$registry/=/registry/"
    --remap-path-prefix="$tmp/=" --remap-path-prefix="$out/shim/asm/=")
  (
    # From the stage, by the link's path: cargo would resolve a working directory's links and find the checkout's
    # `Cargo.toml` instead.
    cd "$ws"
    # The one step that reads the network: the registry holds the locked crates, and the build below is offline.
    cargo fetch --quiet --locked --target "$target" --manifest-path "$ws/shim/Cargo.toml"
    CARGO_ENCODED_RUSTFLAGS=$(IFS=$'\x1f'; echo "${flags[*]}") CARGO_TARGET_DIR=$tmp/target \
      RUSTC_WRAPPER=$ws/scripts/tier-rustc CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=fat \
      cargo rustc --quiet --release --locked --offline --target "$target" --manifest-path "$ws/shim/Cargo.toml" --lib \
      -- --emit "asm=$out/$asm"
  )
  rm -rf "$tmp"
  (cd "$out" && sha256sum "$asm") >"$out/SHA256SUMS"
}

case ${1:-} in
  "")
    build "$root" "$here"
    cat "$here/SHA256SUMS"
    ;;
  --undefined)
    # The symbols the assembled object leaves undefined.
    obj=$(mktemp)
    trap 'rm -f "$obj"' EXIT
    clang --target=$target -c -o "$obj" "$here/$asm"
    nm -u "$obj" | awk '{ print $2 }'
    ;;
  --check)
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    status=0
    # Two checkouts at different depths, each with its own output directory.
    for tree in "$scratch/a" "$scratch/b/deeper/tree"; do
      for s in "${sources[@]}"; do
        mkdir -p "$(dirname "$tree/$s")"
        cp -R "$root/$s" "$tree/$s"
      done
      build "$tree" "$tree.artifacts"
      if diff "$here/SHA256SUMS" "$tree.artifacts/SHA256SUMS"; then
        echo "$tree: identical to SHA256SUMS"
      else
        echo "$tree: DIFFERS from SHA256SUMS" >&2
        status=1
      fi
      if [[ -f $here/$asm ]] && ! cmp -s "$here/$asm" "$tree.artifacts/$asm"; then
        echo "$tree/$asm: DIFFERS from $here/$asm" >&2
        status=1
      fi
    done
    exit $status
    ;;
  *)
    echo "usage: $0 [--check | --undefined]" >&2
    exit 2
    ;;
esac
