#!/bin/sh
# Complete a py-lean-pq source distribution built by `maturin sdist`:
#
# - guests/lean_ethereum.compiled and guests/lean_ethereum.digest: maturin packages each path
#   dependency's crate directory, but the `aggregation` crate also compiles in the guest from the
#   repository root. The compiled guest is the Lean back end's output, which `aggregation`'s build
#   script takes as is in a tree without `formal/Proofs/lean_vm`, so pip builds the sdist without
#   Lean. It is the file LEANVM_GUEST_ARTIFACT names, else the checkout's
#   guests/lean_ethereum.compiled, written from this tree by
#   formal/Proofs/lean_vm/scripts/guest-artifact (a build of `aggregation` leaves it there).
# - .cargo/config.toml, a copy of bindings/.cargo/config.toml: the portable x86_64 baseline with
#   AVX2 and PCLMULQDQ, without which a wheel built from the sdist has neither and proves slowly.
#   At the sdist's root, it applies to the build that pip runs there.
# - crates/tiers' manifests, whose [lib] sections maturin drops: their sources lie
#   outside them.
# - formal/Bridge/rustc/{SHA256SUMS,asm/signatures-*.s,asm/wrapper-*.s,asm/xmss-wrapper-*.s}:
#   bindings/proved_sphincs/build.rs assembles and verifies the proved Linux leanSPHINCS and
#   leanXMSS assembly and their wrappers from these files.
# - formal/Bridge/rustc_vm/{SHA256SUMS,vm/asm/vm-*.s}: bindings/proved_vm/build.rs assembles and
#   verifies the proved Linux leanVM verifier assembly from these files.
# - rust-toolchain.toml, with the channel of bindings/python/rust-toolchain.toml, rustup's minimal
#   profile and only the llvm-tools component: pip builds from the sdist's root, and build.rs takes
#   llvm-objcopy from llvm-tools, which this file makes rustup install, without the tools that only
#   development uses (rustfmt, clippy).
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: $0 SDIST" >&2
    exit 64
fi

sdist=$(CDPATH= cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")
repo_dir=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
guest=${LEANVM_GUEST_ARTIFACT:-$repo_dir/guests/lean_ethereum.compiled}
if [ ! -f "$guest" ]; then
    echo "$0: no compiled guest at $guest: build \`aggregation\` first, or set LEANVM_GUEST_ARTIFACT" >&2
    exit 1
fi
name=$(basename -- "$sdist" .tar.gz)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

tar -xzf "$sdist" -C "$work"
test -f "$work/$name/PKG-INFO"
test -f "$work/$name/crates/aggregation/src/guest.rs"
test ! -e "$work/$name/formal/Proofs/lean_vm"
mkdir -p "$work/$name/guests"
cp "$guest" "$work/$name/guests/lean_ethereum.compiled"
cp "$repo_dir/guests/lean_ethereum.digest" "$work/$name/guests/"
mkdir -p "$work/$name/.cargo"
cp "$repo_dir/bindings/.cargo/config.toml" "$work/$name/.cargo/"
for file in $(cd "$repo_dir" && find crates/tiers -name Cargo.toml); do
    cp "$repo_dir/$file" "$work/$name/$file"
done
channel=$(sed -n 's/^channel = //p' "$repo_dir/bindings/python/rust-toolchain.toml")
test -n "$channel"
printf '[toolchain]\nchannel = %s\nprofile = "minimal"\ncomponents = ["llvm-tools"]\n' "$channel" \
    > "$work/$name/rust-toolchain.toml"
mkdir -p "$work/$name/formal/Bridge/rustc/asm"
cp "$repo_dir/formal/Bridge/rustc/SHA256SUMS" "$work/$name/formal/Bridge/rustc/"
cp "$repo_dir/formal/Bridge/rustc/asm/signatures-x86_64.s" \
   "$repo_dir/formal/Bridge/rustc/asm/signatures-aarch64.s" \
   "$repo_dir/formal/Bridge/rustc/asm/wrapper-x86_64.s" \
   "$repo_dir/formal/Bridge/rustc/asm/wrapper-aarch64.s" \
   "$repo_dir/formal/Bridge/rustc/asm/xmss-wrapper-x86_64.s" \
   "$repo_dir/formal/Bridge/rustc/asm/xmss-wrapper-aarch64.s" \
   "$work/$name/formal/Bridge/rustc/asm/"
mkdir -p "$work/$name/formal/Bridge/rustc_vm/vm/asm"
cp "$repo_dir/formal/Bridge/rustc_vm/SHA256SUMS" "$work/$name/formal/Bridge/rustc_vm/"
cp "$repo_dir/formal/Bridge/rustc_vm/vm/asm/vm-x86_64.s" \
   "$repo_dir/formal/Bridge/rustc_vm/vm/asm/vm-aarch64.s" \
   "$work/$name/formal/Bridge/rustc_vm/vm/asm/"
tar -czf "$sdist" -C "$work" "$name"
echo "completed $sdist"
