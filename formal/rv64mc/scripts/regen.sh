#!/usr/bin/env bash
# Builds the guest from scratch, lifts it with machine-checked's `decompile --to lean --proved` and writes its Lean with
# gen.py, then prints which templates changed.
#
#   scripts/regen.sh [--legacy] [--check] [--elf ELF]
#
# Two images, until the faithful one's end theorems replace the legacy one's:
# - the faithful image (default): guest/, which depends on crates/verifier itself, built in place with an empty target
#   dir; its sha256 goes to imageF.sha256, the ELF to out/canonF.elf and out/genF.elf (the one GenF/Words.lean's check
#   reads), the Lean to Rv64mc/GenF (namespace Rv64mc.GenF, image Rv64mc.GenF.image). No proof imports it yet.
# - the legacy image (--legacy), today's end theorems' image: guest-legacy/, built in a fresh directory under out/ (a
#   copy of its sources and config, the no_std copy of $VERIFIER_SRC, default crates/verifier, with the inline
#   attributes of boundaries.txt, and an empty target dir); its sha256 goes to image.sha256, the ELF to out/canon.elf
#   and out/gen.elf, the Lean to Rv64mc/Gen (namespace Rv64mc.Gen, image Rv64mc.image).
# Either way the ELF is a function of the sources and the config alone.
# --check writes nothing and exits 1 if the ELF's sha256 is not the recorded one or a generated file would change.
# --elf takes an ELF already built instead (it must be linked as the guest's build.rs links it); the sha256 file and the
# canon ELF are then left alone.
# DECOMPILE names the decompile binary (default: the pinned machine-checked's, built by `lake build decompile`).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
check=0
legacy=0
elf=
while [ $# -gt 0 ]; do
  case $1 in
    --check) check=1 ;;
    --legacy) legacy=1 ;;
    --elf) elf=$(realpath "$2"); shift ;;
    *) echo "usage: $0 [--legacy] [--check] [--elf ELF]" >&2; exit 2 ;;
  esac
  shift
done
if [ $legacy = 1 ]; then
  shafile=image.sha256 canon=out/canon.elf gen=out/gen.elf ns=Rv64mc.Gen ins=Rv64mc
else
  shafile=imageF.sha256 canon=out/canonF.elf gen=out/genF.elf ns=Rv64mc.GenF ins=Rv64mc.GenF
fi
gendir=Rv64mc/${ns##*.}
decompile=${DECOMPILE:-$here/.lake/packages/machine-checked/.lake/build/bin/decompile}
[ -x "$decompile" ] || { echo "no decompile at $decompile: run \`lake build decompile\` in $here or set DECOMPILE" >&2; exit 1; }
mkdir -p "$here/out"
tmp=$(mktemp -d "$here/out/regen.XXXXXX")
trap 'rm -rf "${tmp:?}"' EXIT
built=0
if [ -z "$elf" ] && [ $legacy = 1 ]; then
  b=$tmp/guest
  mkdir -p "$b"
  (cd "$here/guest-legacy" && cp -r .cargo Cargo.toml Cargo.lock build.rs link.x rust-toolchain.toml src "$b/")
  "$here/scripts/nostd-verifier.sh" "$b/verifier-nostd" >/dev/null
  # The guest's own rustflags and no others: Cargo merges `target.<cfg>.rustflags` from every config above the build
  # directory and from CARGO_HOME (the repository's adds `-C target-cpu=native`, which changes the code), and the
  # environment variable replaces them all.
  flags=$(python3 -I -c 'import sys, tomllib
c = tomllib.load(open(sys.argv[1], "rb"))
print("\x1f".join(c["target"]["riscv64im-unknown-none-elf"]["rustflags"]))' "$b/.cargo/config.toml")
  (cd "$b" && CARGO_ENCODED_RUSTFLAGS=$flags CARGO_TARGET_DIR=$b/target timeout 1800 cargo build --release 2>&1 | tail -1)
  elf=$tmp/verifier-rv64
  cp "$b/target/riscv64im-unknown-none-elf/release/verifier-rv64" "$elf"
  rm -rf "${b:?}"
  built=1
elif [ -z "$elf" ]; then
  # No rustflags at all: the repository's `.cargo/config.toml` adds `-C target-cpu=native` to every target, which
  # changes the code, and an empty CARGO_ENCODED_RUSTFLAGS replaces every configured rustflag. `--locked`: the
  # dependencies are Cargo.lock's.
  (cd "$here/guest" && CARGO_ENCODED_RUSTFLAGS= CARGO_TARGET_DIR=$tmp/target timeout 1800 \
    cargo build --release --locked 2>&1 | tail -1)
  elf=$tmp/verifier-rv64
  cp "$tmp/target/riscv64im-unknown-none-elf/release/verifier-rv64" "$elf"
  rm -rf "${tmp:?}/target"
  built=1
fi
python3 -I "$here/scripts/check-relocs.py" "$elf"
sha=$(sha256sum "$elf" | cut -d' ' -f1)
echo "image sha256 $sha"
timeout 600 "$decompile" --to lean --proved "$elf" "$tmp/mc" Img >/dev/null
cd "$here"
genpy=(python3 -I scripts/gen.py --ns "$ns" --image-ns "$ins" --lean-elf "$gen")
if [ $check = 1 ]; then
  status=0
  if [ $built = 1 ] && [ "$sha" != "$(cut -d' ' -f1 "$shafile")" ]; then
    echo "the image's sha256 is not $shafile's ($(cut -d' ' -f1 "$shafile"))"
    status=1
  fi
  cmp -s "$elf" "$gen" || { echo "$gen would change"; status=1; }
  "${genpy[@]}" --elf "$elf" --mc "$tmp/mc/Img" --check || status=1
  exit $status
fi
[ -f "$gendir/hashes.tsv" ] && cp "$gendir/hashes.tsv" "$tmp/old-hashes.tsv" || : > "$tmp/old-hashes.tsv"
cp "$elf" "$gen"
if [ $built = 1 ]; then
  cp "$elf" "$canon"
  echo "$sha  verifier-rv64" > "$shafile"
fi
"${genpy[@]}" --elf "$gen" --mc "$tmp/mc/Img"
python3 -I scripts/gen.py --diff "$tmp/old-hashes.tsv" "$gendir/hashes.tsv"
