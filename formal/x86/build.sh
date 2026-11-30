#!/usr/bin/env bash
# Builds the binary the x86 proofs are about, `fv_entry` for AVX2 with VPCLMULQDQ and GFNI (the stable prover's x86 lanes
# need both; without them it runs several times slower), at target/fv/fv_entry, on an x86-64 Linux host with a nightly
# toolchain and its `rust-src`: the one `fv-binary.lock` names (`FV_TOOLCHAIN` another of the same `rustc --version`),
# checked. Panics abort at once (no unwinding, no formatting); no auto-vectorization or
# unrolling, so the binary's loops are the source's; static addresses, so a table of function pointers holds the
# functions' addresses; libc called through the PLT, so those calls are direct; no tracing spans; built for size
# but the crates whose speed it needs (the field lanes, the Keccak permutation and GKR, the transcript, the pool); with
# full debug information, which maps the binary back to the source, and which changes the code a little; its paths
# relative, so that the assembly does not depend on where the repository, the toolchain and the crates are.
#
# The binary is linked from rustc's assembly of the whole program after LTO, target/fv/fv_entry.s, which the proofs
# read: rustc's own object can differ from its assembly (it did, in one function's registers). Its mergeable sections
# of constants and strings are made plain (and renamed: LLVM takes `.rodata.cst16` for mergeable), so the linker places each whole and a reference into one stays a section
# and an offset (`link_check.py`). `asm-object.sh` assembles it with rustc's assembler, and rustc's link command
# (target/fv/link-args) links that object in place of rustc's.
set -euo pipefail
cd "$(dirname "$0")/../.."
lock=formal/x86/fv-binary.lock
export FV_TOOLCHAIN=${FV_TOOLCHAIN:-$(sed -n 's/^toolchain //p' $lock)}
want=$(sed -n 's/^rustc //p' $lock)
got=$(rustc +"$FV_TOOLCHAIN" --version)
[ "$got" = "$want" ] || { echo "build.sh: $FV_TOOLCHAIN is $got, $lock wants $want" >&2; exit 1; }

flags=(
  -C target-cpu=haswell -C target-feature=+vpclmulqdq,+gfni
  -C relocation-model=static -C link-arg=-no-pie -Z plt=yes
  -Z unstable-options -C panic=immediate-abort -C force-unwind-tables=no
  -C llvm-args=-vectorize-loops=false -C llvm-args=-vectorize-slp=false
  -C llvm-args=-unroll-threshold=0 -C llvm-args=-unroll-full-max-count=1
  --remap-path-prefix="$PWD=/leanvm" --remap-path-prefix="$(rustc +"$FV_TOOLCHAIN" --print sysroot)=/rustc"
  --remap-path-prefix="${CARGO_HOME:-$HOME/.cargo}=/cargo"
)
small=()
for crate in verifier aggregation isa claims lean_xmss lean_sphincs lean_da fv_entry stable_lean_vm_core stable_pcs; do
  small+=(--config "profile.release.package.$crate.opt-level=\"s\"")
done
mkdir -p target/fv
RUSTFLAGS="${flags[*]}" CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_DEBUG=2 \
  cargo +"$FV_TOOLCHAIN" rustc --release -p fv_entry --bin fv_entry "${small[@]}" \
  --target x86_64-unknown-linux-gnu -Z build-std=std,panic_abort --target-dir target/fv-build \
  -- --emit=asm,link --print "link-args=$PWD/target/fv/link-args"
# rustc's object, its first argument, and the assembly beside it.
object=$(grep -o '"[^"]*\.rcgu\.o"' target/fv/link-args | head -1 | tr -d '"')
sed -E 's/\.section\s+\.rodata\.([^,]*),"aMS?",@progbits,[0-9]+/.section .rodata.plain.\1,"a",@progbits/' \
  "$(dirname "$object")/fv_entry.s" > target/fv/fv_entry.s
# Each label of a data section also a symbol, `__fvd` and the label, so that the binary's symbol table gives every data
# item's address, which `lake exe ingest` lays the data out at; the sections' bytes and relocations are unchanged.
awk '
  $1 == ".section" { n = $2; sub(/,.*/, "", n)
    data = !(n ~ /^\.text/ || n ~ /^\.debug/ || n == ".note.GNU-stack" || n == ".comment") }
  $1 == ".text" { data = 0 }
  $1 == ".data" || $1 == ".bss" { data = 1 }
  { print }
  data && /^[^ \t#][^ \t:]*:/ { l = $0; sub(/:.*/, "", l); labels[++k] = l }
  END { for (i = 1; i <= k; i++) printf "\t.set\t__fvd%s, %s\n", labels[i], labels[i] }
' target/fv/fv_entry.s > target/fv/fv_entry.syms.s
formal/x86/asm-object.sh target/fv/fv_entry.syms.s target/fv/fv_entry.o
link=$(sed -e "s#\"$object\"#\"$PWD/target/fv/fv_entry.o\"#" \
  -e "s#\"-o\" \"[^\"]*\"#\"-o\" \"$PWD/target/fv/fv_entry\"#" target/fv/link-args)
eval "$link"
sha256sum target/fv/fv_entry.s target/fv/fv_entry
