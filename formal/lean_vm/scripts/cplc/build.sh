#!/bin/bash
# Builds `cplc`, the completeness certificates' generator (development form): `cli/GuestCert.lean`
# without its `main`, the layout walk (`walk.part`, to be replaced by `Guest/Local/Layout`'s), the
# justifications (`wit.part`) and its `main` (`main.part`). Run from `formal/lean_vm`; writes
# `.lake/cplc/cplc`. `.lake/cplc/cplc [j]` prints, per function, the offsets no static fact justifies.
set -e
cd "$(dirname "$0")/../.."
LV=$PWD
OUT=$LV/.lake/cplc
mkdir -p "$OUT"
S=$LV/scripts/cplc
G=$LV/cli/GuestCert.lean
N=$(grep -n "^open GuestCert in" $G | tail -1 | cut -d: -f1)
{ sed -n "1,$((N-1))p" $G; echo; echo "namespace LayoutCheck"; echo "open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec GuestCert"
  cat $S/walk.part; echo "end LayoutCheck"; echo; echo "namespace GuestCert"; echo "open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec"
  cat $S/wit.part; sed '/^open LeanVM.Guest GuestCert in/,$d' $S/main.part; echo "end GuestCert"; echo
  sed -n '/^open LeanVM.Guest GuestCert in/,$p' $S/main.part; } > "$OUT/Cplc.lean"
grep '\.o\.export"$' .lake/build/bin/guest-cert.rsp | grep -v '/GuestCert\.c\.o' > "$OUT/objs.rsp"
lake env lean --root="$OUT" -c "$OUT/Cplc.c" "$OUT/Cplc.lean"
cd "$OUT"
leanc -O3 -c Cplc.c -o Cplc.o
leanc -o cplc Cplc.o @objs.rsp -lLake -lLeanExport -fuse-ld=lld
