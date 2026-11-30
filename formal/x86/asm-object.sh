#!/usr/bin/env bash
# asm-object.sh ASM OBJECT: assemble AT&T assembly with rustc's own LLVM assembler (a `global_asm!` of the file, by
# `fv-binary.lock`'s toolchain or `FV_TOOLCHAIN`), for the CPU `build.sh` builds for, whose features choose the
# alignment padding's nops: rustc's assembly of `fv_entry` for `build.sh`, a program Kraken printed for `link_check.py`.
set -euo pipefail
asm=$(realpath "$1")
toolchain=${FV_TOOLCHAIN:-$(sed -n 's/^toolchain //p' "$(dirname "$0")/fv-binary.lock")}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
printf '#![no_std]\ncore::arch::global_asm!(include_str!("%s"), options(att_syntax, raw));\n' "$asm" > "$tmp/lib.rs"
rustc +"$toolchain" --edition 2024 --crate-type=lib --emit=obj -A bad_asm_style --target x86_64-unknown-linux-gnu \
  -C target-cpu=haswell -C target-feature=+vpclmulqdq,+gfni -o "$2" "$tmp/lib.rs"
