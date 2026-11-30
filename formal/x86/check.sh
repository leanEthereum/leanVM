#!/usr/bin/env bash
# The x86 proofs' check, from a clean tree on an x86-64 Linux host with `fv-binary.lock`'s toolchain: builds the binary
# (`build.sh`), writes the program from its assembly (`lake exe ingest`, which fails unless both are the ones the lock
# pins), prints the program back and checks it against the binary byte for byte, each data item at the address the
# program lays it out at (`print-code`, `asm-object.sh`, `link_check.py`), then builds the proofs (warnings are errors,
# so a `sorry` fails).
set -euo pipefail
cd "$(dirname "$0")"
./build.sh
lake exe ingest ../../target/fv/fv_entry.s
lake exe print-code ../../target/fv/printed.s
./asm-object.sh ../../target/fv/printed.s ../../target/fv/printed.o
python3 -I link_check.py ../../target/fv/printed.o ../../target/fv/fv_entry
lake build X86Sym X86Code X86Pilot
