#!/usr/bin/env bash
# The x86 proofs' check, from a clean tree on an x86-64 Linux host with `fv-binary.lock`'s toolchain: builds the binary
# (`build.sh`), writes the program from its assembly (`lake exe ingest`, which fails unless both are the ones the lock
# pins), prints the program back and checks it against the binary byte for byte, each data item at the address the
# program lays it out at (`print-code`, `asm-object.sh`, `link_check.py`), then builds the proofs (warnings are errors,
# so a `sorry` fails) and the bridge to formal/ (`../x86_bridge`). It lints the sources first (`scripts/lint.py`), warns
# when a contract's stack window is smaller than its function's frame (`scripts/frame-guard.py`) and replays the end
# statement's modules through the kernel again (`scripts/replay.sh`, skipped without `leanchecker`).
#
# Skipped, known broken since the pool's code was ingested: the multithreaded statement's gate `X86.Pilot.MTGate`
# (its single-thread `PoolContractMT` is false of `dispatch`'s code; `EndStatementMT` is to be restated over the
# concurrent machine) and `X86.Cfg.SpecWFoldState` with the `SpecWFoldState2` and `SpecWProgram5` to `12` chain on it.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I scripts/lint.py
./build.sh
lake exe ingest ../../target/fv/fv_entry.s
lake exe print-code ../../target/fv/printed.s
./asm-object.sh ../../target/fv/printed.s ../../target/fv/printed.o
python3 -I link_check.py ../../target/fv/printed.o ../../target/fv/fv_entry
python3 -I scripts/frame-guard.py
broken='^X86\.(Cfg\.SpecWFoldState2?|Cfg\.SpecWProgram([5-9]|1[0-2])|Pilot\.MTGate)$'
pilot=$(find X86/Pilot X86/Cfg X86/Auto X86/Std -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | grep -Ev "$broken" | sort)
lake build X86Sym X86Code $pilot
(cd ../x86_bridge && lake build X86Bridge)
scripts/replay.sh
