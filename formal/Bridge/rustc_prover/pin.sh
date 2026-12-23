#!/usr/bin/env bash
# Writes the prover pin's generated inputs, which git ignores and Bridge's `ProverAsmStatement` and
# `ProverX64V3ClmulCode` libraries read (`rustcProverX64Inputs`, `rustcProverX64Aligns` in `Bridge/lakefile.toml`): the
# assembly `shim/asm/prover-x86v3clmul.s` (`build.sh`) and the alignment table `ingest/prover-x86_64.aligns`
# (`ingest/wrappers.sh --check`, which also fails when a committed wrapper is stale). A fresh checkout needs them
# before any Lake build of Bridge's default targets. It does nothing when the assembly is the pinned one and the table is
# there.
# Usage, from anywhere: rustc_prover/pin.sh
# Needs rustup, clang and llvm (`build.sh`, `ingest/wrappers.sh`).
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

if (cd "$here" && sha256sum --check --status SHA256SUMS 2> /dev/null) && [[ -f $here/ingest/prover-x86_64.aligns ]]; then
  exit 0
fi
command -v rustup > /dev/null || { echo "pin.sh: the pinned assembly needs rustup (rustc_prover/build.sh)" >&2; exit 1; }
toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$here/rust-toolchain.toml")
rustup toolchain install "$toolchain" --profile minimal --target x86_64-unknown-linux-gnu
"$here/build.sh"
"$here/ingest/wrappers.sh" --check
