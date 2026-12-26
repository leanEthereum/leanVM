#!/usr/bin/env bash
# Tests the Doppio replay on a small Lake project: it accepts a theorem, and fails on one with `sorry`, one
# with an axiom, one added without the kernel, one that is missing, and an executable that is not the pinned one.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

mkdir "$work/p"
cp "$here/../lean-toolchain" "$work/p/lean-toolchain"
printf 'name = "p"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\n' > "$work/p/lakefile.toml"
cat > "$work/p/P.lean" <<'LEAN'
import Lean.Elab.Command

theorem P.good (a b : Nat) : a + b = b + a := by omega
theorem P.hole : (1 : Nat) = 2 := sorry
axiom P.assumed : (1 : Nat) = 2
theorem P.fromAxiom : (2 : Nat) = 1 := P.assumed.symm

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let src := "set_option debug.skip" ++ "KernelTC true in theorem P.unchecked : (1 : Nat) = 2 := by decide +kernel"
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok stx => elabCommand stx
  | .error e => throwError e
LEAN
(cd "$work/p" && lake build -q)

# `expect STATUS MESSAGE CONSTANT...`
expect() {
  local expected=$1 message=$2 actual=0
  shift 2
  "$here/doppio-replay.sh" --jobs 2 "$work/p" P "$@" > "$work/out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ] || ! grep -qF -- "$message" "$work/out"; then
    cat "$work/out"
    printf '%s: expected exit %s with "%s", got %s\n' "$*" "$expected" "$message" "$actual" >&2
    exit 1
  fi
}

expect 0 "Doppio accepts 2 constants" P.good Nat.add_comm
expect 1 "P.hole: Doppio declines the export" P.hole
expect 1 "P.fromAxiom: Doppio declines the export" P.fromAxiom
expect 1 "P.unchecked: Doppio rejects the export" P.unchecked
expect 1 "P.missing: leanexport fails" P.missing
expect 1 "P.hole: Doppio declines the export" P.good P.hole

mkdir "$work/cache"
printf '#!/bin/sh\nexit 0\n' > "$work/cache/$(sed -n 's/^DOPPIO_SHA256=//p' "$here/doppio-replay.sh")"
chmod +x "$work/cache"/*
DOPPIO_CACHE=$work/cache expect 1 "not the pinned executable" P.hole
echo "doppio replay tests: ok"
