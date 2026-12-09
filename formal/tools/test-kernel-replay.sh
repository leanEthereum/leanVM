#!/usr/bin/env bash
# Tests `kernel-replay.sh` on two small Lake projects: a clean one, which it must accept, and one
# whose modules add a false theorem with `debug.skipKernelTC` set from text built at elaboration
# time, which `#print axioms` does not show and the replay must reject. Each project has a module
# whose name is a prefix of another's, which `KernelReplay.lean` replays, and modules that
# `leanchecker` replays.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

project() {
  local name=$1 lib
  shift
  mkdir -p "$work/$name"
  cp "$here/../lean-toolchain" "$work/$name/lean-toolchain"
  printf 'name = "%s"\ndefaultTargets = [%s]\n' "$name" "$(printf '"%s", ' "$@" | sed 's/, $//')" \
    > "$work/$name/lakefile.toml"
  for lib in "$@"; do
    mkdir -p "$work/$name/$lib"
    printf '\n[[lean_lib]]\nname = "%s"\nglobs = ["%s", "%s.+"]\n' "$lib" "$lib" "$lib" >> "$work/$name/lakefile.toml"
  done
}

# Writes a module that adds `bad : 1 = 2` unchecked and proves `False` from it, under the
# namespace given as `$2`.
skip_module() {
  cat > "$1" <<LEAN
module
public meta import Lean.Elab.Command

namespace $2

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let src := "set_option debug.skip" ++ "KernelTC true in public theorem bad : (1 : Nat) = 2 := by decide +kernel"
  match Parser.runParserCategory (← getEnv) \`command src with
  | .ok stx => elabCommand stx
  | .error e => throwError e

public theorem useBad : False := absurd bad (by decide)

/-- info: '$2.useBad' does not depend on any axioms -/
#guard_msgs in
#print axioms useBad

end $2
LEAN
}

expect() {
  local expected=$1 name=$2 actual=0
  "$here/kernel-replay.sh" --jobs 2 "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

# `Clean` is a prefix of `Clean.Sub`.
project clean Clean

printf 'module\npublic theorem two : (1 : Nat) + 1 = 2 := by decide\n' > "$work/clean/Clean/Sub.lean"
printf 'module\npublic import Clean.Sub\npublic theorem three : (1 : Nat) + 2 = 3 := by decide\n' \
  > "$work/clean/Clean.lean"
(cd "$work/clean" && lake build -q)
expect 0 clean
grep -Fx "replayed 2 modules" "$work/clean.out"
grep -F "replayed 2 modules (1 of them alone, by KernelReplay.lean)" "$work/clean.out"

# `Skip` is replayed by `leanchecker`; `Prefix` is a prefix of `Prefix.Sub` and is replayed by
# `KernelReplay.lean`.
project skip Skip Prefix

skip_module "$work/skip/Skip.lean" Skip
skip_module "$work/skip/Prefix.lean" Prefix
printf 'module\npublic theorem one : (1 : Nat) = 1 := rfl\n' > "$work/skip/Prefix/Sub.lean"
(cd "$work/skip" && lake build -q)
expect 1 skip
grep -F "the kernel replay rejects Skip:" "$work/skip.out"
grep -F "the kernel replay rejects Prefix:" "$work/skip.out"
grep -F "leanchecker found a problem in Skip" "$work/skip.out"
grep -F "error: Prefix: while replaying declaration '_private.Prefix.0.Prefix.bad._proof_1_1'" "$work/skip.out"
[ "$(grep -c '^(kernel) application type mismatch' "$work/skip.out")" = 2 ]
grep -Fx "error: 2 of 3 modules fail the kernel replay" "$work/skip.out"
if grep -F "rejects Prefix.Sub" "$work/skip.out"; then
  echo "skip: the replay rejects the clean module Prefix.Sub" >&2
  exit 1
fi

# Both projects in one run: each failure counts once, and the clean project still passes.
actual=0
"$here/kernel-replay.sh" --jobs 2 "$work/skip" "$work/clean" > "$work/both.out" 2>&1 || actual=$?
[ "$actual" = 1 ] || { cat "$work/both.out"; echo "both: expected exit 1, got $actual" >&2; exit 1; }
grep -F "$work/clean: replayed 2 modules" "$work/both.out"
grep -Fx "error: 2 of 5 modules fail the kernel replay" "$work/both.out"

# `needs` requires a package named `Kraken`, so its replay must replay Kraken's modules: it fails when
# `.lake/packages/Kraken` is missing, and when no module the project imports lies there.
project kraken Kraken
printf 'module\npublic theorem k : (0 : Nat) = 0 := rfl\n' > "$work/kraken/Kraken.lean"
project needs Needs
printf '\n[[require]]\nname = "Kraken"\npath = "../kraken"\n' >> "$work/needs/lakefile.toml"
printf 'module\npublic theorem n : (2 : Nat) = 2 := rfl\n' > "$work/needs/Needs.lean"
(cd "$work/needs" && lake build -q)
grep -Eq '"name": *"Kraken"' "$work/needs/lake-manifest.json"
expect 1 needs
grep -F "needs/.lake/packages/Kraken/.lake/build/lib/lean does not exist" "$work/needs.out"
mkdir -p "$work/needs/.lake/packages/Kraken/.lake/build/lib/lean"
expect 1 needs
grep -F "no module that the project imports lies in" "$work/needs.out"

# `Up`'s source directory is its parent, as `formal/Statement`'s is: its modules are `Up.*`, with
# their sources in `Up/`.
mkdir -p "$work/Up"
cp "$here/../lean-toolchain" "$work/Up/lean-toolchain"
printf 'name = "up"\ndefaultTargets = ["Up"]\n\n[[lean_lib]]\nname = "Up"\nsrcDir = ".."\nglobs = ["Up.+"]\n' \
  > "$work/Up/lakefile.toml"
printf 'module\npublic theorem u : (3 : Nat) = 3 := rfl\n' > "$work/Up/A.lean"
(cd "$work/Up" && lake build -q)
expect 0 Up
grep -Fx "replayed 1 modules" "$work/Up.out"

actual=0
"$here/kernel-replay.sh" --jobs 0 "$work/clean" > "$work/usage.out" 2>&1 || actual=$?
[ "$actual" = 2 ] || { cat "$work/usage.out"; echo "usage: expected exit 2, got $actual" >&2; exit 1; }
grep -F "usage: kernel-replay.sh" "$work/usage.out"

echo "kernel-replay: all cases behave"
