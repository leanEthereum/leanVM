#!/usr/bin/env bash
# Tests the kernel replay's import visibility, unchecked declarations and split module data
# on small Lake projects.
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
project clean Clean Legacy

printf 'module\npublic def hiddenReplayValue : Nat := 7\n' > "$work/clean/Clean/Sub.lean"
printf 'module\nimport all Clean.Sub\ntheorem allReadsHidden : hiddenReplayValue = 7 := rfl\n' \
  > "$work/clean/Clean/All.lean"
printf 'module\npublic import Clean.Sub\npublic theorem three : (1 : Nat) + 2 = 3 := by decide\n' \
  > "$work/clean/Clean.lean"
printf 'allowNonModules = true\n' >> "$work/clean/lakefile.toml"
printf 'import Clean.Sub\ntheorem legacyReadsHidden : hiddenReplayValue = 7 := rfl\n' \
  > "$work/clean/Legacy.lean"
(cd "$work/clean" && lake build -q)
expect 0 clean
grep -Fx "replayed 4 modules" "$work/clean.out"
[ "$(grep -c $'^replay\t' "$work/clean.out")" = 4 ]
for module in Clean Clean.Sub Clean.All Legacy; do
  awk -F '\t' -v project="$work/clean" -v module="$module" '
    $1 == "replay" && $2 == project && $3 == module && $4 ~ /^[0-9]+$/ && $5 == "ok" { count++ }
    END { exit count != 1 }
  ' "$work/clean.out"
done

# Prefix.Sub must pass independently of Prefix. The ordinary importer cannot unfold Clean.Sub's definition.
project skip Skip Prefix
printf '\n[[require]]\nname = "clean"\npath = "../clean"\n' >> "$work/skip/lakefile.toml"
cat > "$work/skip/Skip/Ordinary.lean" <<'LEAN'
module
import Clean.Sub
public meta import Lean.Elab.Command

open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let name := `mustNotUnfoldHidden
  let nat := mkConst ``Nat
  let x := mkConst ``hiddenReplayValue
  let u := [Level.succ Level.zero]
  addDecl <| .thmDecl {
    name := name
    levelParams := []
    all := [name]
    type := mkApp3 (mkConst ``Eq u) nat x (mkNatLit 7)
    value := mkApp2 (mkConst ``Eq.refl u) nat x
  }
LEAN

skip_module "$work/skip/Skip.lean" Skip
skip_module "$work/skip/Prefix.lean" Prefix
printf 'module\npublic theorem one : (1 : Nat) = 1 := rfl\n' > "$work/skip/Prefix/Sub.lean"
(cd "$work/skip" && lake build -q)
expect 1 skip
grep -F "the kernel replay rejects Skip:" "$work/skip.out"
grep -F "the kernel replay rejects Prefix:" "$work/skip.out"
grep -F "the kernel replay rejects Skip.Ordinary:" "$work/skip.out"
grep -F "error: Skip: while replaying declaration '_private.Skip.0.Skip.bad._proof_1_1'" "$work/skip.out"
grep -F "error: Prefix: while replaying declaration '_private.Prefix.0.Prefix.bad._proof_1_1'" "$work/skip.out"
grep -F "error: Skip.Ordinary: while replaying declaration 'mustNotUnfoldHidden'" "$work/skip.out"
[ "$(grep -c '^(kernel) application type mismatch' "$work/skip.out")" = 2 ]
grep -E $'^replay\t.*\tPrefix\\.Sub\t[0-9]+\tok$' "$work/skip.out"
grep -Fx "error: 3 of 4 modules fail the kernel replay" "$work/skip.out"

# Both projects in one run: each failure counts once, and the clean project still passes.
actual=0
"$here/kernel-replay.sh" --jobs 2 "$work/skip" "$work/clean" > "$work/both.out" 2>&1 || actual=$?
[ "$actual" = 1 ] || { cat "$work/both.out"; echo "both: expected exit 1, got $actual" >&2; exit 1; }
grep -F "$work/clean: replayed 4 modules" "$work/both.out"
grep -Fx "error: 3 of 8 modules fail the kernel replay" "$work/both.out"

# Both exported values typecheck. The replay must reject the one that differs from the private value.
project damaged Damaged
printf 'module\n@[expose] public def exportedReplayValue : Nat := 7\n' > "$work/damaged/Damaged.lean"
(cd "$work/damaged" && lake build -q)
expect 0 damaged
grep -Fx "replayed 1 modules" "$work/damaged.out"
olean="$work/damaged/.lake/build/lib/lean/Damaged.olean"
mv "$olean.private" "$work/original.private"
expect 1 damaged
grep -F "object file '$olean.private' does not exist" "$work/damaged.out"
mv "$work/original.private" "$olean.private"

cat > "$work/damage.lean" <<'LEAN'
import Lean

open Lean System

def main : List String → IO Unit
  | [original, replacement] => do
    let parts ← readModuleDataParts #[⟨original⟩, ⟨original ++ ".server"⟩, ⟨original ++ ".private"⟩]
    let #[(exported, _), (server, _), (full, _)] := parts
      | throw <| IO.userError "expected three module parts"
    let some i := exported.constNames.findIdx? (· == `exportedReplayValue)
      | throw <| IO.userError "missing exportedReplayValue"
    let .defnInfo d := exported.constants[i]!
      | throw <| IO.userError "expected an exposed definition"
    let exported := { exported with constants := exported.constants.set! i (.defnInfo { d with value := mkNatLit 8 }) }
    saveModuleDataParts `Damaged #[
      (⟨replacement⟩, exported),
      (⟨replacement ++ ".server"⟩, server),
      (⟨replacement ++ ".private"⟩, full)]
  | _ => throw <| IO.userError "expected original and replacement paths"
LEAN
(cd "$work/damaged" && LEAN_PATH= lean --run "$work/damage.lean" "$olean" "$work/Damaged.olean")
for suffix in "" .server .private; do
  mv "$work/Damaged.olean$suffix" "$olean$suffix"
done
expect 1 damaged
grep -F "exported constant 'exportedReplayValue' does not match its private counterpart" "$work/damaged.out"
[ "$(grep -c $'^replay\t' "$work/damaged.out")" = 1 ]
grep -E $'^replay\t.*\tDamaged\t[0-9]+\tfailed$' "$work/damaged.out"
grep -Fx "error: 1 of 1 modules fail the kernel replay" "$work/damaged.out"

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

# `inherits` requires `needs`, so its manifest names `Kraken` as inherited: its replay replays its own modules,
# none of Kraken's, which it does not import.
project inherits Inherits
printf '\n[[require]]\nname = "needs"\npath = "../needs"\n' >> "$work/inherits/lakefile.toml"
printf 'module\npublic theorem i : (4 : Nat) = 4 := rfl\n' > "$work/inherits/Inherits.lean"
(cd "$work/inherits" && lake build -q)
grep -Eq '"name": *"Kraken"' "$work/inherits/lake-manifest.json"
expect 0 inherits
grep -Fx "replayed 1 modules" "$work/inherits.out"

# `Up`'s source directory is its parent, as `formal/Spec`'s is: its modules are `Up.*`, with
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
