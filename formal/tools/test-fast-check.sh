#!/usr/bin/env bash
# `fast-check.sh` and the copier (`Proofs/fast/Fast/Copy.lean`) on a planted statement: a slow `K.mul`, its fast form,
# the copier's copies of the definitions that call it, and executables and test modules, each with the copies (`Good`)
# and without them (`Bad`), a test whose `#guard` runs a library helper compiled without them (`Helper`), and an
# executable with such a constant, evaluated when it starts (`Startup`). Without them the check fails, naming the slow
# leaf; with them it passes. The copier fails on a well-founded recursion it cannot copy (`Spec/Wf.lean`) and gives a
# structural recursion's copy its `@[specialize]`.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export ELAN_TOOLCHAIN=$(cat "$here/../lean-toolchain")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir -p Spec Fast Lib cli Good Bad Helper
export LEAN_PATH=$work

cp "$here/../Proofs/fast/Fast/Copy.lean" Fast/Copy.lean
cat > Spec/Slow.lean <<'LEAN'
namespace LeanVM.Parameters
@[noinline] def K.mul (a b : Nat) : Nat := a * b + 0
@[noinline] def square (a : Nat) : Nat := K.mul a a
@[specialize] def mulAll (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | a :: rest => K.mul (f a) (mulAll f rest)
end LeanVM.Parameters
LEAN
cat > Spec/Wf.lean <<'LEAN'
import Spec.Slow
namespace LeanVM.Parameters
def mulFold : List Nat → Nat → Nat
  | [], acc => acc
  | a :: rest, acc => mulFold rest (K.mul a acc)
termination_by l => l.length
end LeanVM.Parameters
LEAN
cat > Fast/Form.lean <<'LEAN'
import Spec.Slow
namespace LeanVM.Parameters
def K.mulFast (a b : Nat) : Nat := a * b
@[csimp] theorem K.mul_eq_mulFast : @K.mul = @K.mulFast := by funext a b; simp [K.mul, K.mulFast]
end LeanVM.Parameters
LEAN
cat > Fast/Copies.lean <<'LEAN'
import Fast.Form
import Fast.Copy
fast_copy_modules_complete Spec
LEAN
cat > Fast/Attrs.lean <<'LEAN'
import Fast.Copies
open Lean in
#eval show CoreM Unit from do
  unless (Compiler.getSpecializationArgs? (← getEnv) ``LeanVM.Parameters.mulAll.fast).isSome do
    throwError "the copy of `mulAll` lost its `@[specialize]`"
LEAN
cat > Fast/WfCopies.lean <<'LEAN'
import Fast.Form
import Fast.Copy
import Spec.Wf
fast_copy_modules_complete Spec.Wf
LEAN
printf 'import Spec.Slow
def helper (a : Nat) : Nat := LeanVM.Parameters.square a + 1
' > Lib/Helper.lean
printf 'import Spec.Slow
def table : Nat := LeanVM.Parameters.square 7
' > Lib/Startup.lean
for kind in Good Bad; do
  copies=$([ "$kind" = Good ] && echo 'import Fast.Copies' || true)
  printf '%s\nimport Spec.Slow\ndef main : IO Unit := IO.println (LeanVM.Parameters.square 3)\n' "$copies" \
    > "cli/Run$kind.lean"
  printf '%s\nimport Spec.Slow\n#guard LeanVM.Parameters.square 3 = 9\n' "$copies" > "$kind/Test$kind.lean"
done
printf 'import Fast.Copies\nimport Lib.Startup\ndef main : IO Unit := IO.println "start"\n' > cli/RunStartup.lean
printf 'import Fast.Copies\nimport Lib.Helper\ntheorem t : helper 0 = 1 := rfl\n\n#guard\n  helper 3 = 10\n' \
  > Helper/TestHelper.lean
for module in Spec/Slow Spec/Wf Fast/Copy Fast/Form Fast/Copies Lib/Helper Lib/Startup; do
  lean -o "$module.olean" "$module.lean"
done
lean Fast/Attrs.lean
if lean Fast/WfCopies.lean > wf.out 2>&1; then
  echo "the copier passed a well-founded recursion it does not copy" >&2
  exit 1
fi
grep -F 'definitions waiting for a copy written by hand: [LeanVM.Parameters.mulFold]' wf.out > /dev/null \
  || { cat wf.out; exit 1; }
rm Fast/WfCopies.lean
for kind in Good Bad Startup; do
  lean -o "Run$kind.olean" "cli/Run$kind.lean"
done
for kind in Good Bad Helper; do
  lean -o "Test$kind.olean" -i "Test$kind.ilean" "$kind/Test$kind.lean"
done

# `expect STATUS ROOT DIR`: the check of the executable `ROOT` and the tests below `DIR` exits with STATUS.
expect() {
  local expected=$1 root=$2 dir=$3 actual=0
  printf '[[lean_exe]]\nname = "run"\nroot = "%s"\n' "$root" > lakefile.toml
  bash "$here/fast-check.sh" . --tests "$dir" > "$root.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$root.out"
    printf 'fast-check.sh on %s and %s: expected exit %s, got %s\n' "$root" "$dir" "$expected" "$actual" >&2
    exit 1
  fi
}
# `has FILE TEXT`: FILE holds TEXT.
has() { grep -F "$2" "$1" > /dev/null || { cat "$1"; printf 'missing: %s\n' "$2" >&2; exit 1; }; }

expect 0 RunGood Good
has RunGood.out "1 executables and 1 test modules run on the fast forms"

expect 1 RunBad Bad
has RunBad.out 'RunBad: `main` reaches the slow `LeanVM.Parameters.K.mul`, through `LeanVM.Parameters.square`, which has no copy'
has RunBad.out 'TestBad: a `#guard` or `#eval` runs `LeanVM.Parameters.square`, which reaches the slow `LeanVM.Parameters.K.mul`, through `LeanVM.Parameters.square`, without importing `Fast.Copies`, which holds its copy'
has RunBad.out 'TestBad: runs `#guard` or `#eval` without importing `Fast.Form`, which holds the fast code of [LeanVM.Parameters.K.mul]'

expect 1 RunStartup Helper
has RunStartup.out 'RunStartup: `table`, evaluated when it starts, reaches the slow `LeanVM.Parameters.K.mul`, through `LeanVM.Parameters.square`, called by code compiled without its copy (`Fast.Copies`)'
has RunStartup.out 'TestHelper: a `#guard` or `#eval` runs `helper`, which reaches the slow `LeanVM.Parameters.K.mul`, through `LeanVM.Parameters.square`, called by code compiled without its copy (`Fast.Copies`)'

echo "test-fast-check: a missing copy fails the check, in an executable, its start, a test module and a helper it runs"
