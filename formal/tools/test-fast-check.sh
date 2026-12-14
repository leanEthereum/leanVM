#!/usr/bin/env bash
# `fast-check.sh` on a planted statement: a slow `K.mul`, its fast form, the copier's copies of the definitions that
# call it (`Proofs/fast/Fast/Copy.lean`), and an executable and a test module, each with the copies (`Good`) and
# without them (`Bad`). Without them the check fails, naming the slow leaf; with them it passes.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export ELAN_TOOLCHAIN=$(cat "$here/../lean-toolchain")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir -p Spec Fast cli Good Bad
export LEAN_PATH=$work

cp "$here/../Proofs/fast/Fast/Copy.lean" Fast/Copy.lean
cat > Spec/Slow.lean <<'LEAN'
namespace LeanVM.Parameters
@[noinline] def K.mul (a b : Nat) : Nat := a * b + 0
@[noinline] def square (a : Nat) : Nat := K.mul a a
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
for kind in Good Bad; do
  copies=$([ "$kind" = Good ] && echo 'import Fast.Copies' || true)
  printf '%s\nimport Spec.Slow\ndef main : IO Unit := IO.println (LeanVM.Parameters.square 3)\n' "$copies" \
    > "cli/Run$kind.lean"
  printf '%s\nimport Spec.Slow\n#guard LeanVM.Parameters.square 3 = 9\n' "$copies" > "$kind/Test$kind.lean"
done
for module in Spec/Slow Fast/Copy Fast/Form Fast/Copies; do
  lean -o "$module.olean" "$module.lean"
done
for kind in Good Bad; do
  lean -o "Run$kind.olean" "cli/Run$kind.lean"
  lean -o "Test$kind.olean" -i "Test$kind.ilean" "$kind/Test$kind.lean"
done

# `expect STATUS KIND`: the check of `RunKIND` and the tests below `KIND/` exits with STATUS.
expect() {
  local expected=$1 kind=$2 actual=0
  printf '[[lean_exe]]\nname = "run"\nroot = "Run%s"\n' "$kind" > lakefile.toml
  bash "$here/fast-check.sh" . --tests "$kind" > "$kind.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$kind.out"
    printf 'fast-check.sh on %s: expected exit %s, got %s\n' "$kind" "$expected" "$actual" >&2
    exit 1
  fi
}

expect 0 Good
grep -F "1 executables and 1 test modules run on the fast forms" Good.out > /dev/null

expect 1 Bad
grep -F 'RunBad: `main` reaches the slow `LeanVM.Parameters.K.mul`, through `LeanVM.Parameters.square`' Bad.out \
  > /dev/null
grep -F 'TestBad: runs `#guard` or `#eval` without importing `Fast.Copies`, which holds the fast code of [LeanVM.Parameters.square]' \
  Bad.out > /dev/null
grep -F 'TestBad: runs `#guard` or `#eval` without importing `Fast.Form`, which holds the fast code of [LeanVM.Parameters.K.mul]' \
  Bad.out > /dev/null

echo "test-fast-check: a missing copy fails the check, in an executable and in a test module"
