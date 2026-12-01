#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each lakefile below but the first sets
# `debug.skipKernelTC` for Lake, the TOML ones through escapes that a search of the text does not see.
# Then `layering-scan.py` on three small projects, `c` requiring `b` requiring `a`: each imports what it
# requires, directly or not, and the probes import what they do not.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# `expect_status EXPECTED NAME [SCRIPT [PATH...]]`: SCRIPT (`lakefile-scan.py` by default) on `$work/NAME`.
expect_status() {
  local expected=$1 name=$2 script=${3:-lakefile-scan.py} actual=0
  python3 -I "$here/$script" "$work/$name" "${@:4}" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

toml() {
  mkdir -p "$work/$1/p"
  printf 'name = "p"\n\n[leanOptions]\nautoImplicit = false\n\n[[lean_lib]]\nname = "P"\n%s\n' "$2" > "$work/$1/p/lakefile.toml"
}

toml clean ''
expect_status 0 clean

toml plain 'leanOptions = { debug.skipKernelTC = true }'
expect_status 1 plain

toml escaped_dotted_key '[lean_lib.leanOptions]
"deb\u0075g"."skipKernel\u0054C" = true'
expect_status 1 escaped_dotted_key
grep -F 'key `lean_lib[0].leanOptions.debug`' "$work/escaped_dotted_key.out"

toml escaped_inline_table 'leanOptions = { debug = { "skipKernel\u0054C" = true } }'
expect_status 1 escaped_inline_table

toml escaped_argument 'moreLeanArgs = ["-Ddeb\u0075g.skipKernel\u0054C=true"]'
expect_status 1 escaped_argument
grep -F "'-Ddebug.skipKernelTC=true'" "$work/escaped_argument.out"

# Lake reads a `lakefile.lean` before the `lakefile.toml` beside it.
toml lean_lakefile ''
cat > "$work/lean_lakefile/p/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL
package p
@[default_target] lean_lib P where
  leanOptions := #[⟨(`debug).str ("skipKernel" ++ "TC"), true⟩]
LEAN
expect_status 1 lean_lakefile
grep -F "a project's lakefile is TOML, not Lean" "$work/lean_lakefile.out"

# `project DIR NAME LIB [REQUIRED...]`: a project `NAME` in `$work/DIR`, its library `LIB`, requiring the
# projects `REQUIRED` by path.
project() {
  local dir=$1 name=$2 lib=$3 r
  shift 3
  mkdir -p "$work/$dir/$name/$lib"
  {
    printf 'name = "%s"\n' "$name"
    for r in "$@"; do printf '\n[[require]]\nname = "%s-project"\npath = "../%s"\n' "$r" "$r"; done
    printf '\n[[lean_lib]]\nname = "%s"\n' "$lib"
  } > "$work/$dir/$name/lakefile.toml"
}
layered() {
  rm -rf "${work:?}/$1"
  project "$1" a A
  project "$1" b B a
  project "$1" c C b
  printf '[[lean_exe]]\nname = "c-tool"\nroot = "CTool"\nsrcDir = "cli"\n' >> "$work/$1/c/lakefile.toml"
  printf 'module\n\npublic import Mathlib.Data.Nat.Basic\n' > "$work/$1/a/A/X.lean"
  printf 'module\n\n/-! An `import` in a docstring:\nimport C.X\n-/\n-- import C.X\npublic import A.X\nimport Lean\n' \
    > "$work/$1/b/B/X.lean"
  printf 'module\n\npublic meta import B.X\nimport all A.X\n\nnamespace C\n' > "$work/$1/c/C/X.lean"
  mkdir -p "$work/$1/c/cli"
  printf 'import C.X\nimport A.X\n\ndef main : IO Unit := pure ()\n' > "$work/$1/c/cli/CTool.lean"
}

layered layering_clean
expect_status 0 layering_clean layering-scan.py

layered layering_upward
printf 'module\n\npublic import A.X\nimport C.X\n' > "$work/layering_upward/b/B/Y.lean"
expect_status 1 layering_upward layering-scan.py
grep -F "b/B/Y.lean:4: imports C.X, of c, which b does not require" "$work/layering_upward.out"
# only the files under the paths given
expect_status 0 layering_upward layering-scan.py "$work/layering_upward/c" "$work/layering_upward/a"
expect_status 1 layering_upward layering-scan.py "$work/layering_upward/b"

# an executable's root is its project's
layered layering_exe
printf 'import A.X\nimport CTool\n' > "$work/layering_exe/a/A/Y.lean"
expect_status 1 layering_exe layering-scan.py
grep -F "imports CTool, of c, which a does not require" "$work/layering_exe.out"

# a module root two projects declare
layered layering_shared_root
printf '\n[[lean_lib]]\nname = "BExtra"\nglobs = ["A.+"]\n' >> "$work/layering_shared_root/b/lakefile.toml"
expect_status 1 layering_shared_root layering-scan.py
grep -F "the module root \`A\` is also a's" "$work/layering_shared_root.out"

echo "lakefile-scan, layering-scan: all cases behave"
