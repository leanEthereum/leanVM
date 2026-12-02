#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each lakefile below but the first sets
# `debug.skipKernelTC` for Lake, the TOML ones through escapes that a search of the text does not see.
# Then `layering-scan.py` on three small projects, `c` requiring `b` requiring `a`: each imports what it
# requires, directly or not, and the probes import what they do not; the instance's names in a generic layer,
# comments included; the statements' imports; and
# `escape-scan.py` on files that hide an escape behind a guillemet name or a path's end.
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

# `lean`'s own options that trust code or load it, in its and its server's arguments
toml lean_args_clean 'moreLeanArgs = ["-DmaxHeartbeats=400000"]'
expect_status 0 lean_args_clean
toml trust_level 'moreLeanArgs = ["--trust=0"]'
expect_status 1 trust_level
grep -F "a \`lean\` argument that trusts or loads code" "$work/trust_level.out"
toml trust_short 'weakLeanArgs = ["-t", "0"]'
expect_status 1 trust_short
toml plugin 'moreServerArgs = ["--plugin=x.so"]'
expect_status 1 plugin
toml plugin_escaped 'moreLeanArgs = ["--pl\u0075gin", "x.so"]'
expect_status 1 plugin_escaped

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

# a guillemet name is a name: `«/-»` opens no comment hiding the import after it
layered layering_guillemet
printf 'module\n\npublic import A.«/-»\nimport C.X\n' > "$work/layering_guillemet/b/B/Y.lean"
expect_status 1 layering_guillemet layering-scan.py
grep -F "b/B/Y.lean:4: imports C.X, of c, which b does not require" "$work/layering_guillemet.out"

# a generic layer (`iop`) names none of the instance, in its code or its comments; its copyright headers
# and derived-source attributions may
layered layering_instance
project layering_instance iop Iop
printf '/-\nCopyright (c) LeanVM\n-/\nmodule\n\n/-!\nDerived from x,\n`LeanVM/A.lean`.\n-/\nnamespace Iop\n' \
  > "$work/layering_instance/iop/Iop/X.lean"
expect_status 0 layering_instance layering-scan.py
printf 'module\n\nopen LeanVM.Parameters\n' > "$work/layering_instance/iop/Iop/Y.lean"
printf 'module\n\n/-! As leanvm does (`crates/verifier/src/x.rs`). -/\n' > "$work/layering_instance/iop/Iop/Z.lean"
expect_status 1 layering_instance layering-scan.py
grep -F "iop/Iop/Y.lean:3: names the instance (\`LeanVM\`)" "$work/layering_instance.out"
grep -F "iop/Iop/Z.lean:3: names the instance (\`leanvm\`)" "$work/layering_instance.out"
grep -F "iop/Iop/Z.lean:3: names the instance (\`crates/verifier\`)" "$work/layering_instance.out"

# a statement imports Mathlib, VCVio, CompPoly, FastFields and statements; `import all` only of the
# guest's data, from the guest's statement
statements() {
  layered "$1"
  project "$1" guest Guest c
  mkdir -p "$work/$1/a/A/Statement" "$work/$1/c/C/Statement" "$work/$1/guest/Guest/Statement/Data"
  printf 'module\n\npublic import Mathlib.Data.Nat.Basic\npublic import VCVio\n' > "$work/$1/a/A/Statement/S.lean"
  printf 'module\n\npublic import A.Statement.S\n-- import C.X\npublic import CompPoly\n' \
    > "$work/$1/c/C/Statement/S.lean"
  printf 'module\n\npublic import C.Statement.S\nimport all Guest.Statement.Data.Bytecode\n' \
    > "$work/$1/guest/Guest/Statement/T.lean"
}
statements statements_clean
expect_status 0 statements_clean layering-scan.py

statements statement_proof
printf 'module\n\npublic import A.Statement.S\npublic\n  import  C.X\n' > "$work/statement_proof/c/C/Statement/P.lean"
expect_status 1 statement_proof layering-scan.py
grep -F "c/C/Statement/P.lean:5: a statement imports C.X" "$work/statement_proof.out"

statements statement_import_all
printf 'module\n\nimport all A.Statement.S\n' > "$work/statement_import_all/c/C/Statement/P.lean"
printf 'module\n\nimport all Guest.Statement.Data.Bytecode\n' > "$work/statement_import_all/c/C/Statement/Q.lean"
expect_status 1 statement_import_all layering-scan.py
grep -F "c/C/Statement/P.lean:3: a statement imports all of A.Statement.S" "$work/statement_import_all.out"
grep -F "c/C/Statement/Q.lean:3: a statement imports all of Guest.Statement.Data.Bytecode" \
  "$work/statement_import_all.out"

# `escape-scan.py`: `expect_status EXPECTED NAME escape-scan.py` on `$work/NAME`, a git work tree
escapes() {
  rm -rf "${work:?}/$1"
  mkdir -p "$work/$1/executable/Executable/Prover/Fast"
  git -C "$work/$1" init -q
  printf '%s\n' "$2" > "$work/$1/$3"
}
escapes escape_clean 'def «x» := 0 -- sorry' X.lean
expect_status 0 escape_clean escape-scan.py
escapes escape_guillemet 'def «/-» := 0
theorem t : True := sorry' X.lean
expect_status 1 escape_guillemet escape-scan.py
grep -F "X.lean:2: theorem t : True := sorry" "$work/escape_guillemet.out"
escapes escape_modify_env 'run_cmd Lean.modifyEnv id' X.lean
expect_status 1 escape_modify_env escape-scan.py
# the fast copy's `setEnv` is allowed at its path in this tree only, not at any path ending as it does
escapes escape_copy_elsewhere 'run_cmd Lean.setEnv (← Lean.getEnv)' executable/Executable/Prover/Fast/Copy.lean
expect_status 1 escape_copy_elsewhere escape-scan.py

echo "lakefile-scan, layering-scan, escape-scan: all cases behave"
