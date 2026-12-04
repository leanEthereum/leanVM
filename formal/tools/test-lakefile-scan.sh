#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each lakefile below but the first sets
# `debug.skipKernelTC` for Lake, the TOML ones through escapes that a search of the text does not see, a nested
# project's too. Then `layering-scan.py` on three small projects, `c` requiring `b` requiring `a`: each imports
# what it requires, directly or not, and the probes import what they do not; the instance's names in a generic
# layer, comments included; and on the layout in small (`leanvm`, its nested proof projects, the apps): each
# rule of the import rule, kept and broken; and `escape-scan.py` on files that hide an escape behind a
# guillemet name or a path's end.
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

# a nested project's lakefile (`leanvm/Proofs/p`), TOML or Lean
toml nested ''
mkdir -p "$work/nested/leanvm/Proofs/q"
printf 'name = "q"\n\n[leanOptions]\ndebug.skipKernelTC = true\n' > "$work/nested/leanvm/Proofs/q/lakefile.toml"
expect_status 1 nested
grep -F "leanvm/Proofs/q/lakefile.toml: key \`leanOptions.debug\`" "$work/nested.out"
toml nested_lean ''
mkdir -p "$work/nested_lean/apps/q"
printf 'import Lake\n' > "$work/nested_lean/apps/q/lakefile.lean"
expect_status 1 nested_lean
grep -F "apps/q/lakefile.lean: a project's lakefile is TOML, not Lean" "$work/nested_lean.out"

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

# a generic layer (`leanvm/Proofs/iop`) names none of the instance, in its code or its comments; its copyright
# headers and derived-source attributions may
layered layering_instance
project layering_instance iop Iop
mkdir -p "$work/layering_instance/leanvm/Proofs"
mv "$work/layering_instance/iop" "$work/layering_instance/leanvm/Proofs/iop"
iop="$work/layering_instance/leanvm/Proofs/iop/Iop"
printf '/-\nCopyright (c) LeanVM\n-/\nmodule\n\n/-!\nDerived from x,\n`LeanVM/A.lean`.\n-/\nnamespace Iop\n' > "$iop/X.lean"
expect_status 0 layering_instance layering-scan.py
printf 'module\n\nopen LeanVM.Parameters\n' > "$iop/Y.lean"
printf 'module\n\n/-! As leanvm does (`crates/verifier/src/x.rs`). -/\n' > "$iop/Z.lean"
expect_status 1 layering_instance layering-scan.py
grep -F "iop/Iop/Y.lean:3: names the instance (\`LeanVM\`)" "$work/layering_instance.out"
grep -F "iop/Iop/Z.lean:3: names the instance (\`leanvm\`)" "$work/layering_instance.out"
grep -F "iop/Iop/Z.lean:3: names the instance (\`crates/verifier\`)" "$work/layering_instance.out"

# `package DIR AT NAME LIBS [REQUIRED...]`: a package `NAME` in `$work/DIR/AT`, a library `L` (`L.+`) for each
# of `LIBS`, requiring the packages at the paths `REQUIRED` (from `AT`).
package() {
  local dir=$1 at=$2 name=$3 libs=$4 r l
  shift 4
  mkdir -p "$work/$dir/$at"
  {
    printf 'name = "%s"\n' "$name"
    for r in "$@"; do printf '\n[[require]]\nname = "dep"\npath = "%s"\n' "$r"; done
    for l in $libs; do printf '\n[[lean_lib]]\nname = "%s"\nglobs = ["%s.+"]\n' "$l" "$l"; done
  } > "$work/$dir/$at/lakefile.toml"
}
# `mod DIR FILE [IMPORT...]`: a module `$work/DIR/FILE` publicly importing each `IMPORT` (`all M`: `import all M`).
mod() {
  local file="$work/$1/$2" i
  shift 2
  mkdir -p "$(dirname "$file")"
  { printf 'module\n\n'; for i in "$@"; do printf 'public import %s\n' "$i"; done; } > "$file"
}
# The layout, in small: the package `leanvm` (its trees `Security`, `Spec`, `Theory`) and, nested in it, the proof
# projects `common`, `iop` (requiring `common`) and `zkvm` (requiring both), each requiring `leanvm`; the apps
# `hash_signatures` and `aggregation` (the guest). Each file imports what the import rule allows.
layout() {
  rm -rf "${work:?}/$1"
  package "$1" leanvm leanvm "Security Spec Theory"
  package "$1" leanvm/Proofs/common common Common ../..
  package "$1" leanvm/Proofs/iop iop Iop ../.. ../common
  package "$1" leanvm/Proofs/zkvm zkvm Zkvm ../.. ../common ../iop
  package "$1" apps/hash_signatures hash_signatures HashSignatures ../../leanvm ../../leanvm/Proofs/common
  package "$1" apps/aggregation guest Guest ../../leanvm ../../leanvm/Proofs/zkvm ../hash_signatures
  mod "$1" leanvm/Spec/Common/Field.lean Mathlib.Data.Nat.Basic FastFields.Basic
  mod "$1" leanvm/Spec/Iop/Sumcheck.lean Spec.Common.Field Security.Permutation
  mod "$1" leanvm/Spec/Zkvm/Verifier.lean Spec.Iop.Sumcheck Spec.Common.Field Security.Isa VCVio
  mod "$1" leanvm/Security/Permutation.lean Mathlib.Data.Nat.Basic
  mod "$1" leanvm/Security/Isa.lean Spec.Common.Field
  mod "$1" leanvm/Security/Snark.lean Security.Isa Security.Permutation Spec.Zkvm.Verifier
  mod "$1" leanvm/Security/LeanVm.lean Security.Snark Spec.Zkvm.Verifier
  mod "$1" leanvm/Theory/Iop/Sound.lean Spec.Iop.Sumcheck Security.Snark
  mod "$1" leanvm/Theory/Zkvm/Sound.lean Theory.Iop.Sound Spec.Zkvm.Verifier Security.LeanVm
  mod "$1" leanvm/Proofs/common/Common/A.lean Spec.Common.Field
  mod "$1" leanvm/Proofs/iop/Iop/A.lean Common.A Theory.Iop.Sound
  mod "$1" leanvm/Proofs/zkvm/Zkvm/A.lean Iop.A Theory.Zkvm.Sound Security.LeanVm
  mod "$1" apps/hash_signatures/HashSignatures/Statement/S.lean Security.LeanVm Spec.Zkvm.Verifier \
    Mathlib.Data.Nat.Basic
  mod "$1" apps/hash_signatures/HashSignatures/A.lean HashSignatures.Statement.S Common.A
  mod "$1" apps/aggregation/Guest/Statement/T.lean HashSignatures.Statement.S Theory.Zkvm.Sound CompPoly \
    "all Guest.Statement.Data.Bytecode"
  mod "$1" apps/aggregation/Guest/A.lean Guest.Statement.T Zkvm.A HashSignatures.A
  # a generic layer may cite its own folders and the other generic ones: they name leanVM's folder only
  printf '/-\nCopyright (c) LeanVM\n-/\nmodule\n\n/-! As `leanvm/Proofs/iop/Iop/A.lean` and `formal/leanvm/Theory/Iop/Sound.lean`. -/\n' \
    > "$work/$1/leanvm/Proofs/iop/Iop/B.lean"
}
layout layout_clean
expect_status 0 layout_clean layering-scan.py
expect_status 0 layout_clean layering-scan.py "$work/layout_clean/leanvm"

# Spec imports neither Theory nor `Security.LeanVm`
layout spec_theory
mod spec_theory leanvm/Spec/Iop/X.lean Theory.Iop.Sound
mod spec_theory leanvm/Spec/Zkvm/X.lean Security.LeanVm
expect_status 1 spec_theory layering-scan.py
grep -F "leanvm/Spec/Iop/X.lean:3: Spec.Iop.X imports Theory.Iop.Sound: Spec imports only Spec" "$work/spec_theory.out"
grep -F "leanvm/Spec/Zkvm/X.lean:3: Spec.Zkvm.X imports Security.LeanVm: Spec imports only Spec" "$work/spec_theory.out"

# a foundation file of Security imports neither `Security.LeanVm` nor a Spec module that does
layout foundation_main
mod foundation_main leanvm/Security/Isa.lean Spec.Common.Field Security.LeanVm
mod foundation_main leanvm/Spec/Zkvm/Main.lean Security.LeanVm
mod foundation_main leanvm/Security/Snark.lean Security.Isa Spec.Zkvm.Main
expect_status 1 foundation_main layering-scan.py
grep -F "Security/Isa.lean:4: Security.Isa imports Security.LeanVm: a foundation file of Security does not" \
  "$work/foundation_main.out"
grep -F "Security/Snark.lean:4: Security.Snark imports Spec.Zkvm.Main: a foundation file of Security imports no Spec module that imports Security.LeanVm" \
  "$work/foundation_main.out"

# Security imports no Theory, `Security.LeanVm` included
layout security_theory
mod security_theory leanvm/Security/LeanVm.lean Security.Snark Theory.Zkvm.Sound
expect_status 1 security_theory layering-scan.py
grep -F "Security/LeanVm.lean:4: Security.LeanVm imports Theory.Zkvm.Sound: Security imports only Spec" \
  "$work/security_theory.out"

# leanVM's trees import no proof project and no app
layout trees_proofs
mod trees_proofs leanvm/Theory/Zkvm/X.lean Zkvm.A
mod trees_proofs leanvm/Spec/Common/X.lean Guest.A
expect_status 1 trees_proofs layering-scan.py
grep -F "Theory/Zkvm/X.lean:3: Theory.Zkvm.X imports Zkvm.A: leanVM's trees import only" "$work/trees_proofs.out"
grep -F "Spec/Common/X.lean:3: imports Guest.A, of the app apps/aggregation: leanVM imports no app" \
  "$work/trees_proofs.out"

# within Spec and within Theory, a component imports only those below it in the proof projects' requires
layout component_order
mod component_order leanvm/Spec/Iop/X.lean Spec.Zkvm.Verifier
mod component_order leanvm/Theory/Iop/X.lean Theory.Zkvm.Sound
expect_status 1 component_order layering-scan.py
grep -F "Spec/Iop/X.lean:3: Spec.Iop.X imports Spec.Zkvm.Verifier: Spec.Zkvm is not below Spec.Iop" \
  "$work/component_order.out"
grep -F "Theory/Iop/X.lean:3: Theory.Iop.X imports Theory.Zkvm.Sound: Theory.Zkvm is not below Theory.Iop" \
  "$work/component_order.out"

# a proof project imports no app
layout proofs_app
mod proofs_app leanvm/Proofs/zkvm/Zkvm/B.lean Zkvm.A HashSignatures.A
expect_status 1 proofs_app layering-scan.py
grep -F "Zkvm/B.lean:4: imports HashSignatures.A, of the app apps/hash_signatures: leanVM imports no app" \
  "$work/proofs_app.out"

# an app's statement imports the externals, leanVM's trees and the apps' statements; `import all` only of the
# guest's data, from the guest's statement, in leanVM's trees too
layout app_statement
mod app_statement apps/hash_signatures/HashSignatures/Statement/P.lean Spec.Common.Field Common.A
mod app_statement apps/aggregation/Guest/Statement/P.lean HashSignatures.Statement.S Guest.A
expect_status 1 app_statement layering-scan.py
grep -F "HashSignatures/Statement/P.lean:4: a statement imports Common.A" "$work/app_statement.out"
grep -F "Guest/Statement/P.lean:4: a statement imports Guest.A" "$work/app_statement.out"
layout import_all
mod import_all apps/hash_signatures/HashSignatures/Statement/Q.lean "all Guest.Statement.Data.Bytecode"
mod import_all leanvm/Spec/Common/Q.lean "all Spec.Common.Field"
expect_status 1 import_all layering-scan.py
grep -F "HashSignatures/Statement/Q.lean:3: a statement imports all of Guest.Statement.Data.Bytecode" \
  "$work/import_all.out"
grep -F "Spec/Common/Q.lean:3: a statement imports all of Spec.Common.Field" "$work/import_all.out"

# leanVM's generic folders name none of the instance, their paths to non-generic folders included
layout generic_layout
printf 'module\n\n/-! As `leanvm/Spec/Zkvm/Verifier.lean`. -/\n' > "$work/generic_layout/leanvm/Proofs/iop/Iop/C.lean"
printf 'module\n\n/-! The leanVM verifier. -/\n' > "$work/generic_layout/leanvm/Theory/Iop/C.lean"
printf 'module\n\n/-! The leanVM verifier. -/\n' > "$work/generic_layout/leanvm/Theory/Zkvm/C.lean"
expect_status 1 generic_layout layering-scan.py
grep -F "Proofs/iop/Iop/C.lean:3: names the instance (\`leanvm\`)" "$work/generic_layout.out"
grep -F "Theory/Iop/C.lean:3: names the instance (\`leanVM\`)" "$work/generic_layout.out"
! grep -F "Theory/Zkvm/C.lean" "$work/generic_layout.out"

# `escape-scan.py`: `expect_status EXPECTED NAME escape-scan.py` on `$work/NAME`, a git work tree
escapes() {
  rm -rf "${work:?}/$1"
  mkdir -p "$work/$1/leanvm/Proofs/executable/Executable/Prover/Fast"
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
escapes escape_copy_elsewhere 'run_cmd Lean.setEnv (← Lean.getEnv)' leanvm/Proofs/executable/Executable/Prover/Fast/Copy.lean
expect_status 1 escape_copy_elsewhere escape-scan.py

echo "lakefile-scan, layering-scan, escape-scan: all cases behave"
