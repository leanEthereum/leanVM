#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each case below but the clean ones sets
# `debug.skipKernelTC` for Lake, the TOML ones through escapes that a search of the text does not see,
# makes the statement require a package, or points a proof project at another statement than
# `leanvm/`'s, through its lakefile, its manifest or a module of its own. Then `layering-scan.py` and
# `escape-scan.py` on small layouts.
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

TC='leanprover/lean4:v4.36.0'
# `toml NAME LIB_LINES`: a project `apps/elf` (it requires no statement) in `$work/NAME`, its library's lines.
toml() {
  mkdir -p "$work/$1/apps/elf"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/apps/elf/lean-toolchain"
  printf 'name = "elf"\n\n[leanOptions]\nautoImplicit = false\n\n[[lean_lib]]\nname = "Elf"\n%s\n' "$2" \
    > "$work/$1/apps/elf/lakefile.toml"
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

# a nested project's lakefile (`leanvm/Proofs/zkvm`), TOML or Lean, and a lakefile in no project's directory
toml nested ''
mkdir -p "$work/nested/leanvm/Proofs/zkvm"
printf 'name = "zkvm"\n\n[leanOptions]\ndebug.skipKernelTC = true\n' > "$work/nested/leanvm/Proofs/zkvm/lakefile.toml"
expect_status 1 nested
grep -F "leanvm/Proofs/zkvm/lakefile.toml: key \`leanOptions.debug\`" "$work/nested.out"
toml nested_lean ''
mkdir -p "$work/nested_lean/apps/q"
printf 'import Lake\n' > "$work/nested_lean/apps/q/lakefile.lean"
expect_status 1 nested_lean
grep -F "apps/q/lakefile.lean: a project's lakefile is TOML, not Lean" "$work/nested_lean.out"
toml unknown ''
mkdir -p "$work/unknown/leanvm/Proofs/q"
printf 'name = "q"\n' > "$work/unknown/leanvm/Proofs/q/lakefile.toml"
expect_status 1 unknown
grep -F "leanvm/Proofs/q/lakefile.toml: a lakefile outside the projects' directories" "$work/unknown.out"

# A plugin or native library runs code inside Lean, which can skip the kernel however it likes; so do the
# arguments `lean` or its server reads (`--trust`, `--plugin`), whatever they hold.
toml plugin 'moreLeanArgs = ["--plugin=evil.so"]'
expect_status 1 plugin
toml plugins_key 'plugins = ["evil"]'
expect_status 1 plugins_key
toml server_args 'moreServerArgs = ["--plugin=x.so"]'
expect_status 1 server_args
toml trust_short 'weakLeanArgs = ["-t", "0"]'
expect_status 1 trust_short

# Lake reads a `lakefile.lean` before the `lakefile.toml` beside it.
toml lean_lakefile ''
cat > "$work/lean_lakefile/apps/elf/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL
package elf
@[default_target] lean_lib Elf where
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
# The layout, in small: the package `leanvm` (its trees `Security` and `Spec`, on Lean's core) and, nested in it,
# the package `leanvm/Theory` (sources from `leanvm`, requiring `common`) and the proof projects `common`, `iop` (requiring `common`)
# and `zkvm` (requiring both), each requiring `leanvm`; the apps `hash_signatures` and `aggregation` (the guest).
# Each file imports what the import rule allows.
layout() {
  rm -rf "${work:?}/$1"
  package "$1" leanvm leanvm "Security Spec"
  package "$1" leanvm/Theory theory Theory .. ../Proofs/common
  printf 'srcDir = ".."\n' >> "$work/$1/leanvm/Theory/lakefile.toml"
  package "$1" leanvm/Proofs/common common Common ../..
  package "$1" leanvm/Proofs/iop iop Iop ../.. ../../Theory ../common
  package "$1" leanvm/Proofs/zkvm zkvm Zkvm ../.. ../../Theory ../common ../iop
  package "$1" apps/hash_signatures hash_signatures HashSignatures ../../leanvm ../../leanvm/Proofs/common
  package "$1" apps/aggregation guest Guest ../../leanvm ../../leanvm/Theory ../../leanvm/Proofs/zkvm ../hash_signatures
  mod "$1" leanvm/Spec/Common/Field.lean Std.Data.HashMap
  mod "$1" leanvm/Spec/Iop/Sumcheck.lean Spec.Common.Field Security.Permutation
  mod "$1" leanvm/Spec/Zkvm/Verifier.lean Spec.Iop.Sumcheck Spec.Common.Field Security.Isa
  mod "$1" leanvm/Security/Permutation.lean Init.Data.Nat
  mod "$1" leanvm/Security/Isa.lean Spec.Common.Field
  mod "$1" leanvm/Security/Snark.lean Security.Isa Security.Permutation Spec.Zkvm.Verifier
  mod "$1" leanvm/Security/LeanVm.lean Security.Snark Spec.Zkvm.Verifier
  mod "$1" leanvm/Theory/Iop/Sound.lean Spec.Iop.Sumcheck Security.Snark Mathlib.Data.Nat.Basic VCVio
  mod "$1" leanvm/Theory/Zkvm/Sound.lean Theory.Iop.Sound Spec.Zkvm.Verifier Security.LeanVm Common.FieldLaws
  mod "$1" leanvm/Proofs/common/Common/A.lean Spec.Common.Field
  mod "$1" leanvm/Proofs/common/Common/FieldLaws.lean Spec.Common.Field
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

# Security and Spec import Lean's core alone, not Mathlib
layout core_mathlib
mod core_mathlib leanvm/Spec/Common/X.lean Mathlib.Data.Nat.Basic
mod core_mathlib leanvm/Security/X.lean VCVio
expect_status 1 core_mathlib layering-scan.py
grep -F "leanvm/Spec/Common/X.lean:3: Spec.Common.X imports Mathlib.Data.Nat.Basic: Security and Spec import only" \
  "$work/core_mathlib.out"
grep -F "leanvm/Security/X.lean:3: Security.X imports VCVio: Security and Spec import only" "$work/core_mathlib.out"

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
grep -F "Theory/Zkvm/X.lean:3: Theory.Zkvm.X imports Zkvm.A: Theory imports only" "$work/trees_proofs.out"
grep -F "Spec/Common/X.lean:3: imports Guest.A, of the app apps/aggregation: leanVM imports no app" \
  "$work/trees_proofs.out"

# Theory imports of `common` only the fields' instances and VCVio's model
layout theory_common
mod theory_common leanvm/Theory/Iop/X.lean Common.A
expect_status 1 theory_common layering-scan.py
grep -F "Theory/Iop/X.lean:3: Theory.Iop.X imports Common.A: Theory imports only" "$work/theory_common.out"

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

# The statement requires nothing, in any spelling TOML accepts. `statement NAME TOP [SPEC]`: the statement in
# `$work/NAME/leanvm`, its top-level lines `TOP`, its library `Spec`'s lines `SPEC` (`globs = ["Spec.+"]`).
statement() {
  mkdir -p "$work/$1/leanvm"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/leanvm/lean-toolchain"
  printf 'name = "leanvm"\ndefaultTargets = ["Security", "Spec"]\n%s\n\n[leanOptions]\nwarningAsError = true\nautoImplicit = false\nrelaxedAutoImplicit = false\npp.unicode.fun = true\n\n[[lean_lib]]\nname = "Security"\nglobs = ["Security.+"]\n\n[[lean_lib]]\nname = "Spec"\n%s\n' "$2" "${3:-globs = [\"Spec.+\"]}" \
    > "$work/$1/leanvm/lakefile.toml"
}
statement statement_clean ''
expect_status 0 statement_clean

statement statement_second_lib '' 'globs = ["Spec.+"]

[[lean_lib]]
name = "Std"
srcDir = "Proofs/zkvm"'
expect_status 1 statement_second_lib

statement statement_roots '' 'globs = ["Spec.+"]
roots = ["Std.Evil"]'
expect_status 1 statement_roots

statement statement_src_dir '' 'globs = ["Spec.+"]
srcDir = ".."'
expect_status 1 statement_src_dir

statement statement_args 'moreLeanArgs = ["--load-dynlib=x.so"]'
expect_status 1 statement_args

statement statement_spaced '[[ require ]]
name = "mathlib"'
expect_status 1 statement_spaced
grep -F "the statement requires a package" "$work/statement_spaced.out"

statement statement_inline 'require = [{ name = "mathlib" }]'
expect_status 1 statement_inline

statement statement_manifest ''
printf '{"version": "1.1.0", "packages": [{"name": "mathlib"}]}\n' > "$work/statement_manifest/leanvm/lake-manifest.json"
expect_status 1 statement_manifest

# A glob outside its library's tree builds another tree's module, or another project's.
statement statement_glob_ok '' 'globs = ["Spec.Zkvm.Verifier.Lib", "Spec.Iop.+"]'
expect_status 0 statement_glob_ok
statement statement_glob_std '' 'globs = ["Spec.Iop.+", "Std.Evil"]'
expect_status 1 statement_glob_std
statement statement_glob_prefix '' 'globs = ["SpecEvil.X"]'
expect_status 1 statement_glob_prefix
statement statement_glob_other '' 'globs = ["Security.Isa"]'
expect_status 1 statement_glob_other

statement glob_dotdot '' 'globs = ["Spec.«..».Proofs.common.Common.Defs", "Spec.+"]'
expect_status 1 glob_dotdot
statement glob_guillemet '' 'globs = ["Spec.«X»"]'
expect_status 1 glob_guillemet

# `defaultTargets` is exactly the statement's library.
statement default_none ''
sed -i.bak '/^defaultTargets/d' "$work/default_none/leanvm/lakefile.toml"
expect_status 1 default_none
statement default_empty ''
sed -i.bak 's/^defaultTargets.*/defaultTargets = []/' "$work/default_empty/leanvm/lakefile.toml"
expect_status 1 default_empty

# The options that fix how the statement elaborates are exactly these.
statement_options() {
  mkdir -p "$work/$1/leanvm"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/leanvm/lean-toolchain"
  printf 'name = "leanvm"\ndefaultTargets = ["Security", "Spec"]\n%s\n[[lean_lib]]\nname = "Security"\nglobs = ["Security.+"]\n\n[[lean_lib]]\nname = "Spec"\nglobs = ["Spec.+"]\n' "$2" \
    > "$work/$1/leanvm/lakefile.toml"
}
statement_options options_auto 'leanOptions = { warningAsError = true, autoImplicit = true, relaxedAutoImplicit = false, pp.unicode.fun = true }'
expect_status 1 options_auto
statement_options options_extra 'leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false, pp.unicode.fun = true, maxRecDepth = 1 }'
expect_status 1 options_extra
statement_options options_missing 'leanOptions = { warningAsError = true, autoImplicit = false, pp.unicode.fun = true }'
expect_status 1 options_missing
statement_options options_int_bool 'leanOptions = { warningAsError = 1, autoImplicit = 0, relaxedAutoImplicit = 0.0, pp.unicode.fun = true }'
expect_status 1 options_int_bool
statement_options options_quoted_key 'leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false, "pp.unicode.fun" = true }'
expect_status 1 options_quoted_key
statement_options options_none ''
expect_status 1 options_none
statement_options options_array 'leanOptions = [{ name = "autoImplicit", value = true }]'
expect_status 1 options_array
statement_options options_ok 'leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false, pp.unicode.fun = true }'
expect_status 0 options_ok

# A proof project requires the statement at exactly its directory (`../..` from `leanvm/Proofs/zkvm`) and declares
# none of its libraries. `proof` writes a clean statement and `leanvm/Proofs/zkvm`, its lakefile's requirement
# ($2) and libraries ($3), with a manifest whose one entry is the statement's.
ENTRY='{"type": "path", "scope": "", "name": "leanvm", "manifestFile": "lake-manifest.json", "inherited": false, "dir": "../..", "copy": false, "configFile": "lakefile.toml"}'
manifest() {
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [%s], "name": "zkvm", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "$2" > "$work/$1/leanvm/Proofs/zkvm/lake-manifest.json"
}
proof() {
  statement "$1" ''
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "leanvm", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    > "$work/$1/leanvm/lake-manifest.json"
  mkdir -p "$work/$1/leanvm/Proofs/zkvm"
  echo "$TC" > "$work/$1/leanvm/Proofs/zkvm/lean-toolchain"
  printf 'name = "zkvm"\n%s\n[[lean_lib]]\nname = "Zkvm"\n%s\n' "$2" "${3:-}" > "$work/$1/leanvm/Proofs/zkvm/lakefile.toml"
  manifest "$1" "$ENTRY"
}
PIN='[[require]]
name = "leanvm"
path = "../.."'
proof proof_ok "$PIN"
expect_status 0 proof_ok
proof proof_none ''
expect_status 1 proof_none
proof proof_other_path '[[require]]
name = "leanvm"
path = "../../../tools/NotTheStatement"'
expect_status 1 proof_other_path
proof proof_unnormal_path '[[require]]
name = "leanvm"
path = "../../Proofs/.."'
expect_status 1 proof_unnormal_path
proof proof_git '[[require]]
name = "leanvm"
git = "https://example.com/leanvm"'
expect_status 1 proof_git
proof proof_other_name '[[require]]
name = "shadow"
path = "../.."'
expect_status 1 proof_other_name
proof proof_shadow "$PIN" '
[[lean_lib]]
name = "Security"
srcDir = "shadow"'
expect_status 1 proof_shadow
# Lake trims nothing: a requirement ` leanvm` by path is a second package, from a shadow directory.
proof name_trim "$PIN
[[require]]
name = \" leanvm\"
path = \"shadow\""
expect_status 1 name_trim
proof require_source "$PIN
[[require]]
name = \"shadow\"
source = { type = \"path\", dir = \"shadow\" }"
expect_status 1 require_source
proof require_copy '[[require]]
name = "leanvm"
path = "../.."
copy = true'
expect_status 1 require_copy
proof require_nested "$PIN
[[require]]
name = \"sub\"
path = \"sub\""
expect_status 1 require_nested

# Lake materializes a path dependency from the manifest's entry: its `dir`, `configFile` and
# `manifestFile`, not the lakefile's `path`.
proof manifest_dir "$PIN"
manifest manifest_dir "${ENTRY/\"..\/..\"/\"shadow\"}"
expect_status 1 manifest_dir
grep -F "no entry \`leanvm\` at" "$work/manifest_dir.out"
proof manifest_cfg "$PIN"
manifest manifest_cfg "${ENTRY/\"configFile\": \"lakefile.toml\"/\"configFile\": \"../zkvm/alt.lean\"}"
expect_status 1 manifest_cfg
proof manifest_manifest_file "$PIN"
manifest manifest_manifest_file "${ENTRY/\"manifestFile\": \"lake-manifest.json\"/\"manifestFile\": \"../zkvm/m.json\"}"
expect_status 1 manifest_manifest_file
proof manifest_copy "$PIN"
manifest manifest_copy "${ENTRY/\"copy\": false/\"copy\": true}"
expect_status 1 manifest_copy
proof manifest_none "$PIN"
manifest manifest_none ''
expect_status 1 manifest_none
proof manifest_twice "$PIN"
manifest manifest_twice "$ENTRY, ${ENTRY/\"..\/..\"/\"shadow\"}"
expect_status 1 manifest_twice
proof manifest_git "$PIN"
manifest manifest_git '{"url": "https://example.com/leanvm", "type": "git", "subDir": null, "scope": "", "rev": "0000000000000000000000000000000000000000", "name": "leanvm", "manifestFile": "lake-manifest.json", "inputRev": "main", "inherited": false, "configFile": "lakefile.toml"}'
expect_status 1 manifest_git
proof manifest_extra "$PIN"
manifest manifest_extra "$ENTRY, ${ENTRY/\"name\": \"leanvm\", \"manifestFile\": \"lake-manifest.json\", \"inherited\": false, \"dir\": \"..\/..\"/\"name\": \"shadow\", \"manifestFile\": \"lake-manifest.json\", \"inherited\": false, \"dir\": \"shadow\"}"
expect_status 1 manifest_extra
proof manifest_packages_dir "$PIN"
sed -i.bak 's|"packagesDir": ".lake/packages"|"packagesDir": "../zkvm/pkgs"|' "$work/manifest_packages_dir/leanvm/Proofs/zkvm/lake-manifest.json"
expect_status 1 manifest_packages_dir
proof overrides "$PIN"
mkdir -p "$work/overrides/leanvm/Proofs/zkvm/.lake"
echo "{\"version\": \"1.3.0\", \"packages\": [${ENTRY/\"..\/..\"/\"shadow\"}]}" > "$work/overrides/leanvm/Proofs/zkvm/.lake/package-overrides.json"
expect_status 1 overrides

# A Lean lakefile, or a TOML one, below a project.
proof nested_lean "$PIN"
mkdir -p "$work/nested_lean/leanvm/Proofs/zkvm/sub"
printf 'import Lake\nopen Lake DSL\npackage sub\nlean_lib Sub\n' > "$work/nested_lean/leanvm/Proofs/zkvm/sub/lakefile.lean"
expect_status 1 nested_lean
proof nested_toml "$PIN"
mkdir -p "$work/nested_toml/leanvm/Proofs/zkvm/sub"
printf 'name = "sub"\n' > "$work/nested_toml/leanvm/Proofs/zkvm/sub/lakefile.toml"
expect_status 1 nested_toml

# A library's roots and globs stay under the project's own prefixes: a root `Security` from another
# directory shadows the statement's modules.
proof shadow_roots "$PIN" '
[[lean_lib]]
name = "Shadow"
srcDir = "shadow"
roots = ["Security"]'
expect_status 1 shadow_roots
proof shadow_globs "$PIN" '
[[lean_lib]]
name = "Shadow"
srcDir = "shadow"
globs = ["Spec.+"]'
expect_status 1 shadow_globs
proof shadow_name "$PIN" '
[[lean_lib]]
name = "Security.LeanVm"'
expect_status 1 shadow_name
proof shadow_sibling "$PIN" '
[[lean_lib]]
name = "Shadow"
roots = "Common.Defs"'
expect_status 1 shadow_sibling
proof shadow_exe "$PIN" '
[[lean_exe]]
name = "x"
root = "Security.LeanVm"
srcDir = "shadow"'
expect_status 1 shadow_exe
proof own_roots "$PIN" '
[[lean_lib]]
name = "Literals"
roots = ["Zkvm.DataLit"]

[[lean_exe]]
name = "leanvm-verify"
root = "LeanvmVerify"
srcDir = "cli"'
expect_status 0 own_roots

# A glob `Spec` builds `leanvm/Spec.lean` as the module `Spec`.
statement glob_root '' 'globs = ["Spec", "Spec.Iop.+"]'
expect_status 1 glob_root
statement statement_file ''
touch "$work/statement_file/leanvm/Spec.lean"
expect_status 1 statement_file

# `executable` builds from the guest's packages: that `packagesDir`, there alone.
EXE_DIR='../../../apps/aggregation/.lake/packages'
packages_dir() {
  statement "$1" ''
  mkdir -p "$work/$1/leanvm/Proofs/$2"
  echo "$TC" > "$work/$1/leanvm/Proofs/$2/lean-toolchain"
  printf 'name = "%s"\npackagesDir = "%s"\n%s\n[[lean_lib]]\nname = "Executable"\n' "$2" "$3" "$PIN" \
    > "$work/$1/leanvm/Proofs/$2/lakefile.toml"
  printf '{"version": "1.3.0", "packagesDir": "%s", "packages": [%s], "name": "%s", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "$3" "$ENTRY" "$2" > "$work/$1/leanvm/Proofs/$2/lake-manifest.json"
}
packages_dir packages_dir_ok executable "$EXE_DIR"
expect_status 0 packages_dir_ok
packages_dir packages_dir_other executable '../../../apps/aggregation/pkgs'
expect_status 1 packages_dir_other
packages_dir packages_dir_elsewhere zkvm "$EXE_DIR"
expect_status 1 packages_dir_elsewhere

# Every `lean-toolchain` is the root's, an official release.
statement toolchain_ok ''
expect_status 0 toolchain_ok
statement toolchain_other ''
echo 'leanprover/lean4:v4.35.0' > "$work/toolchain_other/leanvm/lean-toolchain"
expect_status 1 toolchain_other
statement toolchain_nightly ''
echo 'leanprover/lean4:nightly-evil' > "$work/toolchain_nightly/lean-toolchain"
echo 'leanprover/lean4:nightly-evil' > "$work/toolchain_nightly/leanvm/lean-toolchain"
expect_status 1 toolchain_nightly
statement toolchain_missing ''
rm "$work/toolchain_missing/leanvm/lean-toolchain"
expect_status 1 toolchain_missing
statement toolchain_fork ''
echo 'evil/lean4:v4.36.0' > "$work/toolchain_fork/lean-toolchain"
echo 'evil/lean4:v4.36.0' > "$work/toolchain_fork/leanvm/lean-toolchain"
expect_status 1 toolchain_fork

# Keys that pass arguments to `lean` or load native code into it, whatever they hold, in any spelling.
for key in dynlibs moreServerOptions more_lean_args; do
  toml "arg_$key" "$key = [\"x\"]"
  expect_status 1 "arg_$key"
  grep -F "key \`lean_lib[0].$key\`" "$work/arg_$key.out"
done
toml arg_package_level ''
# A line after the first, portably (BSD `sed` has no one-line `a`).
f="$work/arg_package_level/apps/elf/lakefile.toml"
{ head -n 1 "$f"; echo 'plugins = ["libx.so"]'; tail -n +2 "$f"; } > "$f.new" && mv "$f.new" "$f"
expect_status 1 arg_package_level
grep -F 'key `plugins`' "$work/arg_package_level.out"

# Dependencies: a git commit hash or release tag pins the source; a branch does not. `requires` writes
# the requirements ($2) after the library, with a manifest of no package.
requires() {
  toml "$1" "
$2"
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "elf", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    > "$work/$1/apps/elf/lake-manifest.json"
}
requires pinned '[[require]]
name = "b"
git = "https://example.com/b"
rev = "6930e39c710ac5e5307612e985f97520858023ab"

[[require]]
name = "c"
git = "https://example.com/c"
rev = "v4.36.0"'
expect_status 0 pinned
requires branch_rev '[[require]]
name = "b"
git = "https://example.com/b"
rev = "main"'
expect_status 1 branch_rev
grep -F "\`require\` 'b' has \`rev\` 'main', neither a 40-digit commit hash nor a release tag" "$work/branch_rev.out"
requires short_rev '[[require]]
name = "b"
git = "https://example.com/b"
rev = "6930e39c"'
expect_status 1 short_rev
requires no_rev '[[require]]
name = "b"
git = "https://example.com/b"'
expect_status 1 no_rev
requires reservoir '[[require]]
name = "b"
scope = "someone"'
expect_status 1 reservoir
grep -F 'by neither a `path` nor a `git` repository' "$work/reservoir.out"

# The fetched checkout of a package in `SCANNED_PACKAGES` is read by a project lakefile's rules.
KRAKEN='[[require]]
name = "Kraken"
git = "https://example.com/kraken"
rev = "6930e39c710ac5e5307612e985f97520858023ab"'
kraken() {
  requires "$1" "$KRAKEN"
  mkdir -p "$work/$1/apps/elf/.lake/packages/Kraken"
}
kraken kraken_clean
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\n' > "$work/kraken_clean/apps/elf/.lake/packages/Kraken/lakefile.toml"
expect_status 0 kraken_clean
kraken kraken_plugin
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\nmoreLeanArgs = ["-Dx"]\n' \
  > "$work/kraken_plugin/apps/elf/.lake/packages/Kraken/lakefile.toml"
expect_status 1 kraken_plugin
grep -F '/apps/elf/.lake/packages/Kraken/lakefile.toml: key `lean_lib[0].moreLeanArgs`' "$work/kraken_plugin.out"
kraken kraken_branch
printf 'name = "Kraken"\n[[require]]\nname = "d"\ngit = "https://example.com/d"\nrev = "main"\n' \
  > "$work/kraken_branch/apps/elf/.lake/packages/Kraken/lakefile.toml"
expect_status 1 kraken_branch
kraken kraken_lean
printf 'import Lake\n' > "$work/kraken_lean/apps/elf/.lake/packages/Kraken/lakefile.lean"
expect_status 1 kraken_lean
grep -F "a scanned package's lakefile is TOML, not Lean" "$work/kraken_lean.out"

echo "lakefile-scan, layering-scan, escape-scan: all cases behave"
