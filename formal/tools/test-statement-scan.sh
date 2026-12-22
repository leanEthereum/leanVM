#!/usr/bin/env bash
# Regression tests for `formal/tools/statement-scan.py` and `formal/tools/escape-scan.py`. A reject
# case passes only if the scanner exits 1 with the expected message; a crash of the scanner fails the
# test. The reject cases include each known bypass of the two scanners.
set -euo pipefail

TOOLS="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

make_tree() {
  local d="$1"
  mkdir -p "$d/Spec" "$d/Security" "$d/Bridge/SphincsAsm/Statement" "$d/Bridge/Elf" "$d/Proofs/elf/Elf/X64/Sym" \
    "$d/Proofs/lean_sig_asm/SphincsAsm" "$d/Proofs/lean_sig_asm/Native"
  cat > "$d/Spec/lakefile.toml" <<'EOF'
name = "spec"
[[lean_lib]]
name = "Spec"
srcDir = ".."
globs = ["Spec.LeanSphincs"]
EOF
  cat > "$d/Security/lakefile.toml" <<'EOF'
name = "security"
[[require]]
name = "spec"
path = "../Spec"
[[lean_lib]]
name = "Security"
srcDir = ".."
globs = ["Security.LeanSphincs"]
EOF
  cat > "$d/Bridge/lakefile.toml" <<'EOF'
name = "bridge"
[[require]]
name = "spec"
path = "../Spec"
[[lean_lib]]
name = "SphincsAsmStatement"
srcDir = ".."
roots = []
globs = ["Bridge.SphincsAsm.Statement.+"]
EOF
  cat > "$d/Proofs/elf/lakefile.toml" <<'EOF'
name = "elf"
[[require]]
name = "bridge"
path = "../../Bridge"
[[lean_lib]]
name = "Elf"
roots = []
globs = ["Elf.X64.Sym.+"]
EOF
  cat > "$d/Proofs/lean_sig_asm/lakefile.toml" <<'EOF'
name = "lean_sig_asm"
[[require]]
name = "spec"
path = "../../Spec"
[[require]]
name = "bridge"
path = "../../Bridge"
[[require]]
name = "elf"
path = "../elf"
[[lean_lib]]
name = "SphincsAsm"
roots = ["SphincsAsm.X64"]
[[lean_lib]]
name = "Native"
roots = []
globs = ["Native.Bytes", "Native.Statement"]
EOF
  echo "module" > "$d/Proofs/elf/Elf/X64/Sym/Run.lean"
  printf 'module\npublic import Std.Data.HashMap\n' > "$d/Spec/LeanSphincs.lean"
  printf 'module\npublic import Spec.LeanSphincs\n' > "$d/Security/LeanSphincs.lean"
  for m in LeanVmSoundness CostMachine GuestSoundness; do
    printf 'module\npublic import Spec.LeanSphincs\n' > "$d/Security/$m.lean"
  done
}

# Runs `$1` (a scanner) with the remaining arguments; fails unless it exits 1 without a crash and
# prints a line that holds `$EXPECT`.
expect_reject() {
  local scanner=$1 status=0
  shift
  python3 -I "$TOOLS/$scanner" "$@" > "$TMP/out" 2>&1 || status=$?
  if [ "$status" != 1 ] || grep -q '^Traceback' "$TMP/out" || ! grep -qF -- "$EXPECT" "$TMP/out"; then
    cat "$TMP/out" >&2
    echo "FAIL: $scanner: expected exit 1 and the message: $EXPECT (exit $status) ($NAME)" >&2
    exit 1
  fi
  echo "PASS [reject] $scanner: $NAME"
}

expect_accept() {
  local scanner=$1
  shift
  if ! python3 -I "$TOOLS/$scanner" "$@" > "$TMP/out" 2>&1; then
    cat "$TMP/out" >&2
    echo "FAIL: $scanner unexpectedly failed ($NAME)" >&2
    exit 1
  fi
  echo "PASS [accept] $scanner: $NAME"
}

stmt_x64() {
  cat > "$1/Bridge/SphincsAsm/Statement/X64.lean"
}

# 0. Control: clean statement passes
make_tree "$TMP/clean"
stmt_x64 "$TMP/clean" <<'EOF'
module
public import Spec.LeanSphincs
def Foo : Prop := True
EOF
NAME="clean statement" expect_accept statement-scan.py "$TMP/clean"

# 0b. The base fence: `Spec` imports `Std.Data.HashMap` and `Spec.*`, `import all` only `Spec.Data.*`;
#     `Security` imports those and `Security.*`, with no `import all`.
make_tree "$TMP/spec_data"
printf 'module\nimport all Spec.Data.Guest\npublic import Spec.Keccak\n' > "$TMP/spec_data/Spec/LeanVm.lean"
printf 'module\npublic import Security.LeanSphincs\npublic import Spec.LeanVm\n' > "$TMP/spec_data/Security/Theorems.lean"
NAME="Spec's data by import all, Security on Spec and Security" expect_accept statement-scan.py "$TMP/spec_data"

make_tree "$TMP/spec_mathlib"
printf 'module\npublic import Mathlib.Data.Nat\n' > "$TMP/spec_mathlib/Spec/LeanVm.lean"
NAME="Spec imports Mathlib" EXPECT="Spec/LeanVm.lean:2: statement module forbids \`import Mathlib.Data.Nat\`" \
  expect_reject statement-scan.py "$TMP/spec_mathlib"

make_tree "$TMP/spec_security"
printf 'module\npublic import Security.LeanSphincs\n' > "$TMP/spec_security/Spec/LeanVm.lean"
NAME="Spec imports Security" EXPECT="Spec/LeanVm.lean:2: statement module forbids \`import Security.LeanSphincs\`" \
  expect_reject statement-scan.py "$TMP/spec_security"

make_tree "$TMP/spec_all"
printf 'module\nimport all Spec.Keccak\n' > "$TMP/spec_all/Spec/LeanVm.lean"
NAME="Spec imports all of a non-data module" EXPECT="Spec/LeanVm.lean:2: statement module forbids \`import all Spec.Keccak\`" \
  expect_reject statement-scan.py "$TMP/spec_all"

make_tree "$TMP/security_all"
printf 'module\nimport all Spec.Data.Guest\n' > "$TMP/security_all/Security/Theorems.lean"
NAME="Security imports all" EXPECT="Security/Theorems.lean:2: statement module forbids \`import all Spec.Data.Guest\`" \
  expect_reject statement-scan.py "$TMP/security_all"

make_tree "$TMP/security_proof"
printf 'module\npublic import Common.Defs\n' > "$TMP/security_proof/Security/Theorems.lean"
NAME="Security imports a proof" EXPECT="Security/Theorems.lean:2: statement module forbids \`import Common.Defs\`" \
  expect_reject statement-scan.py "$TMP/security_proof"

make_tree "$TMP/security_axiom"
printf 'module\npublic import Spec.LeanSphincs\naxiom bad : False\n' > "$TMP/security_axiom/Security/Theorems.lean"
NAME="Security axiom" EXPECT="Security/Theorems.lean:3: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/security_axiom"

# The soundness statements import no honest prover, transitively.
make_tree "$TMP/sound_prover"
mkdir -p "$TMP/sound_prover/Spec/Prover"
printf 'module\npublic import Spec.LeanSphincs\n' > "$TMP/sound_prover/Spec/Prover/Prove.lean"
printf 'module\npublic import Spec.Prover.Prove\n' > "$TMP/sound_prover/Security/LeanVmSoundness.lean"
NAME="soundness imports the honest prover" \
  EXPECT="Security/LeanVmSoundness.lean:2: soundness statement \`Security.LeanVmSoundness\` imports \`Spec.Prover.Prove\`" \
  expect_reject statement-scan.py "$TMP/sound_prover"

make_tree "$TMP/sound_prover_via"
mkdir -p "$TMP/sound_prover_via/Spec/Prover"
printf 'module\npublic import Spec.LeanSphincs\n' > "$TMP/sound_prover_via/Spec/Prover/Run.lean"
printf 'module\npublic import Spec.Prover.Run\n' > "$TMP/sound_prover_via/Spec/Guest.lean"
printf 'module\npublic import Spec.Guest\n' > "$TMP/sound_prover_via/Security/GuestSoundness.lean"
NAME="soundness imports the honest prover transitively" \
  EXPECT="soundness statement \`Security.GuestSoundness\` imports \`Spec.Prover.Run\` (via Security.GuestSoundness -> Spec.Guest)" \
  expect_reject statement-scan.py "$TMP/sound_prover_via"

make_tree "$TMP/sound_missing"
rm "$TMP/sound_missing/Security/CostMachine.lean"
NAME="a soundness statement has no file" EXPECT="soundness statement \`Security.CostMachine\` has no file" \
  expect_reject statement-scan.py "$TMP/sound_missing"

# The machine code's statements import `Spec`, not `Security`.
make_tree "$TMP/asm_security"
stmt_x64 "$TMP/asm_security" <<'EOF'
module
public import Security.LeanSphincs
EOF
NAME="assembly statement imports Security" \
  EXPECT="X64.lean:2: statement module forbids \`import Security.LeanSphincs\`" \
  expect_reject statement-scan.py "$TMP/asm_security"

# `Bridge` imports Mathlib, Kraken, `Spec`, and of its own modules its statements, those the scanner names and the
# ingested assembly, with no `import all`; outside a `Statement/` directory it may state theorems, never an axiom.
make_tree "$TMP/bridge_ok"
printf 'module\npublic import Mathlib.Data.Nat\npublic import Kraken.Basic\npublic import Spec.LeanSphincs\ntheorem t : True := trivial\n' \
  > "$TMP/bridge_ok/Bridge/Elf/ReadRegions.lean"
stmt_x64 "$TMP/bridge_ok" <<'EOF'
module
public import Bridge.Elf.ReadRegions
public import Bridge.NativeRustcX64.Code.Sphincs
EOF
NAME="Bridge on Mathlib, Kraken, Spec and itself" expect_accept statement-scan.py "$TMP/bridge_ok"

# `Lean`, `Batteries` and the assembly ingestion are imported only from the ingested assembly and from the
# ingestion, `Std` from nowhere.
make_tree "$TMP/bridge_ingest"
mkdir -p "$TMP/bridge_ingest/Bridge/RustcIngest" "$TMP/bridge_ingest/Bridge/NativeRustcX64/Code"
printf 'module\npublic import Lean.Elab.Command\npublic import Batteries.Data.List\npublic import Kraken.Basic\n' \
  > "$TMP/bridge_ingest/Bridge/RustcIngest/Core.lean"
printf 'module\npublic import Bridge.RustcIngest.Core\n' > "$TMP/bridge_ingest/Bridge/RustcIngest/X64.lean"
printf 'module\npublic meta import Bridge.RustcIngest.X64\npublic import Lean\n' \
  > "$TMP/bridge_ingest/Bridge/NativeRustcX64/Code/Sphincs.lean"
printf 'module\npublic import Bridge.NativeRustcX64.Code.Sphincs\npublic meta import Bridge.RustcIngest.X64\n' \
  > "$TMP/bridge_ingest/Bridge/NativeRustcX64/Code.lean"
NAME="the ingestion on Lean and Batteries, the ingested assembly on the ingestion" \
  expect_accept statement-scan.py "$TMP/bridge_ingest"

make_tree "$TMP/bridge_lean"
printf 'module\npublic import Lean.Elab\n' > "$TMP/bridge_lean/Bridge/Elf/ReadRegions.lean"
NAME="Bridge imports Lean outside the ingestion" EXPECT="ReadRegions.lean:2: statement module forbids \`import Lean.Elab\`" \
  expect_reject statement-scan.py "$TMP/bridge_lean"

make_tree "$TMP/stmt_batteries"
stmt_x64 "$TMP/stmt_batteries" <<'EOF'
module
public import Batteries.Data.List
EOF
NAME="assembly statement imports Batteries" EXPECT="X64.lean:2: statement module forbids \`import Batteries.Data.List\`" \
  expect_reject statement-scan.py "$TMP/stmt_batteries"

make_tree "$TMP/bridge_std"
mkdir -p "$TMP/bridge_std/Bridge/RustcIngest"
printf 'module\npublic import Std.Data.HashMap\n' > "$TMP/bridge_std/Bridge/RustcIngest/Core.lean"
NAME="Bridge imports Std" EXPECT="Core.lean:2: statement module forbids \`import Std.Data.HashMap\`" \
  expect_reject statement-scan.py "$TMP/bridge_std"

make_tree "$TMP/stmt_ingest"
mkdir -p "$TMP/stmt_ingest/Bridge/RustcIngest"
echo "module" > "$TMP/stmt_ingest/Bridge/RustcIngest/Core.lean"
stmt_x64 "$TMP/stmt_ingest" <<'EOF'
module
public import Bridge.RustcIngest.Core
EOF
NAME="assembly statement imports the ingestion" EXPECT="X64.lean:2: statement module forbids \`import Bridge.RustcIngest.Core\`" \
  expect_reject statement-scan.py "$TMP/stmt_ingest"

# A module of `Bridge` that the scanner does not name is imported by none of `Bridge`.
make_tree "$TMP/bridge_new"
echo "module" > "$TMP/bridge_new/Bridge/Elf/New.lean"
stmt_x64 "$TMP/bridge_new" <<'EOF'
module
public import Bridge.Elf.New
EOF
NAME="assembly statement imports a new module of Bridge" EXPECT="X64.lean:2: statement module forbids \`import Bridge.Elf.New\`" \
  expect_reject statement-scan.py "$TMP/bridge_new"
make_tree "$TMP/bridge_new_code"
mkdir -p "$TMP/bridge_new_code/Bridge/NativeRustcX64/Code"
echo "module" > "$TMP/bridge_new_code/Bridge/Elf/New.lean"
printf 'module\npublic import Bridge.Elf.New\n' > "$TMP/bridge_new_code/Bridge/NativeRustcX64/Code/Sphincs.lean"
NAME="the ingested assembly imports a new module of Bridge" EXPECT="Sphincs.lean:2: statement module forbids \`import Bridge.Elf.New\`" \
  expect_reject statement-scan.py "$TMP/bridge_new_code"

make_tree "$TMP/bridge_security"
printf 'module\npublic import Security.LeanSphincs\n' > "$TMP/bridge_security/Bridge/Elf/ReadRegions.lean"
NAME="Bridge imports Security" EXPECT="ReadRegions.lean:2: statement module forbids \`import Security.LeanSphincs\`" \
  expect_reject statement-scan.py "$TMP/bridge_security"

make_tree "$TMP/bridge_all"
printf 'module\nimport all Spec.LeanSphincs\n' > "$TMP/bridge_all/Bridge/Elf/ReadRegions.lean"
NAME="Bridge imports all" EXPECT="ReadRegions.lean:2: statement module forbids \`import all Spec.LeanSphincs\`" \
  expect_reject statement-scan.py "$TMP/bridge_all"

make_tree "$TMP/bridge_axiom"
printf 'module\naxiom bad : False\n' > "$TMP/bridge_axiom/Bridge/Elf/ReadRegions.lean"
NAME="Bridge axiom" EXPECT="ReadRegions.lean:2: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/bridge_axiom"

# A module is a file of one project, and a project imports only the modules of those it requires.
make_tree "$TMP/twice"
echo "module" > "$TMP/twice/Bridge/Elf/ReadRegions.lean"
mkdir -p "$TMP/twice/Proofs/elf/Bridge/Elf"
echo "module" > "$TMP/twice/Proofs/elf/Bridge/Elf/ReadRegions.lean"
NAME="a module in two projects" EXPECT="module \`Bridge.Elf.ReadRegions\` is also a file of" \
  expect_reject statement-scan.py "$TMP/twice"

make_tree "$TMP/layering"
echo "module" > "$TMP/layering/Bridge/Elf/ReadRegions.lean"
mkdir -p "$TMP/layering/Proofs/common/Common"
printf 'name = "common"\n[[lean_lib]]\nname = "Common"\n' > "$TMP/layering/Proofs/common/lakefile.toml"
printf 'module\nimport Bridge.Elf.ReadRegions\n' > "$TMP/layering/Proofs/common/Common/A.lean"
NAME="a module of a project not required" \
  EXPECT="A.lean:2: imports \`Bridge.Elf.ReadRegions\` from \`Bridge\`, which \`Proofs/common\` does not require" \
  expect_reject statement-scan.py "$TMP/layering"

# 1. Direct proof import rejected
make_tree "$TMP/direct"
stmt_x64 "$TMP/direct" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
NAME="direct Sym import" EXPECT="X64.lean:2: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/direct"

# 2. `prelude` bypass rejected
make_tree "$TMP/prelude"
stmt_x64 "$TMP/prelude" <<'EOF'
module
prelude
public import Init
public import Elf.X64.Sym.Run
EOF
NAME="prelude before forbidden import" EXPECT="X64.lean:4: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/prelude"

# 3. >4096-byte comment splitting `import` rejected
make_tree "$TMP/longhdr"
python3 - "$TMP/longhdr/Bridge/SphincsAsm/Statement/X64.lean" <<'PY'
import sys
pad = "/- " + ("a" * 4090) + " -/\n"
with open(sys.argv[1], "w") as f:
    f.write("module\n" + pad + "public import Elf.X64.Sym.Run\n")
PY
NAME="4096-byte split header" EXPECT="X64.lean:3: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/longhdr"

# 4. A statement import of a module that is not a statement module: `Native/Statement.lean`
make_tree "$TMP/trans"
cat > "$TMP/trans/Proofs/lean_sig_asm/Native/Statement.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
stmt_x64 "$TMP/trans" <<'EOF'
module
public import Native.Statement
EOF
NAME="Native.Statement from a statement" EXPECT="X64.lean:2: statement module forbids \`import Native.Statement\`" \
  expect_reject statement-scan.py "$TMP/trans"
NAME="Native/Statement.lean is a statement file" \
  EXPECT="Native/Statement.lean:2: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/trans"

# 5. Inline axiom / theorem in statement file rejected
make_tree "$TMP/inline_ax"
stmt_x64 "$TMP/inline_ax" <<'EOF'
module
axiom bar : False
EOF
NAME="inline axiom" EXPECT="X64.lean:2: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/inline_ax"

make_tree "$TMP/inline_thm"
stmt_x64 "$TMP/inline_thm" <<'EOF'
module
theorem bad : True := by trivial
EOF
NAME="inline theorem" EXPECT="X64.lean:2: statement module forbids \`theorem\` in body" \
  expect_reject statement-scan.py "$TMP/inline_thm"

# 6. Statement bypasses: a character literal `'"'` that made the rest of the file a string, a
#    statement file outside `<Root>/Statement/`, a forbidden import through an allowed module, and a
#    module name in `«»` that the closure walk does not find.
make_tree "$TMP/charlit_axiom"
stmt_x64 "$TMP/charlit_axiom" <<'EOF'
module
public import Spec.LeanSphincs
def cq := ('"', "/- ")
axiom bad : False
-- -/
EOF
NAME="char literal before axiom" EXPECT="X64.lean:4: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/charlit_axiom"

make_tree "$TMP/charlit_theorem"
stmt_x64 "$TMP/charlit_theorem" <<'EOF'
module
public import Spec.LeanSphincs
def cq := ('"', "/- ")
theorem t : True := trivial
-- -/
EOF
NAME="char literal before theorem" EXPECT="X64.lean:4: statement module forbids \`theorem\` in body" \
  expect_reject statement-scan.py "$TMP/charlit_theorem"

make_tree "$TMP/raw_string"
stmt_x64 "$TMP/raw_string" <<'EOF'
module
def s := r#"a " /- "#
theorem t : True := trivial
-- -/
EOF
NAME="raw string before theorem" EXPECT="X64.lean:3: statement module forbids \`theorem\` in body" \
  expect_reject statement-scan.py "$TMP/raw_string"

make_tree "$TMP/root_statement_lean"
cat > "$TMP/root_statement_lean/Proofs/lean_sig_asm/SphincsAsm/Statement.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
axiom bad : False
EOF
NAME="<Root>/Statement.lean" EXPECT="SphincsAsm/Statement.lean:2: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/root_statement_lean"
NAME="<Root>/Statement.lean body" EXPECT="SphincsAsm/Statement.lean:3: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/root_statement_lean"

make_tree "$TMP/nested_statement"
mkdir -p "$TMP/nested_statement/Proofs/lean_sig_asm/SphincsAsm/X64/Statement"
cat > "$TMP/nested_statement/Proofs/lean_sig_asm/SphincsAsm/X64/Statement/Main.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
axiom bad : False
EOF
NAME="nested Statement/ directory" \
  EXPECT="SphincsAsm/X64/Statement/Main.lean:2: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/nested_statement"
NAME="nested Statement/ directory body" \
  EXPECT="SphincsAsm/X64/Statement/Main.lean:3: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/nested_statement"

make_tree "$TMP/via_allowed"
mkdir -p "$TMP/via_allowed/Bridge/Native/Sphincs"
cat > "$TMP/via_allowed/Bridge/Native/Sphincs/Layout.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
stmt_x64 "$TMP/via_allowed" <<'EOF'
module
public import Bridge.Native.Sphincs.Layout
EOF
NAME="forbidden import through Bridge.Native.Sphincs.Layout" \
  EXPECT="Layout.lean:2: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/via_allowed"
make_tree "$TMP/proof_module"
printf 'module\n' > "$TMP/proof_module/Proofs/lean_sig_asm/Native/Bytes.lean"
stmt_x64 "$TMP/proof_module" <<'EOF'
module
public import Native.Bytes
EOF
NAME="a proof project's module from a statement" EXPECT="X64.lean:2: statement module forbids \`import Native.Bytes\`" \
  expect_reject statement-scan.py "$TMP/proof_module"

make_tree "$TMP/quoted"
mkdir -p "$TMP/quoted/Bridge/NativeRustcX64/Code"
cat > "$TMP/quoted/Bridge/NativeRustcX64/Code/Evil.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
stmt_x64 "$TMP/quoted" <<'EOF'
module
public import Bridge.NativeRustcX64.Code.«Evil»
EOF
NAME="module name in «»" \
  EXPECT="X64.lean:2: statement module forbids \`import Bridge.NativeRustcX64.Code.«Evil»\`, a name written with «»" \
  expect_reject statement-scan.py "$TMP/quoted"

# 7. escape-scan.py tests (in a temporary git repo)
mkdir -p "$TMP/esc"
git -C "$TMP/esc" init -q
esc() {
  cat > "$TMP/esc/$1"
}

esc subtype_comment.lean <<'EOF'
def S := {x : Int //-1 < x}
theorem two : True := by native_decide
-- -/
EOF
NAME="{//-} subtype does not open block comment" EXPECT="subtype_comment.lean:2: theorem two" \
  expect_reject escape-scan.py "$TMP/esc/subtype_comment.lean"

esc runcmd_escape.lean <<'EOF'
run_cmd do
  let o := Lean.Options.empty.setBool (`debug ++ `skipKernelTC) true
  Lean.addDecl (.thmDecl { name := `oops, levelParams := [], type := .const `False [], value := .const `False [] })
EOF
NAME="run_cmd + setBool + addDecl outside allowlist" EXPECT="runcmd_escape.lean:3: Lean.addDecl" \
  expect_reject escape-scan.py "$TMP/esc/runcmd_escape.lean"

# The option set from a name built from pieces, and a tactic that closes any goal unchecked.
esc modify_scope.lean <<'EOF'
import Lean
open Lean Elab Command Meta Tactic

elab "quiet_mode" : command => do
  let n := Name.mkStr2 "debug" ("skip" ++ "Kernel" ++ "TC")
  modifyScope fun s => { s with opts := s.opts.set n true }

elab "trivially" : tactic => do
  (← getMainGoal).assign (mkConst ``True.intro)

quiet_mode
theorem bad : False := by trivially
EOF
NAME="modifyScope sets debug.skipKernelTC" EXPECT="modify_scope.lean:6: modifyScope fun s" \
  expect_reject escape-scan.py "$TMP/esc/modify_scope.lean"

# `@[extern]` in an attribute list over two lines, run by `#eval`.
esc extern_lines.lean <<'EOF'
@[inline,
  extern "lean_nat_add"]
def mul' (a b : Nat) : Nat := a * b

theorem mul'_spec : mul' 2 3 = 6 := rfl
#eval mul' 2 3
EOF
NAME="extern in a two-line attribute list" EXPECT='extern_lines.lean:2: extern "lean_nat_add"]' \
  expect_reject escape-scan.py "$TMP/esc/extern_lines.lean"
NAME="#eval" EXPECT="extern_lines.lean:6: #eval mul' 2 3" \
  expect_reject escape-scan.py "$TMP/esc/extern_lines.lean"

esc decide_native.lean <<'EOF'
theorem a : 2 + 2 = 4 := by decide (native := true)
theorem t1 : 2 + 2 = 4 := by decide (config := { native := true })
theorem t2 : (List.range 10).length = 10 := by
  decide (config := { «native» := true })
EOF
NAME="decide (native := true)" EXPECT="decide_native.lean:1: theorem a" \
  expect_reject escape-scan.py "$TMP/esc/decide_native.lean"
NAME="decide (config := { native := true })" EXPECT="decide_native.lean:2: theorem t1" \
  expect_reject escape-scan.py "$TMP/esc/decide_native.lean"
NAME="decide (config := { «native» := true })" EXPECT="decide_native.lean:4: decide (config" \
  expect_reject escape-scan.py "$TMP/esc/decide_native.lean"

# A command elaborated from text built at elaboration time: an axiom, or a declaration added with
# the kernel skipped, which `#print axioms` and a `#guard_msgs` pin do not show.
esc elab_command.lean <<'EOF'
import Lean
open Lean Elab Command

elab "go_cmd3" : command => do
  let src := "set_option debug.skip" ++ "KernelTC true in\n" ++
    "#eval show Lean.CoreM Unit from Lean.add" ++ "Decl (.thmDecl { name := `oops, levelParams := [], type := .const ``False [], value := .const ``True.intro [] })"
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok stx => elabCommand stx
  | .error e => throwError e

go_cmd3

theorem headline : (1 : Nat) = 2 := oops.elim
EOF
NAME="runParserCategory" EXPECT="elab_command.lean:7: match Parser.runParserCategory" \
  expect_reject escape-scan.py "$TMP/esc/elab_command.lean"
NAME="elabCommand" EXPECT="elab_command.lean:8: | .ok stx => elabCommand stx" \
  expect_reject escape-scan.py "$TMP/esc/elab_command.lean"

esc eval_const.lean <<'EOF'
import Lean
open Lean Meta
def f : MetaM Nat := evalExpr Nat (mkConst ``Nat) (mkNatLit 1)
def g : CoreM Nat := do return (← getEnv).evalConst Nat {} `x |>.toOption.getD 0
run_elab pure ()
run_meta pure ()
EOF
NAME="evalExpr" EXPECT="eval_const.lean:3: def f" expect_reject escape-scan.py "$TMP/esc/eval_const.lean"
NAME="evalConst" EXPECT="eval_const.lean:4: def g" expect_reject escape-scan.py "$TMP/esc/eval_const.lean"
NAME="run_elab" EXPECT="eval_const.lean:5: run_elab" expect_reject escape-scan.py "$TMP/esc/eval_const.lean"
NAME="run_meta" EXPECT="eval_const.lean:6: run_meta" expect_reject escape-scan.py "$TMP/esc/eval_const.lean"

# A notation whose token holds `--` makes the rest of each line that uses it look like a comment to a
# lexer, not to the raw search.
esc notation_comment.lean <<'EOF'
notation "<--" x => x
theorem b : 2 + 2 = 4 := <-- by native_decide
EOF
NAME="notation token with --" EXPECT='notation_comment.lean:2: theorem b' \
  expect_reject escape-scan.py "$TMP/esc/notation_comment.lean"

esc char_literal.lean <<'EOF'
def cq := ('"', "/- ")
axiom bad : False
-- -/
EOF
NAME="char literal before axiom" EXPECT="char_literal.lean:2: axiom bad : False" \
  expect_reject escape-scan.py "$TMP/esc/char_literal.lean"

# An axiom in a module that a statement imports, which the statement scan does not read.
esc Bytes.lean <<'EOF'
module
def width : Nat := 8
axiom badDep : False
EOF
NAME="axiom in a module of the statement closure" EXPECT="Bytes.lean:3: axiom badDep : False" \
  expect_reject escape-scan.py "$TMP/esc/Bytes.lean"

esc benign.lean <<'EOF'
notation "<->" x => x
def native_x := 1
def s := "-- not a comment"
EOF
NAME="benign notation, identifier and string" expect_accept escape-scan.py "$TMP/esc/benign.lean"

# `ALLOWED` matches the path from the repository root, not its end.
mkdir -p "$TMP/esc/formal/Proofs/elf/Elf/X64/Sym" "$TMP/esc/vendor/formal/Proofs/elf/Elf/X64/Sym"
printf 'def f := Parser.runParserCategory\n' | tee "$TMP/esc/formal/Proofs/elf/Elf/X64/Sym/Tactic.lean" \
  > "$TMP/esc/vendor/formal/Proofs/elf/Elf/X64/Sym/Tactic.lean"
NAME="allowed use at its exact path" expect_accept escape-scan.py "$TMP/esc/formal/Proofs/elf/Elf/X64/Sym/Tactic.lean"
NAME="allowed use at another path with the same end" EXPECT="Tactic.lean:1: def f := Parser.runParserCategory" \
  expect_reject escape-scan.py "$TMP/esc/vendor/formal/Proofs/elf/Elf/X64/Sym/Tactic.lean"

# 8. CODEOWNERS coverage tests (positive, a missing `Bridge` file, Lean or not, a missing root witness,
#    ownerless last-match override, owner that is not an `@` handle)
mkdir -p "$TMP/co_repo/formal" "$TMP/co_repo/.github"
make_tree "$TMP/co_repo/formal"
mkdir -p "$TMP/co_repo/formal/Bridge/Native/Sphincs" "$TMP/co_repo/formal/Bridge/rustc"
cat > "$TMP/co_repo/formal/Bridge/Native/Sphincs/Layout.lean" <<'EOF'
module
def pkSize : Nat := 32
EOF
echo "module" > "$TMP/co_repo/formal/Bridge/Elf/ReadRegions.lean"
echo "0000  signatures-x86_64.s" > "$TMP/co_repo/formal/Bridge/rustc/SHA256SUMS"
stmt_x64 "$TMP/co_repo/formal" <<'EOF'
module
public import Spec.LeanSphincs
public import Bridge.Native.Sphincs.Layout
public import Bridge.Elf.ReadRegions
def Foo : Prop := True
EOF
cat > "$TMP/co_repo/formal/Proofs/lean_sig_asm/SphincsAsm/X64.lean" <<'EOF'
module
public import Bridge.SphincsAsm.Statement.X64
EOF
# Only the files of `formal/Bridge` and the root witnesses of its statements need owners: the statement's
# `Spec.LeanSphincs`, the proofs' `Elf.X64.Sym.Run` and the CODEOWNERS file itself have none here.
cat > "$TMP/co_repo/.github/CODEOWNERS" <<'EOF'
/formal/Bridge/lakefile.toml @owner
/formal/Bridge/SphincsAsm/ @owner
/formal/Bridge/Native/Sphincs/Layout.lean @owner
/formal/Bridge/Elf/ReadRegions.lean @owner
/formal/Bridge/rustc/ @owner
/formal/Proofs/lean_sig_asm/SphincsAsm/ @owner
EOF
NAME="--codeowners: Bridge and the root witnesses covered, nothing else owned" \
  expect_accept statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/formal"

grep -v 'Layout.lean' "$TMP/co_repo/.github/CODEOWNERS" > "$TMP/co_repo/.github/CODEOWNERS.missing"
NAME="--codeowners: missing Bridge's Layout.lean" \
  EXPECT="statement/guard file \`formal/Bridge/Native/Sphincs/Layout.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.missing" "$TMP/co_repo/formal"

grep -v 'ReadRegions.lean' "$TMP/co_repo/.github/CODEOWNERS" > "$TMP/co_repo/.github/CODEOWNERS.missing-elf"
NAME="--codeowners: missing Bridge's ELF file" \
  EXPECT="statement/guard file \`formal/Bridge/Elf/ReadRegions.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.missing-elf" "$TMP/co_repo/formal"

grep -v 'rustc' "$TMP/co_repo/.github/CODEOWNERS" > "$TMP/co_repo/.github/CODEOWNERS.missing-sums"
NAME="--codeowners: missing the pinned assembly hashes" \
  EXPECT="statement/guard file \`formal/Bridge/rustc/SHA256SUMS\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.missing-sums" "$TMP/co_repo/formal"

grep -v 'Proofs' "$TMP/co_repo/.github/CODEOWNERS" > "$TMP/co_repo/.github/CODEOWNERS.missing-witness"
NAME="--codeowners: missing a root witness" \
  EXPECT="statement/guard file \`formal/Proofs/lean_sig_asm/SphincsAsm/X64.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.missing-witness" "$TMP/co_repo/formal"

# A lone carriage return in CODEOWNERS: a reader that splits lines at the newline only reads the owner rule as part
# of the comment, while a reader with universal newlines reads it as a rule that covers the file.
cp "$TMP/co_repo/.github/CODEOWNERS.missing-elf" "$TMP/co_repo/.github/CODEOWNERS.cr"
printf '# owners\r/formal/Bridge/Elf/ReadRegions.lean @owner\n' >> "$TMP/co_repo/.github/CODEOWNERS.cr"
NAME="--codeowners: lone carriage return" \
  EXPECT="CODEOWNERS.cr:6: the character U+000D, which GitHub and the scans can read differently" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.cr" "$TMP/co_repo/formal"

cp "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/.github/CODEOWNERS.cleared"
echo "/formal/Bridge/Native/Sphincs/Layout.lean" >> "$TMP/co_repo/.github/CODEOWNERS.cleared"
NAME="--codeowners: ownerless last-match-wins override" \
  EXPECT="statement/guard file \`formal/Bridge/Native/Sphincs/Layout.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.cleared" "$TMP/co_repo/formal"

cp "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/.github/CODEOWNERS.handle"
echo "/formal/Bridge/Native/Sphincs/Layout.lean owner" >> "$TMP/co_repo/.github/CODEOWNERS.handle"
NAME="--codeowners: owner without @" \
  EXPECT="statement/guard file \`formal/Bridge/Native/Sphincs/Layout.lean\` has owners that are not \`@\` handles: owner" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.handle" "$TMP/co_repo/formal"

# The leanVM statement (`Bridge/VmAsm/Statement/`) can see its caller contract and ingested code, but the caller
# contract cannot reach the verification model, which is no module of `Bridge/` the fence names.
b="$TMP/co_repo/formal/Bridge"
vm="$TMP/co_repo/formal/Proofs/lean_vm_asm"
mkdir -p "$b/VmAsm/Statement" "$b/NativeVm" "$b/NativeRustcVmX64/Code" "$vm/VmAsm"
cat > "$b/VmAsm/Statement/X64.lean" <<'EOF'
module
public import Bridge.NativeVm.Entry
public import Bridge.NativeRustcVmX64.Code.Vm
EOF
cat > "$b/NativeVm/Entry.lean" <<'EOF'
module
def ctxWords : Nat := 10
EOF
cat > "$b/NativeRustcVmX64/Code/Vm.lean" <<'EOF'
module
public meta import Bridge.RustcIngest.X64
EOF
cat > "$vm/lakefile.toml" <<'EOF'
name = "lean-vm-asm"
[[require]]
name = "bridge"
path = "../../Bridge"
[[lean_lib]]
name = "VmAsm"
roots = ["VmAsm.X64"]
EOF
cat > "$vm/VmAsm/X64.lean" <<'EOF'
module
public import Bridge.VmAsm.Statement.X64
EOF
co="$TMP/co_repo/.github/CODEOWNERS"
NAME="--codeowners: missing VM root witness" \
  EXPECT="statement/guard file \`formal/Proofs/lean_vm_asm/VmAsm/X64.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$co" "$TMP/co_repo/formal"
printf '%s\n' "/formal/Proofs/lean_vm_asm/VmAsm/ @owner" "/formal/Bridge/VmAsm/ @owner" \
  "/formal/Bridge/NativeVm/ @owner" "/formal/Bridge/NativeRustcVmX64/ @owner" >> "$co"
NAME="VM statement can use its caller contract and ingested code" \
  expect_accept statement-scan.py --codeowners "$co" "$TMP/co_repo/formal"
printf 'module\npublic import Bridge.NativeVm.Model.Verify\n' > "$b/NativeVm/Entry.lean"
echo "module" > "$b/NativeVm/Model.lean"
mkdir -p "$b/NativeVm/Model" && echo "module" > "$b/NativeVm/Model/Verify.lean"
NAME="VM caller contract importing a model module the fence does not name" \
  EXPECT="statement module forbids \`import Bridge.NativeVm.Model.Verify\`" \
  expect_reject statement-scan.py "$TMP/co_repo/formal"

# A lone carriage return: Lean ends the line comment only at the newline, so the import is read, while a
# reader with universal newlines ends it at the return and reads `/-` as an opener that hides the import.
make_tree "$TMP/lone_cr"
printf 'module\n-- \r/-\nimport Elf.X64.Sym.Run\n-- -/\n' | stmt_x64 "$TMP/lone_cr"
NAME="lone carriage return" EXPECT="X64.lean:2: the character U+000D" \
  expect_reject statement-scan.py "$TMP/lone_cr"

# A byte that is not valid UTF-8 is a hit on its line, not a crash.
make_tree "$TMP/bad_utf8"
printf 'module\n-- \377\npublic import Spec.LeanSphincs\n' | stmt_x64 "$TMP/bad_utf8"
NAME="invalid UTF-8" EXPECT="X64.lean:2: not valid UTF-8" \
  expect_reject statement-scan.py "$TMP/bad_utf8"

# 9. The prover's transcript: its statements in `Bridge` may import its ingested programs, never a proof over
#    them, and the root theorems of a block, `ProverAsm/Transcript/X64.lean` in `Proofs/lean_prover_asm` beside
#    `Bridge/ProverAsm/Statement/Transcript/`, need owners as `SphincsAsm/X64.lean` does.
make_prover_tree() {
  local d="$1"
  make_tree "$d"
  mkdir -p "$d/Bridge/ProverAsm/Statement/Transcript" "$d/Bridge/NativeRustcProverX64/Transcript/Code" \
    "$d/Proofs/lean_prover_asm/ProverAsm/Transcript" "$d/Proofs/lean_prover_asm/NativeRustcProverX64/Transcript/Proof"
  cat > "$d/Proofs/lean_prover_asm/lakefile.toml" <<'EOF'
name = "lean_prover_asm"
[[require]]
name = "spec"
path = "../../Spec"
[[require]]
name = "bridge"
path = "../../Bridge"
[[require]]
name = "elf"
path = "../elf"
[[require]]
name = "lean_sig_asm"
path = "../lean_sig_asm"
[[lean_lib]]
name = "ProverAsm"
roots = ["ProverAsm.Transcript.X64"]
[[lean_lib]]
name = "NativeRustcProverX64"
roots = []
globs = ["NativeRustcProverX64.Transcript.Proof.+"]
EOF
  echo "module" > "$d/Bridge/NativeRustcProverX64/Transcript/Code/New.lean"
  echo "module" > "$d/Proofs/lean_prover_asm/NativeRustcProverX64/Transcript/Proof/New.lean"
  cat > "$d/Proofs/lean_prover_asm/ProverAsm/Transcript/X64.lean" <<'EOF'
module
public import Bridge.ProverAsm.Statement.Transcript.X64
EOF
}
prover_stmt_x64() {
  cat > "$1/Bridge/ProverAsm/Statement/Transcript/X64.lean"
}

mkdir -p "$TMP/pa_repo/formal" "$TMP/pa_repo/.github"
make_prover_tree "$TMP/pa_repo/formal"
prover_stmt_x64 "$TMP/pa_repo/formal" <<'EOF'
module
public import Spec.LeanSphincs
public import Bridge.NativeRustcProverX64.Transcript.Code.New
def Foo : Prop := True
EOF
cat > "$TMP/pa_repo/.github/CODEOWNERS" <<'EOF'
/formal/Bridge/ @owner
/formal/Proofs/lean_prover_asm/ProverAsm/ @owner
EOF
NAME="the prover's transcript: a statement that imports an ingested program, a block's root theorems covered" \
  expect_accept statement-scan.py --codeowners "$TMP/pa_repo/.github/CODEOWNERS" "$TMP/pa_repo/formal"

grep -v 'Proofs' "$TMP/pa_repo/.github/CODEOWNERS" > "$TMP/pa_repo/.github/CODEOWNERS.missing-root"
NAME="--codeowners: missing the root theorems of a block" \
  EXPECT="statement/guard file \`formal/Proofs/lean_prover_asm/ProverAsm/Transcript/X64.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/pa_repo/.github/CODEOWNERS.missing-root" "$TMP/pa_repo/formal"

make_prover_tree "$TMP/pa_proof"
prover_stmt_x64 "$TMP/pa_proof" <<'EOF'
module
public import NativeRustcProverX64.Transcript.Proof.New
EOF
NAME="the prover's transcript: a statement that imports a proof" \
  EXPECT="X64.lean:2: statement module forbids \`import NativeRustcProverX64.Transcript.Proof.New\`" \
  expect_reject statement-scan.py "$TMP/pa_proof"

echo "ALL SCANNER TESTS PASSED"
