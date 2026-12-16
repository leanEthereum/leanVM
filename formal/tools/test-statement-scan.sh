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
  mkdir -p "$d/Statement" "$d/elf/Elf/X64/Sym" "$d/lean_sig_asm/SphincsAsm/Statement" "$d/lean_sig_asm/Native"
  cat > "$d/Statement/lakefile.toml" <<'EOF'
name = "Statement"
[[lean_lib]]
name = "Statement"
EOF
  cat > "$d/elf/lakefile.toml" <<'EOF'
name = "elf"
[[lean_lib]]
name = "Elf"
EOF
  cat > "$d/lean_sig_asm/lakefile.toml" <<'EOF'
name = "lean_sig_asm"
[[require]]
name = "Statement"
path = "../Statement"
[[require]]
name = "elf"
path = "../elf"
[[lean_lib]]
name = "SphincsAsm"
[[lean_lib]]
name = "Native"
[[lean_lib]]
name = "NativeRustcX64"
EOF
  echo "module" > "$d/elf/Elf/X64/Sym/Run.lean"
  echo "module" > "$d/Statement/LeanSphincs.lean"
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
  cat > "$1/lean_sig_asm/SphincsAsm/Statement/X64.lean"
}

# 0. Control: clean statement passes
make_tree "$TMP/clean"
stmt_x64 "$TMP/clean" <<'EOF'
module
public import Statement.LeanSphincs
def Foo : Prop := True
EOF
NAME="clean statement" expect_accept statement-scan.py "$TMP/clean"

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
python3 - "$TMP/longhdr/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'PY'
import sys
pad = "/- " + ("a" * 4090) + " -/\n"
with open(sys.argv[1], "w") as f:
    f.write("module\n" + pad + "public import Elf.X64.Sym.Run\n")
PY
NAME="4096-byte split header" EXPECT="X64.lean:3: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/longhdr"

# 4. A statement import of a module that is not a statement module: `Native/Statement.lean`
make_tree "$TMP/trans"
cat > "$TMP/trans/lean_sig_asm/Native/Statement.lean" <<'EOF'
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
public import Statement.LeanSphincs
def cq := ('"', "/- ")
axiom bad : False
-- -/
EOF
NAME="char literal before axiom" EXPECT="X64.lean:4: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/charlit_axiom"

make_tree "$TMP/charlit_theorem"
stmt_x64 "$TMP/charlit_theorem" <<'EOF'
module
public import Statement.LeanSphincs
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
cat > "$TMP/root_statement_lean/lean_sig_asm/SphincsAsm/Statement.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
axiom bad : False
EOF
NAME="<Root>/Statement.lean" EXPECT="SphincsAsm/Statement.lean:2: statement module forbids \`import Elf.X64.Sym.Run\`" \
  expect_reject statement-scan.py "$TMP/root_statement_lean"
NAME="<Root>/Statement.lean body" EXPECT="SphincsAsm/Statement.lean:3: statement module forbids \`axiom\` in body" \
  expect_reject statement-scan.py "$TMP/root_statement_lean"

make_tree "$TMP/nested_statement"
mkdir -p "$TMP/nested_statement/lean_sig_asm/SphincsAsm/X64/Statement"
cat > "$TMP/nested_statement/lean_sig_asm/SphincsAsm/X64/Statement/Main.lean" <<'EOF'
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
cat > "$TMP/via_allowed/lean_sig_asm/Native/Bytes.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
stmt_x64 "$TMP/via_allowed" <<'EOF'
module
public import Native.Bytes
EOF
NAME="forbidden import through allowed Native.Bytes" \
  EXPECT="Native/Bytes.lean:2: statement module forbids \`import Elf.X64.Sym.Run\` (transitively via Native.Bytes)" \
  expect_reject statement-scan.py "$TMP/via_allowed"

make_tree "$TMP/quoted"
mkdir -p "$TMP/quoted/lean_sig_asm/NativeRustcX64/Code"
cat > "$TMP/quoted/lean_sig_asm/NativeRustcX64/Code/Evil.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
stmt_x64 "$TMP/quoted" <<'EOF'
module
public import NativeRustcX64.Code.«Evil»
EOF
NAME="module name in «»" \
  EXPECT="X64.lean:2: statement module forbids \`import NativeRustcX64.Code.«Evil»\`, a name written with «»" \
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
mkdir -p "$TMP/esc/formal/elf/Elf/X64/Sym" "$TMP/esc/vendor/formal/elf/Elf/X64/Sym"
printf 'def f := Parser.runParserCategory\n' | tee "$TMP/esc/formal/elf/Elf/X64/Sym/Tactic.lean" \
  > "$TMP/esc/vendor/formal/elf/Elf/X64/Sym/Tactic.lean"
NAME="allowed use at its exact path" expect_accept escape-scan.py "$TMP/esc/formal/elf/Elf/X64/Sym/Tactic.lean"
NAME="allowed use at another path with the same end" EXPECT="Tactic.lean:1: def f := Parser.runParserCategory" \
  expect_reject escape-scan.py "$TMP/esc/vendor/formal/elf/Elf/X64/Sym/Tactic.lean"

# 8. CODEOWNERS coverage tests (positive, missing transitive dep, ownerless last-match override,
#    owner that is not an `@` handle)
mkdir -p "$TMP/co_repo/formal" "$TMP/co_repo/.github"
make_tree "$TMP/co_repo/formal"
mkdir -p "$TMP/co_repo/formal/lean_sig_asm/Native/Sphincs"
cat > "$TMP/co_repo/formal/lean_sig_asm/Native/Sphincs/Layout.lean" <<'EOF'
module
def pkSize : Nat := 32
EOF
echo "module" > "$TMP/co_repo/formal/elf/Elf/ReadRegions.lean"
stmt_x64 "$TMP/co_repo/formal" <<'EOF'
module
public import Statement.LeanSphincs
public import Native.Sphincs.Layout
public import Elf.ReadRegions
def Foo : Prop := True
EOF
cat > "$TMP/co_repo/formal/lean_sig_asm/SphincsAsm/X64.lean" <<'EOF'
module
public import SphincsAsm.Statement.X64
EOF
# Only the files of `formal/elf` and `formal/lean_sig_asm` need owners: the statement's
# `Statement.LeanSphincs`, in the closure, and the CODEOWNERS file itself have none here.
cat > "$TMP/co_repo/.github/CODEOWNERS" <<'EOF'
/formal/lean_sig_asm/SphincsAsm/ @owner
/formal/lean_sig_asm/Native/Sphincs/Layout.lean @owner
/formal/elf/Elf/ReadRegions.lean @owner
EOF
NAME="--codeowners: the assembly projects' closure covered, nothing else owned" \
  expect_accept statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/formal"

grep -v 'Layout.lean' "$TMP/co_repo/.github/CODEOWNERS" > "$TMP/co_repo/.github/CODEOWNERS.missing"
NAME="--codeowners: missing transitive Layout.lean" \
  EXPECT="statement/guard file \`formal/lean_sig_asm/Native/Sphincs/Layout.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.missing" "$TMP/co_repo/formal"

grep -v 'ReadRegions.lean' "$TMP/co_repo/.github/CODEOWNERS" > "$TMP/co_repo/.github/CODEOWNERS.missing-elf"
NAME="--codeowners: missing formal/elf file in the closure" \
  EXPECT="statement/guard file \`formal/elf/Elf/ReadRegions.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.missing-elf" "$TMP/co_repo/formal"

cp "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/.github/CODEOWNERS.cleared"
echo "/formal/lean_sig_asm/Native/Sphincs/Layout.lean" >> "$TMP/co_repo/.github/CODEOWNERS.cleared"
NAME="--codeowners: ownerless last-match-wins override" \
  EXPECT="statement/guard file \`formal/lean_sig_asm/Native/Sphincs/Layout.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.cleared" "$TMP/co_repo/formal"

cp "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/.github/CODEOWNERS.handle"
echo "/formal/lean_sig_asm/Native/Sphincs/Layout.lean owner" >> "$TMP/co_repo/.github/CODEOWNERS.handle"
NAME="--codeowners: owner without @" \
  EXPECT="statement/guard file \`formal/lean_sig_asm/Native/Sphincs/Layout.lean\` has owners that are not \`@\` handles: owner" \
  expect_reject statement-scan.py --codeowners "$TMP/co_repo/.github/CODEOWNERS.handle" "$TMP/co_repo/formal"

# 9. `lean_prover_asm`: its statements may import the ingested programs, never a proof over them, and
#    its statement closure needs owners as the other two assembly projects' does.
make_prover_tree() {
  local d="$1"
  make_tree "$d"
  mkdir -p "$d/lean_prover_asm/ProverAsm/Statement/Transcript" \
    "$d/lean_prover_asm/NativeRustcProverX64/Transcript/Code" "$d/lean_prover_asm/NativeRustcProverX64/Transcript/Proof"
  cat > "$d/lean_prover_asm/lakefile.toml" <<'EOF'
name = "lean_prover_asm"
[[require]]
name = "Statement"
path = "../Statement"
[[require]]
name = "elf"
path = "../elf"
[[require]]
name = "lean_sig_asm"
path = "../lean_sig_asm"
[[lean_lib]]
name = "ProverAsm"
[[lean_lib]]
name = "NativeRustcProverX64"
EOF
  echo "module" > "$d/lean_prover_asm/NativeRustcProverX64/Transcript/Code/New.lean"
  echo "module" > "$d/lean_prover_asm/NativeRustcProverX64/Transcript/Proof/New.lean"
}
prover_stmt_x64() {
  cat > "$1/lean_prover_asm/ProverAsm/Statement/Transcript/X64.lean"
}

mkdir -p "$TMP/pa_repo/formal" "$TMP/pa_repo/.github"
make_prover_tree "$TMP/pa_repo/formal"
prover_stmt_x64 "$TMP/pa_repo/formal" <<'EOF'
module
public import Statement.LeanSphincs
public import NativeRustcProverX64.Transcript.Code.New
def Foo : Prop := True
EOF
cat > "$TMP/pa_repo/.github/CODEOWNERS" <<'EOF'
/formal/lean_prover_asm/ProverAsm/ @owner
/formal/lean_prover_asm/NativeRustcProverX64/Transcript/Code/ @owner
EOF
NAME="lean_prover_asm: a statement that imports an ingested program, its closure covered" \
  expect_accept statement-scan.py --codeowners "$TMP/pa_repo/.github/CODEOWNERS" "$TMP/pa_repo/formal"

grep -v 'ProverAsm/' "$TMP/pa_repo/.github/CODEOWNERS" > "$TMP/pa_repo/.github/CODEOWNERS.missing"
NAME="--codeowners: missing lean_prover_asm statement" \
  EXPECT="statement/guard file \`formal/lean_prover_asm/ProverAsm/Statement/Transcript/X64.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/pa_repo/.github/CODEOWNERS.missing" "$TMP/pa_repo/formal"

grep -v 'Code/' "$TMP/pa_repo/.github/CODEOWNERS" > "$TMP/pa_repo/.github/CODEOWNERS.missing-code"
NAME="--codeowners: missing lean_prover_asm ingested program in the closure" \
  EXPECT="statement/guard file \`formal/lean_prover_asm/NativeRustcProverX64/Transcript/Code/New.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/pa_repo/.github/CODEOWNERS.missing-code" "$TMP/pa_repo/formal"

# The root theorems of a block, `ProverAsm/Transcript/X64.lean` beside `ProverAsm/Statement/Transcript/`, need owners
# as `SphincsAsm/X64.lean` does.
mkdir -p "$TMP/pa_repo/formal/lean_prover_asm/ProverAsm/Transcript"
cat > "$TMP/pa_repo/formal/lean_prover_asm/ProverAsm/Transcript/X64.lean" <<'EOF'
module
public import ProverAsm.Statement.Transcript.X64
EOF
NAME="lean_prover_asm: a block's root theorems covered" \
  expect_accept statement-scan.py --codeowners "$TMP/pa_repo/.github/CODEOWNERS" "$TMP/pa_repo/formal"
sed 's|/ProverAsm/ @owner|/ProverAsm/Statement/ @owner|' "$TMP/pa_repo/.github/CODEOWNERS" \
  > "$TMP/pa_repo/.github/CODEOWNERS.missing-root"
NAME="--codeowners: missing lean_prover_asm root theorems of a block" \
  EXPECT="statement/guard file \`formal/lean_prover_asm/ProverAsm/Transcript/X64.lean\` has no CODEOWNERS rule with owners" \
  expect_reject statement-scan.py --codeowners "$TMP/pa_repo/.github/CODEOWNERS.missing-root" "$TMP/pa_repo/formal"

make_prover_tree "$TMP/pa_proof"
prover_stmt_x64 "$TMP/pa_proof" <<'EOF'
module
public import NativeRustcProverX64.Transcript.Proof.New
EOF
NAME="lean_prover_asm: a statement that imports a proof" \
  EXPECT="X64.lean:2: statement module forbids \`import NativeRustcProverX64.Transcript.Proof.New\`" \
  expect_reject statement-scan.py "$TMP/pa_proof"

echo "ALL SCANNER TESTS PASSED"
