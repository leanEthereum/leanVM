#!/usr/bin/env bash
# Regression tests for `formal/tools/statement-scan.py` and `formal/tools/escape-scan.py`.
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
EOF
  echo "module" > "$d/elf/Elf/X64/Sym/Run.lean"
  echo "module" > "$d/Statement/LeanSphincs.lean"
}

expect_stmt_fail() {
  local name="$1" dir="$2"
  if python3 -I "$TOOLS/statement-scan.py" "$dir" >/dev/null 2>&1; then
    echo "FAIL: statement-scan.py unexpectedly passed ($name)" >&2
    exit 1
  fi
  echo "PASS [reject] statement-scan: $name"
}

expect_stmt_ok() {
  local name="$1" dir="$2"
  if ! python3 -I "$TOOLS/statement-scan.py" "$dir"; then
    echo "FAIL: statement-scan.py unexpectedly failed ($name)" >&2
    exit 1
  fi
  echo "PASS [accept] statement-scan: $name"
}

# 0. Control: clean statement passes
make_tree "$TMP/clean"
cat > "$TMP/clean/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'EOF'
module
public import Statement.LeanSphincs
def Foo : Prop := True
EOF
expect_stmt_ok "clean statement" "$TMP/clean"

# 1. Direct proof import rejected
make_tree "$TMP/direct"
cat > "$TMP/direct/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
expect_stmt_fail "direct Sym import" "$TMP/direct"

# 2. `prelude` bypass rejected
make_tree "$TMP/prelude"
cat > "$TMP/prelude/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'EOF'
module
prelude
public import Init
public import Elf.X64.Sym.Run
EOF
expect_stmt_fail "prelude before forbidden import" "$TMP/prelude"

# 3. >4096-byte comment splitting `import` rejected
make_tree "$TMP/longhdr"
python3 - "$TMP/longhdr/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'PY'
import sys
pad = "/- " + ("a" * 4090) + " -/\n"
with open(sys.argv[1], "w") as f:
    f.write("module\n" + pad + "public import Elf.X64.Sym.Run\n")
PY
expect_stmt_fail "4096-byte split header" "$TMP/longhdr"

# 4. Transitive import via unscanned `Native/Statement.lean` rejected
make_tree "$TMP/trans"
cat > "$TMP/trans/lean_sig_asm/Native/Statement.lean" <<'EOF'
module
public import Elf.X64.Sym.Run
EOF
cat > "$TMP/trans/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'EOF'
module
public import Native.Statement
EOF
expect_stmt_fail "transitive Native.Statement -> Sym" "$TMP/trans"

# 5. Inline axiom / theorem in statement file rejected
make_tree "$TMP/inline_ax"
cat > "$TMP/inline_ax/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'EOF'
module
axiom bar : False
EOF
expect_stmt_fail "inline axiom" "$TMP/inline_ax"

make_tree "$TMP/inline_thm"
cat > "$TMP/inline_thm/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'EOF'
module
theorem bad : True := by trivial
EOF
expect_stmt_fail "inline theorem" "$TMP/inline_thm"

# 6. escape-scan.py tests (in a temporary git repo)
mkdir -p "$TMP/esc"
git -C "$TMP/esc" init -q
cat > "$TMP/esc/subtype_comment.lean" <<'EOF'
def S := {x : Int //-1 < x}
theorem two : True := by native_decide
-- -/
EOF
if python3 -I "$TOOLS/escape-scan.py" "$TMP/esc/subtype_comment.lean" >/dev/null 2>&1; then
  echo "FAIL: escape-scan.py missed native_decide after {//-}" >&2
  exit 1
fi
echo "PASS [reject] escape-scan: {//-} subtype does not open block comment"

cat > "$TMP/esc/runcmd_escape.lean" <<'EOF'
run_cmd do
  let o := Lean.Options.empty.setBool (`debug ++ `skipKernelTC) true
  Lean.addDecl (.thmDecl { name := `oops, levelParams := [], type := .const `False [], value := .const `False [] })
EOF
if python3 -I "$TOOLS/escape-scan.py" "$TMP/esc/runcmd_escape.lean" >/dev/null 2>&1; then
  echo "FAIL: escape-scan.py missed run_cmd + setBool + addDecl" >&2
  exit 1
fi
echo "PASS [reject] escape-scan: run_cmd + setBool + addDecl rejected outside allowlist"

# 7. CODEOWNERS coverage tests (positive, missing transitive dep, ownerless last-match override)
mkdir -p "$TMP/co_repo/formal" "$TMP/co_repo/.github"
make_tree "$TMP/co_repo/formal"
mkdir -p "$TMP/co_repo/formal/lean_sig_asm/Native/Sphincs"
cat > "$TMP/co_repo/formal/lean_sig_asm/Native/Sphincs/Layout.lean" <<'EOF'
module
def pkSize : Nat := 32
EOF
cat > "$TMP/co_repo/formal/lean_sig_asm/SphincsAsm/Statement/X64.lean" <<'EOF'
module
public import Statement.LeanSphincs
public import Native.Sphincs.Layout
def Foo : Prop := True
EOF
cat > "$TMP/co_repo/formal/lean_sig_asm/SphincsAsm/X64.lean" <<'EOF'
module
public import SphincsAsm.Statement.X64
EOF
cat > "$TMP/co_repo/.github/CODEOWNERS" <<'EOF'
/.github/CODEOWNERS @owner
/formal/Statement/ @owner
/formal/lean_sig_asm/SphincsAsm/ @owner
/formal/lean_sig_asm/Native/Sphincs/Layout.lean @owner
EOF
if ! python3 -I "$TOOLS/statement-scan.py" --codeowners "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/formal"; then
  echo "FAIL: statement-scan.py --codeowners rejected complete CODEOWNERS" >&2
  exit 1
fi
echo "PASS [accept] statement-scan --codeowners: full transitive closure covered"

# Remove transitive Layout.lean rule -> must reject
grep -v 'Layout.lean' "$TMP/co_repo/.github/CODEOWNERS" > "$TMP/co_repo/.github/CODEOWNERS.missing"
if python3 -I "$TOOLS/statement-scan.py" --codeowners "$TMP/co_repo/.github/CODEOWNERS.missing" "$TMP/co_repo/formal" >/dev/null 2>&1; then
  echo "FAIL: statement-scan.py --codeowners missed uncovered transitive dependency" >&2
  exit 1
fi
echo "PASS [reject] statement-scan --codeowners: missing transitive Layout.lean rejected"

# Append ownerless rule overriding Layout.lean (last-match-wins) -> must reject
cp "$TMP/co_repo/.github/CODEOWNERS" "$TMP/co_repo/.github/CODEOWNERS.cleared"
echo "/formal/lean_sig_asm/Native/Sphincs/Layout.lean" >> "$TMP/co_repo/.github/CODEOWNERS.cleared"
if python3 -I "$TOOLS/statement-scan.py" --codeowners "$TMP/co_repo/.github/CODEOWNERS.cleared" "$TMP/co_repo/formal" >/dev/null 2>&1; then
  echo "FAIL: statement-scan.py --codeowners missed ownerless last-match override" >&2
  exit 1
fi
echo "PASS [reject] statement-scan --codeowners: ownerless last-match-wins override rejected"

echo "ALL SCANNER TESTS PASSED"
