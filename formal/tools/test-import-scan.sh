#!/usr/bin/env bash
# Tests `import-scan.py` on small projects: each file below but the clean ones imports a module the
# project does not allow, in a layout that a search of import lines alone does not see.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

case_() {
  local name=$1 expected=$2 actual=0
  mkdir -p "$work/$name"
  cat > "$work/$name/A.lean"
  python3 -I "$here/import-scan.py" "$work/$name" --allow Std.Data.HashMap P. --allow-all P.Data. > "$work/$name.out" 2>&1 \
    || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

case_ clean 0 <<'LEAN'
module

public import P.B
import all P.Data.C
meta import Std.Data.HashMap
/-! `import Lean` in a docstring is no import. -/
public section
import Lean
LEAN
case_ commented 0 <<'LEAN'
/- a comment /- nested -/ import Lean -/
-- import Lean
import P.B
LEAN
case_ two_on_a_line 1 <<'LEAN'
public import P.B import Lean.Elab
LEAN
case_ after_module 1 <<'LEAN'
module public import Lean.Elab
LEAN
case_ after_comment 1 <<'LEAN'
/- x -/ import Mathlib.Tactic
LEAN
case_ import_all 1 <<'LEAN'
import all P.B
LEAN
case_ split_lines 1 <<'LEAN'
public
  import
    Mathlib.Tactic
LEAN
case_ after_prelude 1 <<'LEAN'
module

prelude
public import Mathlib.Tactic
LEAN
case_ quoted_name 1 <<'LEAN'
import P.«a b»
import Lean.Elab
LEAN
case_ quoted_comment 1 <<'LEAN'
import P.«a--b» import Lean.Elab
LEAN
case_ bare_prefix 1 <<'LEAN'
import P
LEAN
# Lean's `whitespace` skips the character after `/-` before it counts nesting: `/-/- x -/` is one comment.
case_ nested_opener 1 <<'LEAN'
module
/-/- x -/
public import Lean.Elab
import all Statement.LeanVm
-- -/
public import P.B
LEAN
case_ nested_opener_eof 1 <<'LEAN'
module
/-/- x -/
public import Lean.Elab
LEAN
case_ nested_real 0 <<'LEAN'
/- a /- b -/ import Lean -/
import P.B
LEAN
# `/-!` and `/--` are tokens that end the header.
case_ doc_ends_header 0 <<'LEAN'
import P.B
/-! doc /-/- -/
import Lean
LEAN
case_ exact_entry 1 <<'LEAN'
import Std.Data.HashMapEvil
LEAN
case_ exact_entry_ok 0 <<'LEAN'
import Std.Data.HashMap
LEAN
# A symbolic link out of the project, and a project with no Lean file.
mkdir -p "$work/linked" "$work/outside"
echo 'import Mathlib.Tactic' > "$work/outside/B.lean"
echo 'import P.B' > "$work/linked/A.lean"
ln -s "$work/outside" "$work/linked/D"
expect_fail() {
  if python3 -I "$here/import-scan.py" "$1" --allow Std.Data.HashMap P. > "$work/out" 2>&1; then
    cat "$work/out"; printf '%s: expected a failure\n' "$1" >&2; exit 1
  fi
}
expect_fail "$work/linked"
mkdir -p "$work/empty"
expect_fail "$work/empty"
expect_fail "$work/missing"
# A byte order mark before the header.
mkdir -p "$work/bom"
printf '\xef\xbb\xbfimport P.B\n' > "$work/bom/A.lean"
if python3 -I "$here/import-scan.py" "$work/bom" --allow P. > "$work/bom.out" 2>&1; then
  printf 'bom: expected failure\n' >&2
  exit 1
fi
grep -F "a byte order mark" "$work/bom.out" > /dev/null

echo "import-scan: all cases behave"
