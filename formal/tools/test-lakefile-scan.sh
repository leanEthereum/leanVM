#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each lakefile below but the clean ones sets
# `debug.skipKernelTC` for Lake, the TOML ones through escapes that a search of the text does not see,
# or makes the statement require a package.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

expect_status() {
  local expected=$1 name=$2 actual=0
  python3 -I "$here/lakefile-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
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

# The statement requires nothing, in any spelling TOML accepts.
statement() {
  mkdir -p "$work/$1/Statement"
  printf 'name = "statement"\n%s\n\n[[lean_lib]]\nname = "Statement"\nsrcDir = ".."\n%s\n' "$2" "${3:-}" \
    > "$work/$1/Statement/lakefile.toml"
}
statement statement_clean ''
expect_status 0 statement_clean

statement statement_second_lib '' '
[[lean_lib]]
name = "Std"
srcDir = "../lean_vm"'
expect_status 1 statement_second_lib

statement statement_roots '' 'roots = ["Std.Evil"]'
expect_status 1 statement_roots

statement statement_args 'moreLeanArgs = ["--load-dynlib=x.so"]'
expect_status 1 statement_args

statement statement_spaced '[[ require ]]
name = "mathlib"'
expect_status 1 statement_spaced
grep -F "the statement requires a package" "$work/statement_spaced.out"

statement statement_inline 'require = [{ name = "mathlib" }]'
expect_status 1 statement_inline

statement statement_manifest ''
printf '{"version": "1.1.0", "packages": [{"name": "mathlib"}]}\n' > "$work/statement_manifest/Statement/lake-manifest.json"
expect_status 1 statement_manifest

echo "lakefile-scan: all cases behave"
