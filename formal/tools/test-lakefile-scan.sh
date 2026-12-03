#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each lakefile below but the clean ones sets
# `debug.skipKernelTC` for Lake (the TOML ones through escapes that a search of the text does not see),
# passes arguments to `lean` or loads native code into it, or requires a package by a moving `rev`. A
# reject case passes only with its expected message, and a crash of the scanner fails the test.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

expect_status() {
  local expected=$1 name=$2 actual=0
  python3 -I "$here/lakefile-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ] || grep -q '^Traceback' "$work/$name.out"; then
    cat "$work/$name.out"
    printf '%s: expected exit %s without a crash, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

# Fails unless the scan of `$1` printed the line `$2`, given without the lakefile's path.
expect_hit() {
  if ! grep -F -- "$2" "$work/$1.out"; then
    cat "$work/$1.out"
    printf '%s: expected the hit %s\n' "$1" "$2" >&2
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
expect_hit plain 'key `lean_lib[0].leanOptions.debug`'

toml escaped_dotted_key '[lean_lib.leanOptions]
"deb\u0075g"."skipKernel\u0054C" = true'
expect_status 1 escaped_dotted_key
expect_hit escaped_dotted_key 'key `lean_lib[0].leanOptions.debug`'

toml escaped_inline_table 'leanOptions = { debug = { "skipKernel\u0054C" = true } }'
expect_status 1 escaped_inline_table
expect_hit escaped_inline_table 'key `lean_lib[0].leanOptions.debug.skipKernelTC`'

toml escaped_argument 'moreLeanArgs = ["-Ddeb\u0075g.skipKernel\u0054C=true"]'
expect_status 1 escaped_argument
expect_hit escaped_argument "'-Ddebug.skipKernelTC=true'"

# Keys that pass arguments to `lean` or load native code into it, whatever they hold.
for key in plugins dynlibs moreLeanArgs weakLeanArgs moreServerOptions; do
  toml "arg_$key" "$key = [\"x\"]"
  expect_status 1 "arg_$key"
  expect_hit "arg_$key" "key \`lean_lib[0].$key\`"
done
toml arg_package_level ''
sed -i '1a plugins = ["libx.so"]' "$work/arg_package_level/p/lakefile.toml"
expect_status 1 arg_package_level
expect_hit arg_package_level 'key `plugins`'

# Dependencies: a path or a git commit hash or release tag pins the source; a branch does not.
toml pinned '[[require]]
name = "a"
path = "../a"

[[require]]
name = "b"
git = "https://example.com/b"
rev = "6930e39c710ac5e5307612e985f97520858023ab"

[[require]]
name = "c"
git = "https://example.com/c"
rev = "v4.36.0"'
expect_status 0 pinned

toml branch_rev '[[require]]
name = "b"
git = "https://example.com/b"
rev = "main"'
expect_status 1 branch_rev
expect_hit branch_rev "\`require\` 'b' has \`rev\` 'main', neither a 40-digit commit hash nor a release tag"

toml short_rev '[[require]]
name = "b"
git = "https://example.com/b"
rev = "6930e39c"'
expect_status 1 short_rev
expect_hit short_rev "\`require\` 'b' has \`rev\` '6930e39c', neither a 40-digit commit hash nor a release tag"

toml no_rev '[[require]]
name = "b"
git = "https://example.com/b"'
expect_status 1 no_rev
expect_hit no_rev "\`require\` 'b' has \`rev\` None, neither a 40-digit commit hash nor a release tag"

toml reservoir '[[require]]
name = "b"
scope = "someone"'
expect_status 1 reservoir
expect_hit reservoir "\`require\` 'b' names neither a \`path\` nor a \`git\` repository"

# The fetched checkout of a package in `SCANNED_PACKAGES`: its lakefile is read by the same rules.
kraken='[[require]]
name = "Kraken"
git = "https://example.com/kraken"
rev = "6930e39c710ac5e5307612e985f97520858023ab"'
toml kraken_clean "$kraken"
mkdir -p "$work/kraken_clean/p/.lake/packages/Kraken"
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\n' > "$work/kraken_clean/p/.lake/packages/Kraken/lakefile.toml"
expect_status 0 kraken_clean

toml kraken_plugin "$kraken"
mkdir -p "$work/kraken_plugin/p/.lake/packages/Kraken"
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\nmoreLeanArgs = ["-Dx"]\n' \
  > "$work/kraken_plugin/p/.lake/packages/Kraken/lakefile.toml"
expect_status 1 kraken_plugin
expect_hit kraken_plugin '/p/.lake/packages/Kraken/lakefile.toml: key `lean_lib[0].moreLeanArgs`'

toml kraken_lean "$kraken"
mkdir -p "$work/kraken_lean/p/.lake/packages/Kraken"
printf 'import Lake\n' > "$work/kraken_lean/p/.lake/packages/Kraken/lakefile.lean"
expect_status 1 kraken_lean
expect_hit kraken_lean "/p/.lake/packages/Kraken/lakefile.lean: a scanned package's lakefile is TOML, not Lean"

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
expect_hit lean_lakefile "a project's lakefile is TOML, not Lean"

echo "lakefile-scan: all cases behave"
