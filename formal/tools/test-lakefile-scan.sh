#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each case below but the clean ones sets
# `debug.skipKernelTC` for Lake, the TOML ones through escapes that a search of the text does not see,
# makes the statement require a package, or points a proof project at another statement than
# `Statement/`'s, through its lakefile, its manifest or a module of its own.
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

TC='leanprover/lean4:v4.36.0'
toml() {
  mkdir -p "$work/$1/fast_fields"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/fast_fields/lean-toolchain"
  printf 'name = "fast_fields"\n\n[leanOptions]\nautoImplicit = false\n\n[[lean_lib]]\nname = "FastFields"\n%s\n' "$2" \
    > "$work/$1/fast_fields/lakefile.toml"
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

# A plugin or native library runs code inside Lean, which can skip the kernel however it likes.
toml plugin 'moreLeanArgs = ["--plugin=evil.so"]'
expect_status 1 plugin
toml plugins_key 'plugins = ["evil"]'
expect_status 1 plugins_key

# Lake reads a `lakefile.lean` before the `lakefile.toml` beside it.
toml lean_lakefile ''
cat > "$work/lean_lakefile/fast_fields/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL
package fast_fields
@[default_target] lean_lib FastFields where
  leanOptions := #[⟨(`debug).str ("skipKernel" ++ "TC"), true⟩]
LEAN
expect_status 1 lean_lakefile
grep -F "a project's lakefile is TOML, not Lean" "$work/lean_lakefile.out"

# The statement requires nothing, in any spelling TOML accepts.
statement() {
  mkdir -p "$work/$1/Statement"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/Statement/lean-toolchain"
  printf 'name = "statement"\ndefaultTargets = ["Statement"]\n%s\n\n[leanOptions]\nwarningAsError = true\nautoImplicit = false\nrelaxedAutoImplicit = false\npp.unicode.fun = true\n\n[[lean_lib]]\nname = "Statement"\nsrcDir = ".."\n%s\n' "$2" "${3:-}" \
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

# A glob outside `Statement` builds a sibling directory's module, as `srcDir = ".."` reaches it.
statement statement_glob_ok '' 'globs = ["Statement.Theorems", "Statement.Verifier.+"]'
expect_status 0 statement_glob_ok
statement statement_glob_std '' 'globs = ["Statement.Theorems", "Std.Evil"]'
expect_status 1 statement_glob_std
statement statement_glob_prefix '' 'globs = ["StatementEvil.X"]'
expect_status 1 statement_glob_prefix

statement glob_dotdot '' 'globs = ["Statement.«..».common.Common.Defs", "Statement.+"]'
expect_status 1 glob_dotdot
statement glob_guillemet '' 'globs = ["Statement.«X»"]'
expect_status 1 glob_guillemet

# `defaultTargets` is exactly the statement's library.
statement default_none ''
sed -i.bak '/^defaultTargets/d' "$work/default_none/Statement/lakefile.toml"
expect_status 1 default_none
statement default_empty ''
sed -i.bak 's/^defaultTargets.*/defaultTargets = []/' "$work/default_empty/Statement/lakefile.toml"
expect_status 1 default_empty

# The options that fix how the statement elaborates are exactly these.
statement_options() {
  mkdir -p "$work/$1/Statement"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/Statement/lean-toolchain"
  printf 'name = "statement"\ndefaultTargets = ["Statement"]\n%s\n[[lean_lib]]\nname = "Statement"\nsrcDir = ".."\n' "$2" \
    > "$work/$1/Statement/lakefile.toml"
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

# A proof project requires the statement at exactly `../Statement` and declares no library `Statement`.
# `proof` writes a clean statement and `lean_vm`, its lakefile's requirement ($2) and libraries ($3), with
# a manifest whose one entry is the statement's.
ENTRY='{"type": "path", "scope": "", "name": "statement", "manifestFile": "lake-manifest.json", "inherited": false, "dir": "../Statement", "copy": false, "configFile": "lakefile.toml"}'
manifest() {
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [%s], "name": "«lean-vm»", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "$2" > "$work/$1/lean_vm/lake-manifest.json"
}
proof() {
  statement "$1" ''
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "statement", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    > "$work/$1/Statement/lake-manifest.json"
  mkdir -p "$work/$1/lean_vm"
  echo "$TC" > "$work/$1/lean_vm/lean-toolchain"
  printf 'name = "lean-vm"\n%s\n[[lean_lib]]\nname = "LeanVM"\n%s\n' "$2" "${3:-}" > "$work/$1/lean_vm/lakefile.toml"
  manifest "$1" "$ENTRY"
}
PIN='[[require]]
name = "statement"
path = "../Statement"'
proof proof_ok "$PIN"
expect_status 0 proof_ok
proof proof_none ''
expect_status 1 proof_none
proof proof_other_path '[[require]]
name = "statement"
path = "../tools/NotTheStatement"'
expect_status 1 proof_other_path
proof proof_git '[[require]]
name = "statement"
git = "https://example.com/statement"'
expect_status 1 proof_git
proof proof_other_name '[[require]]
name = "shadow"
path = "../Statement"'
expect_status 1 proof_other_name
proof proof_shadow "$PIN" '
[[lean_lib]]
name = "Statement"
srcDir = "shadow"'
expect_status 1 proof_shadow
# Lake trims nothing: a requirement ` statement` by path is a second package, from a shadow directory.
proof name_trim "$PIN
[[require]]
name = \" statement\"
path = \"../lean_vm/shadow\""
expect_status 1 name_trim
proof require_source "$PIN
[[require]]
name = \"shadow\"
source = { type = \"path\", dir = \"../lean_vm/shadow\" }"
expect_status 1 require_source
proof require_copy '[[require]]
name = "statement"
path = "../Statement"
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
manifest manifest_dir "${ENTRY/..\/Statement/../lean_vm/shadow}"
expect_status 1 manifest_dir
grep -F "no entry \`statement\` at" "$work/manifest_dir.out"
proof manifest_cfg "$PIN"
manifest manifest_cfg "${ENTRY/\"configFile\": \"lakefile.toml\"/\"configFile\": \"../lean_vm/alt.lean\"}"
expect_status 1 manifest_cfg
proof manifest_manifest_file "$PIN"
manifest manifest_manifest_file "${ENTRY/\"manifestFile\": \"lake-manifest.json\"/\"manifestFile\": \"../lean_vm/m.json\"}"
expect_status 1 manifest_manifest_file
proof manifest_copy "$PIN"
manifest manifest_copy "${ENTRY/\"copy\": false/\"copy\": true}"
expect_status 1 manifest_copy
proof manifest_none "$PIN"
manifest manifest_none ''
expect_status 1 manifest_none
proof manifest_twice "$PIN"
manifest manifest_twice "$ENTRY, ${ENTRY/..\/Statement/../lean_vm/shadow}"
expect_status 1 manifest_twice
proof manifest_git "$PIN"
manifest manifest_git '{"url": "https://example.com/statement", "type": "git", "subDir": null, "scope": "", "rev": "0000000000000000000000000000000000000000", "name": "statement", "manifestFile": "lake-manifest.json", "inputRev": "main", "inherited": false, "configFile": "lakefile.toml"}'
expect_status 1 manifest_git
proof manifest_extra "$PIN"
manifest manifest_extra "$ENTRY, ${ENTRY/\"name\": \"statement\", \"manifestFile\": \"lake-manifest.json\", \"inherited\": false, \"dir\": \"..\/Statement\"/\"name\": \"shadow\", \"manifestFile\": \"lake-manifest.json\", \"inherited\": false, \"dir\": \"shadow\"}"
expect_status 1 manifest_extra
proof manifest_packages_dir "$PIN"
sed -i.bak 's|"packagesDir": ".lake/packages"|"packagesDir": "../lean_vm/pkgs"|' "$work/manifest_packages_dir/lean_vm/lake-manifest.json"
expect_status 1 manifest_packages_dir
proof overrides "$PIN"
mkdir -p "$work/overrides/lean_vm/.lake"
echo "{\"version\": \"1.3.0\", \"packages\": [${ENTRY/..\/Statement/../lean_vm/shadow}]}" > "$work/overrides/lean_vm/.lake/package-overrides.json"
expect_status 1 overrides

# A Lean lakefile, or a TOML one, below a project.
proof nested_lean "$PIN"
mkdir -p "$work/nested_lean/lean_vm/sub"
printf 'import Lake\nopen Lake DSL\npackage sub\nlean_lib Sub\n' > "$work/nested_lean/lean_vm/sub/lakefile.lean"
expect_status 1 nested_lean
proof nested_toml "$PIN"
mkdir -p "$work/nested_toml/lean_vm/sub"
printf 'name = "sub"\n' > "$work/nested_toml/lean_vm/sub/lakefile.toml"
expect_status 1 nested_toml

# A library's roots and globs stay under the project's own prefixes: a root `Statement` from another
# directory shadows the statement's modules.
proof shadow_roots "$PIN" '
[[lean_lib]]
name = "Shadow"
srcDir = "shadow"
roots = ["Statement"]'
expect_status 1 shadow_roots
proof shadow_globs "$PIN" '
[[lean_lib]]
name = "Shadow"
srcDir = "shadow"
globs = ["Statement.+"]'
expect_status 1 shadow_globs
proof shadow_name "$PIN" '
[[lean_lib]]
name = "Statement.Theorems"'
expect_status 1 shadow_name
proof shadow_sibling "$PIN" '
[[lean_lib]]
name = "Shadow"
roots = "Common.Defs"'
expect_status 1 shadow_sibling
proof shadow_exe "$PIN" '
[[lean_exe]]
name = "x"
root = "Statement.Theorems"
srcDir = "shadow"'
expect_status 1 shadow_exe
proof own_roots "$PIN" '
[[lean_lib]]
name = "Literals"
roots = ["LeanVM.Guest.DataLit"]

[[lean_exe]]
name = "leanvm-verify"
root = "LeanvmVerify"
srcDir = "cli"'
expect_status 0 own_roots

# A glob `Statement` builds `FORMAL_DIR/Statement.lean` as the module `Statement`.
statement glob_root '' 'globs = ["Statement", "Statement.Theorems"]'
expect_status 1 glob_root
statement statement_file ''
touch "$work/statement_file/Statement.lean"
expect_status 1 statement_file

# Every `lean-toolchain` is the root's, an official release.
statement toolchain_ok ''
expect_status 0 toolchain_ok
statement toolchain_other ''
echo 'leanprover/lean4:v4.35.0' > "$work/toolchain_other/Statement/lean-toolchain"
expect_status 1 toolchain_other
statement toolchain_nightly ''
echo 'leanprover/lean4:nightly-evil' > "$work/toolchain_nightly/lean-toolchain"
echo 'leanprover/lean4:nightly-evil' > "$work/toolchain_nightly/Statement/lean-toolchain"
expect_status 1 toolchain_nightly
statement toolchain_missing ''
rm "$work/toolchain_missing/Statement/lean-toolchain"
expect_status 1 toolchain_missing
statement toolchain_fork ''
echo 'evil/lean4:v4.36.0' > "$work/toolchain_fork/lean-toolchain"
echo 'evil/lean4:v4.36.0' > "$work/toolchain_fork/Statement/lean-toolchain"
expect_status 1 toolchain_fork

# Keys that pass arguments to `lean` or load native code into it, whatever they hold, in any spelling.
for key in dynlibs moreServerOptions more_lean_args; do
  toml "arg_$key" "$key = [\"x\"]"
  expect_status 1 "arg_$key"
  grep -F "key \`lean_lib[0].$key\`" "$work/arg_$key.out"
done
toml arg_package_level ''
# A line after the first, portably (BSD `sed` has no one-line `a`).
f="$work/arg_package_level/fast_fields/lakefile.toml"
{ head -n 1 "$f"; echo 'plugins = ["libx.so"]'; tail -n +2 "$f"; } > "$f.new" && mv "$f.new" "$f"
expect_status 1 arg_package_level
grep -F 'key `plugins`' "$work/arg_package_level.out"

# Dependencies: a git commit hash or release tag pins the source; a branch does not. `requires` writes
# the requirements ($2) after the library, with a manifest of the entries $3.
requires() {
  toml "$1" "
$2"
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [%s], "name": "fast_fields", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "${3:-}" > "$work/$1/fast_fields/lake-manifest.json"
}
# A manifest's `git` entry: name $1, url $2, `rev` $3, `inputRev` $4.
git_entry() {
  printf '{"url": "%s", "type": "git", "subDir": null, "scope": "", "rev": "%s", "name": "%s", "manifestFile": "lake-manifest.json", "inputRev": "%s", "inherited": false, "configFile": "lakefile.toml"}' \
    "$2" "$3" "$1" "$4"
}
B=6930e39c710ac5e5307612e985f97520858023ab
C=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
B_ENTRY=$(git_entry b https://example.com/b $B $B)
# A tag's entry keeps the tag as `inputRev` and the commit it named as `rev`.
C_ENTRY=$(git_entry c https://example.com/c $C v4.36.0)
requires pinned '[[require]]
name = "b"
git = "https://example.com/b"
rev = "6930e39c710ac5e5307612e985f97520858023ab"

[[require]]
name = "c"
git = "https://example.com/c"
rev = "v4.36.0"' "$B_ENTRY, $C_ENTRY"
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

# Lake checks out the manifest entry's `rev`, and only warns when the lakefile's `rev` differs from the
# entry's `inputRev`: a commit hash must be the entry's `rev` and `inputRev`, a tag its `inputRev`.
B_REQ="[[require]]
name = \"b\"
git = \"https://example.com/b\"
rev = \"$B\""
C_REQ='[[require]]
name = "c"
git = "https://example.com/c"
rev = "v4.36.0"'
requires entry_rev "$B_REQ" "$(git_entry b https://example.com/b $C $B)"
expect_status 1 entry_rev
grep -F "\`require\` 'b' has \`rev\` '$B' in lakefile.toml, but the manifest entry has \`inputRev\` '$B' and \`rev\` '$C', which Lake builds" "$work/entry_rev.out"
requires entry_input_rev "$B_REQ" "$(git_entry b https://example.com/b $B main)"
expect_status 1 entry_input_rev
grep -F "\`require\` 'b' has \`rev\` '$B' in lakefile.toml, but the manifest entry has \`inputRev\` 'main' and \`rev\` '$B'" "$work/entry_input_rev.out"
requires entry_missing "$B_REQ"
expect_status 1 entry_missing
grep -F "\`require\` 'b' (\`rev\` '$B' in lakefile.toml) has no \`git\` entry in the manifest" "$work/entry_missing.out"
requires entry_url "$B_REQ" "$(git_entry b https://example.com/other $B $B)"
expect_status 1 entry_url
grep -F "\`require\` 'b' has \`url\` 'https://example.com/b' in lakefile.toml, but the manifest entry has 'https://example.com/other'" "$work/entry_url.out"
requires entry_scope "$C_REQ
scope = \"someone\"" "$C_ENTRY"
expect_status 1 entry_scope
grep -F "\`require\` 'c' has \`scope\` 'someone' in lakefile.toml, but the manifest entry has ''" "$work/entry_scope.out"
# Lake builds from the entry's `subDir`, whatever the lakefile's.
B_SUB=$(git_entry b https://example.com/b $B $B)
requires entry_subdir "$B_REQ" "${B_SUB/\"subDir\": null/\"subDir\": \"sub\"}"
expect_status 1 entry_subdir
grep -F "\`require\` 'b' has \`subDir\` None in lakefile.toml, but the manifest entry has 'sub'" "$work/entry_subdir.out"
requires subdir_ok "$B_REQ
subDir = \"sub\"" "${B_SUB/\"subDir\": null/\"subDir\": \"sub\"}"
expect_status 0 subdir_ok
# Lake reads `git = { url, subDir }` too, with `rev` beside `git`, not in its table.
TABLE_REQ="[[require]]
name = \"b\"
git = { url = \"https://example.com/b\", subDir = \"sub\" }
rev = \"$B\""
requires git_table "$TABLE_REQ" "${B_SUB/\"subDir\": null/\"subDir\": \"sub\"}"
expect_status 0 git_table
requires git_table_subdir "$TABLE_REQ" "$B_SUB"
expect_status 1 git_table_subdir
grep -F "\`require\` 'b' has \`subDir\` 'sub' in lakefile.toml, but the manifest entry has None" "$work/git_table_subdir.out"
requires git_table_rev "[[require]]
name = \"b\"
git = { url = \"https://example.com/b\", rev = \"$C\" }
rev = \"$B\"" "$B_SUB"
expect_status 1 git_table_rev
grep -F "\`require\` 'b' has a \`rev\` in its \`git\` table, which Lake does not read" "$work/git_table_rev.out"
requires tag_other "$C_REQ" "$(git_entry c https://example.com/c $C v4.35.0)"
expect_status 1 tag_other
grep -F "\`require\` 'c' has \`rev\` 'v4.36.0' in lakefile.toml, but the manifest entry has \`inputRev\` 'v4.35.0'" "$work/tag_other.out"

# Copies of the real projects' lakefiles, manifests and toolchains: `real` copies the projects $2...
real() {
  local name=$1 p
  shift
  mkdir -p "$work/$name"
  cp "$here/../lean-toolchain" "$work/$name/"
  for p in "$@"; do
    mkdir -p "$work/$name/$p"
    cp "$here/../$p/lakefile.toml" "$here/../$p/lake-manifest.json" "$here/../$p/lean-toolchain" "$work/$name/$p/"
  done
}
all=()
for f in "$here"/../*/lakefile.toml; do all+=("$(basename "$(dirname "$f")")"); done
real real_all "${all[@]}"
expect_status 0 real_all
# Another commit of Kraken's repository in `elf`'s lakefile, its manifest untouched: Lake builds the
# manifest's commit with a warning.
OTHER=019a72cb0f494d26cdceefb2fd40aad19f704ed9
pin=$(sed -n 's/^rev = "\([0-9a-f]\{40\}\)"$/\1/p' "$here/../elf/lakefile.toml")
real elf_kraken elf
sed -i.bak "s/^rev = \"$pin\"$/rev = \"$OTHER\"/" "$work/elf_kraken/elf/lakefile.toml"
expect_status 1 elf_kraken
grep -F "/elf_kraken/elf/lake-manifest.json: \`require\` 'Kraken' has \`rev\` '$OTHER' in lakefile.toml, but the manifest entry has \`inputRev\` '$pin' and \`rev\` '$pin', which Lake builds" "$work/elf_kraken.out"
real sig_kraken Statement elf lean_sig_asm
expect_status 0 sig_kraken
sed -i.bak "s/^rev = \"$pin\"$/rev = \"$OTHER\"/" "$work/sig_kraken/lean_sig_asm/lakefile.toml"
expect_status 1 sig_kraken
grep -F "/sig_kraken/lean_sig_asm/lake-manifest.json: \`require\` 'Kraken' has \`rev\` '$OTHER'" "$work/sig_kraken.out"
# A release tag other than the manifest's `inputRev`, the entry's `rev` the commit of the old tag.
real sig_tag Statement elf lean_sig_asm
sed -i.bak 's/^rev = "v4.36.0"$/rev = "v4.35.0"/' "$work/sig_tag/lean_sig_asm/lakefile.toml"
expect_status 1 sig_tag
grep -F "\`require\` 'mathlib' has \`rev\` 'v4.35.0' in lakefile.toml, but the manifest entry has \`inputRev\` 'v4.36.0'" "$work/sig_tag.out"

# The fetched checkout of a package in `SCANNED_PACKAGES` is read by a project lakefile's rules.
KRAKEN='[[require]]
name = "Kraken"
git = "https://example.com/kraken"
rev = "6930e39c710ac5e5307612e985f97520858023ab"'
kraken() {
  requires "$1" "$KRAKEN" "$(git_entry Kraken https://example.com/kraken $B $B)"
  mkdir -p "$work/$1/fast_fields/.lake/packages/Kraken"
}
kraken kraken_clean
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\n' > "$work/kraken_clean/fast_fields/.lake/packages/Kraken/lakefile.toml"
expect_status 0 kraken_clean
kraken kraken_plugin
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\nmoreLeanArgs = ["-Dx"]\n' \
  > "$work/kraken_plugin/fast_fields/.lake/packages/Kraken/lakefile.toml"
expect_status 1 kraken_plugin
grep -F '/fast_fields/.lake/packages/Kraken/lakefile.toml: key `lean_lib[0].moreLeanArgs`' "$work/kraken_plugin.out"
kraken kraken_branch
printf 'name = "Kraken"\n[[require]]\nname = "d"\ngit = "https://example.com/d"\nrev = "main"\n' \
  > "$work/kraken_branch/fast_fields/.lake/packages/Kraken/lakefile.toml"
expect_status 1 kraken_branch
kraken kraken_lean
printf 'import Lake\n' > "$work/kraken_lean/fast_fields/.lake/packages/Kraken/lakefile.lean"
expect_status 1 kraken_lean
grep -F "a scanned package's lakefile is TOML, not Lean" "$work/kraken_lean.out"

echo "lakefile-scan: all cases behave"
