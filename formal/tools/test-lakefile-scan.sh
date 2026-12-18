#!/usr/bin/env bash
# Tests `lakefile-scan.py` on small project directories: each case below but the clean ones sets
# `debug.skipKernelTC` for Lake, the TOML ones through escapes that a search of the text does not see,
# makes `Spec` require a package or `Security`, `Bridge` or `Proofs/fast` another than `Spec` (or `Bridge` a
# git package beyond its own), lets a library build another project's module, or points a proof project at
# another statement than `Spec/`'s, `Security/`'s and `Bridge/`'s, through its lakefile, its manifest or a
# module of its own.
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
# `spec` writes a `Spec` with the package's lines ($2) and the library's ($3).
OPTIONS='[leanOptions]
warningAsError = true
autoImplicit = false
relaxedAutoImplicit = false
pp.unicode.fun = true'
spec() {
  mkdir -p "$work/$1/Spec"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/Spec/lean-toolchain"
  printf 'name = "spec"\ndefaultTargets = ["Spec"]\n%s\n\n%s\n\n[[lean_lib]]\nname = "Spec"\nsrcDir = ".."\n%s\n' \
    "$2" "$OPTIONS" "${3:-}" > "$work/$1/Spec/lakefile.toml"
}
EMPTY_MANIFEST='{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "spec", "lakeDir": ".lake", "fixedToolchain": false}'
entry() {
  printf '{"type": "path", "scope": "", "name": "%s", "manifestFile": "lake-manifest.json", "inherited": false, "dir": "%s", "copy": false, "configFile": "lakefile.toml"}' "$1" "$2"
}
security_manifest() {
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [%s], "name": "security", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "$2" > "$work/$1/Security/lake-manifest.json"
}
# `security` writes a clean `Spec` and a `Security` with the requirements ($2, `SPEC_PIN` when empty) and the
# library's lines ($3).
SPEC_PIN='[[require]]
name = "spec"
path = "../Spec"'
security() {
  spec "$1" ''
  echo "$EMPTY_MANIFEST" > "$work/$1/Spec/lake-manifest.json"
  mkdir -p "$work/$1/Security"
  echo "$TC" > "$work/$1/Security/lean-toolchain"
  printf 'name = "security"\ndefaultTargets = ["Security"]\n\n%s\n\n%s\n\n[[lean_lib]]\nname = "Security"\nsrcDir = ".."\n%s\n' \
    "$OPTIONS" "${2:-$SPEC_PIN}" "${3:-globs = [\"Security.Theorems\"]}" > "$work/$1/Security/lakefile.toml"
  security_manifest "$1" "$(entry spec ../Spec)"
}
# `Bridge` requires `spec` at `../Spec` and git packages of `BASE_PACKAGES` only. `bridge` writes a clean `Spec`,
# `Security` and `Bridge`, its requirements ($2, `SPEC_PIN` when empty) and library lines ($3).
bridge_manifest() {
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [%s], "name": "bridge", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "$2" > "$work/$1/Bridge/lake-manifest.json"
}
bridge() {
  security "$1"
  mkdir -p "$work/$1/Bridge"
  echo "$TC" > "$work/$1/Bridge/lean-toolchain"
  printf 'name = "bridge"\ndefaultTargets = ["SphincsAsmStatement"]\n\n%s\n\n[[lean_lib]]\nname = "SphincsAsmStatement"\nsrcDir = ".."\nroots = []\n%s\n' \
    "${2:-$SPEC_PIN}" "${3:-globs = [\"Bridge.SphincsAsm.Statement.+\"]}" > "$work/$1/Bridge/lakefile.toml"
  bridge_manifest "$1" "$(entry spec ../Spec)"
}
# `Proofs/elf`, which requires `bridge` alone, beside a clean `Spec`, `Security` and `Bridge`, with the library's
# lines ($2).
BRIDGE_PIN='[[require]]
name = "bridge"
path = "../../Bridge"'
elf_manifest() {
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [%s], "name": "elf", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "$2" > "$work/$1/Proofs/elf/lake-manifest.json"
}
toml() {
  bridge "$1"
  mkdir -p "$work/$1/Proofs/elf"
  echo "$TC" > "$work/$1/Proofs/elf/lean-toolchain"
  printf 'name = "elf"\n\n[leanOptions]\nautoImplicit = false\n\n%s\n\n[[lean_lib]]\nname = "Elf"\n%s\n' "$BRIDGE_PIN" "$2" \
    > "$work/$1/Proofs/elf/lakefile.toml"
  elf_manifest "$1" "$(entry bridge ../../Bridge)"
}

toml clean ''
expect_status 0 clean

toml plain 'leanOptions = { debug.skipKernelTC = true }'
expect_status 1 plain

toml escaped_dotted_key '[lean_lib.leanOptions]
"debug"."skipKernelTC" = true'
expect_status 1 escaped_dotted_key
grep -F 'key `lean_lib[0].leanOptions.debug`' "$work/escaped_dotted_key.out"

toml escaped_inline_table 'leanOptions = { debug = { "skipKernelTC" = true } }'
expect_status 1 escaped_inline_table

toml escaped_argument 'moreLeanArgs = ["-Ddebug.skipKernelTC=true"]'
expect_status 1 escaped_argument
grep -F "'-Ddebug.skipKernelTC=true'" "$work/escaped_argument.out"

# A plugin or native library runs code inside Lean, which can skip the kernel however it likes.
toml plugin 'moreLeanArgs = ["--plugin=evil.so"]'
expect_status 1 plugin
toml plugins_key 'plugins = ["evil"]'
expect_status 1 plugins_key

# Lake reads a `lakefile.lean` before the `lakefile.toml` beside it.
toml lean_lakefile ''
cat > "$work/lean_lakefile/Proofs/elf/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL
package elf
@[default_target] lean_lib Elf where
  leanOptions := #[⟨(`debug).str ("skipKernel" ++ "TC"), true⟩]
LEAN
expect_status 1 lean_lakefile
grep -F "a project's lakefile is TOML, not Lean" "$work/lean_lakefile.out"

# `Spec` requires nothing, in any spelling TOML accepts.
spec spec_clean ''
expect_status 0 spec_clean

spec spec_second_lib '' '
[[lean_lib]]
name = "Std"
srcDir = "../Proofs/lean_vm"'
expect_status 1 spec_second_lib

spec spec_roots '' 'roots = ["Std.Evil"]'
expect_status 1 spec_roots

spec spec_args 'moreLeanArgs = ["--load-dynlib=x.so"]'
expect_status 1 spec_args

spec spec_spaced '[[ require ]]
name = "mathlib"'
expect_status 1 spec_spaced
grep -F "\`Spec\` requires {'name': 'mathlib'}, beyond []" "$work/spec_spaced.out"

spec spec_inline 'require = [{ name = "mathlib" }]'
expect_status 1 spec_inline

spec spec_manifest ''
printf '{"version": "1.1.0", "packages": [{"name": "mathlib"}]}\n' > "$work/spec_manifest/Spec/lake-manifest.json"
expect_status 1 spec_manifest

# A glob outside `Spec` builds a sibling directory's module, as `srcDir = ".."` reaches it.
spec spec_glob_ok '' 'globs = ["Spec.Keccak", "Spec.Verifier.+"]'
expect_status 0 spec_glob_ok
spec spec_glob_std '' 'globs = ["Spec.Keccak", "Std.Evil"]'
expect_status 1 spec_glob_std
spec spec_glob_security '' 'globs = ["Spec.Keccak", "Security.Theorems"]'
expect_status 1 spec_glob_security
spec spec_glob_prefix '' 'globs = ["SpecEvil.X"]'
expect_status 1 spec_glob_prefix

spec glob_dotdot '' 'globs = ["Spec.«..».Proofs.common.Common.Defs", "Spec.+"]'
expect_status 1 glob_dotdot
spec glob_guillemet '' 'globs = ["Spec.«X»"]'
expect_status 1 glob_guillemet

# `defaultTargets` is exactly the project's library.
spec default_none ''
sed -i.bak '/^defaultTargets/d' "$work/default_none/Spec/lakefile.toml"
expect_status 1 default_none
spec default_empty ''
sed -i.bak 's/^defaultTargets.*/defaultTargets = []/' "$work/default_empty/Spec/lakefile.toml"
expect_status 1 default_empty

# The options that fix how the statement elaborates are exactly these.
spec_options() {
  mkdir -p "$work/$1/Spec"
  echo "$TC" > "$work/$1/lean-toolchain"
  echo "$TC" > "$work/$1/Spec/lean-toolchain"
  printf 'name = "spec"\ndefaultTargets = ["Spec"]\n%s\n[[lean_lib]]\nname = "Spec"\nsrcDir = ".."\n' "$2" \
    > "$work/$1/Spec/lakefile.toml"
}
spec_options options_auto 'leanOptions = { warningAsError = true, autoImplicit = true, relaxedAutoImplicit = false, pp.unicode.fun = true }'
expect_status 1 options_auto
spec_options options_extra 'leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false, pp.unicode.fun = true, maxRecDepth = 1 }'
expect_status 1 options_extra
spec_options options_missing 'leanOptions = { warningAsError = true, autoImplicit = false, pp.unicode.fun = true }'
expect_status 1 options_missing
spec_options options_int_bool 'leanOptions = { warningAsError = 1, autoImplicit = 0, relaxedAutoImplicit = 0.0, pp.unicode.fun = true }'
expect_status 1 options_int_bool
spec_options options_quoted_key 'leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false, "pp.unicode.fun" = true }'
expect_status 1 options_quoted_key
spec_options options_none ''
expect_status 1 options_none
spec_options options_array 'leanOptions = [{ name = "autoImplicit", value = true }]'
expect_status 1 options_array
spec_options options_ok 'leanOptions = { warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false, pp.unicode.fun = true }'
expect_status 0 options_ok

# `Security` requires exactly `spec` at `../Spec`, and its manifest lists exactly that.
security security_clean
expect_status 0 security_clean
security security_none '# no requirement'
expect_status 1 security_none
grep -F "it does not require \`spec\`" "$work/security_none.out"
security security_other_path '[[require]]
name = "spec"
path = "../Proofs/Spec"'
expect_status 1 security_other_path
security security_extra "$SPEC_PIN
[[require]]
name = \"mathlib\"
git = \"https://example.com/mathlib\"
rev = \"v4.36.0\""
expect_status 1 security_extra
grep -F "beyond ['spec']" "$work/security_extra.out"
security security_self "$SPEC_PIN
[[require]]
name = \"security\"
path = \"../Security\""
expect_status 1 security_self
security security_glob '' 'globs = ["Security.Theorems", "Spec.Keccak"]'
expect_status 1 security_glob
grep -F "\`Security\`'s glob 'Spec.Keccak' is not a module of \`Security\`" "$work/security_glob.out"
security security_lib_name
sed -i.bak 's/^name = "Security"$/name = "Spec"/' "$work/security_lib_name/Security/lakefile.toml"
expect_status 1 security_lib_name
security security_default
sed -i.bak 's/^defaultTargets.*/defaultTargets = ["Spec"]/' "$work/security_default/Security/lakefile.toml"
expect_status 1 security_default
security security_manifest_other
security_manifest security_manifest_other "$(entry spec ../Proofs/Spec)"
expect_status 1 security_manifest_other
security security_manifest_extra
security_manifest security_manifest_extra "$(entry spec ../Spec), "'{"url": "https://example.com/m", "type": "git", "subDir": null, "scope": "", "rev": "0000000000000000000000000000000000000000", "name": "mathlib", "manifestFile": "lake-manifest.json", "inputRev": "main", "inherited": false, "configFile": "lakefile.toml"}'
expect_status 1 security_manifest_extra
grep -F "\`Security\` lists \`mathlib\`, beyond its requirements" "$work/security_manifest_extra.out"
security security_manifest_none
security_manifest security_manifest_none ''
expect_status 1 security_manifest_none

# `Bridge` requires `spec` at `../Spec` and pinned git packages of `BASE_PACKAGES`, builds its own modules
# only, and lists nothing else in its manifest but what those bring.
KRAKEN_GIT='{"url": "https://example.com/kraken", "type": "git", "subDir": null, "scope": "", "rev": "6930e39c710ac5e5307612e985f97520858023ab", "name": "Kraken", "manifestFile": "lake-manifest.json", "inputRev": "6930e39c710ac5e5307612e985f97520858023ab", "inherited": false, "configFile": "lakefile.toml"}'
bridge bridge_clean "$SPEC_PIN
[[require]]
name = \"Kraken\"
git = \"https://example.com/kraken\"
rev = \"6930e39c710ac5e5307612e985f97520858023ab\""
bridge_manifest bridge_clean "$(entry spec ../Spec), $KRAKEN_GIT, ${KRAKEN_GIT//\"Kraken\"/\"batteries\"}"
sed -i.bak 's/"name": "batteries", "manifestFile": "lake-manifest.json", "inputRev": "6930e39c710ac5e5307612e985f97520858023ab", "inherited": false/"name": "batteries", "manifestFile": "lake-manifest.json", "inputRev": "6930e39c710ac5e5307612e985f97520858023ab", "inherited": true/' \
  "$work/bridge_clean/Bridge/lake-manifest.json"
expect_status 0 bridge_clean
# A git requirement is fetched over https, and a package has one source and one `rev` in every project.
bridge bridge_local_git "$SPEC_PIN
[[require]]
name = \"Kraken\"
git = \"/tmp/kraken\"
rev = \"6930e39c710ac5e5307612e985f97520858023ab\""
expect_status 1 bridge_local_git
grep -F "has \`git\` '/tmp/kraken', not an https:// URL" "$work/bridge_local_git.out"
for url in file:///tmp/kraken http://example.com/kraken; do
  name=git_${url%%:*}
  bridge "$name" "$SPEC_PIN
[[require]]
name = \"Kraken\"
git = \"$url\"
rev = \"6930e39c710ac5e5307612e985f97520858023ab\""
  expect_status 1 "$name"
  grep -F "not an https:// URL" "$work/$name.out"
done
toml two_hosts ''
printf '\n[[require]]\nname = "Kraken"\ngit = "https://example.com/kraken"\nrev = "%s"\n' \
  6930e39c710ac5e5307612e985f97520858023ab >> "$work/two_hosts/Bridge/lakefile.toml"
printf '\n[[require]]\nname = "Kraken"\ngit = "https://example.org/kraken"\nrev = "%s"\n' \
  6930e39c710ac5e5307612e985f97520858023ab >> "$work/two_hosts/Proofs/elf/lakefile.toml"
expect_status 1 two_hosts
grep -F "it pins \`Kraken\` at ('https://example.org/kraken'" "$work/two_hosts.out"
toml same_pin ''
printf '\n[[require]]\nname = "Kraken"\ngit = "https://example.com/kraken"\nrev = "%s"\n' \
  6930e39c710ac5e5307612e985f97520858023ab >> "$work/same_pin/Bridge/lakefile.toml"
printf '\n[[require]]\nname = "Kraken"\ngit = "https://example.com/kraken.git"\nrev = "%s"\n' \
  6930e39c710ac5e5307612e985f97520858023ab >> "$work/same_pin/Proofs/elf/lakefile.toml"
bridge_manifest same_pin "$(entry spec ../Spec), $KRAKEN_GIT"
elf_manifest same_pin "$(entry bridge ../../Bridge), ${KRAKEN_GIT//kraken\"/kraken.git\"}"
expect_status 0 same_pin
toml two_pins ''
printf '\n[[require]]\nname = "Kraken"\ngit = "https://example.com/kraken"\nrev = "%s"\n' \
  6930e39c710ac5e5307612e985f97520858023ab >> "$work/two_pins/Bridge/lakefile.toml"
printf '\n[[require]]\nname = "Kraken"\ngit = "https://example.com/kraken.git"\nrev = "%s"\n' \
  79410d1d1d62119c87abff9d7c295c7acc7c0f17 >> "$work/two_pins/Proofs/elf/lakefile.toml"
expect_status 1 two_pins
grep -F "it pins \`Kraken\` at ('https://example.com/kraken', None, '79410d1d1d62119c87abff9d7c295c7acc7c0f17')" "$work/two_pins.out"
bridge bridge_none '# no requirement'
expect_status 1 bridge_none
grep -F "it does not require \`spec\`" "$work/bridge_none.out"
bridge bridge_security "$SPEC_PIN
[[require]]
name = \"security\"
path = \"../Security\""
expect_status 1 bridge_security
grep -F "it requires \`security\`, which \`Bridge\` does not" "$work/bridge_security.out"
bridge bridge_other_git "$SPEC_PIN
[[require]]
name = \"CompPoly\"
git = \"https://example.com/comppoly\"
rev = \"6930e39c710ac5e5307612e985f97520858023ab\""
expect_status 1 bridge_other_git
grep -F "beyond ['spec'] and the git packages ['Kraken', 'mathlib']" "$work/bridge_other_git.out"
bridge bridge_manifest_extra
bridge_manifest bridge_manifest_extra "$(entry spec ../Spec), ${KRAKEN_GIT//\"Kraken\"/\"CompPoly\"}"
expect_status 1 bridge_manifest_extra
grep -F "\`Bridge\` lists \`CompPoly\`, beyond its requirements" "$work/bridge_manifest_extra.out"
# `Bridge`'s modules are `Bridge.*`, built from `FORMAL_DIR` as `Spec`'s.
bridge bridge_src_dir
sed -i.bak 's|^srcDir = ".."|srcDir = "../Proofs/elf"|' "$work/bridge_src_dir/Bridge/lakefile.toml"
expect_status 1 bridge_src_dir
grep -F "\`Bridge\`'s library \`SphincsAsmStatement\` has no \`srcDir = \"..\"\`" "$work/bridge_src_dir.out"
bridge bridge_glob_outside '' 'globs = ["Bridge.SphincsAsm.Statement.+", "Elf.+"]'
expect_status 1 bridge_glob_outside
grep -F "\`Bridge\`'s library \`SphincsAsmStatement\` has the glob 'Elf.+', not a module of \`Bridge\`" "$work/bridge_glob_outside.out"
bridge bridge_root_outside
sed -i.bak 's/^roots = \[\]/roots = ["Elf"]/' "$work/bridge_root_outside/Bridge/lakefile.toml"
expect_status 1 bridge_root_outside
grep -F "has the root 'Elf', not a module of \`Bridge\`" "$work/bridge_root_outside.out"
bridge bridge_bare_root
sed -i.bak 's/^roots = \[\]/roots = ["Bridge"]/' "$work/bridge_bare_root/Bridge/lakefile.toml"
expect_status 1 bridge_bare_root
bridge bridge_default_root ''
sed -i.bak '/^roots = \[\]/d' "$work/bridge_default_root/Bridge/lakefile.toml"
expect_status 1 bridge_default_root
grep -F "has the root 'SphincsAsmStatement', not a module of \`Bridge\`" "$work/bridge_default_root.out"
bridge bridge_exe '' '
[[lean_exe]]
name = "x"
root = "X"'
expect_status 1 bridge_exe
bridge bridge_default ''
sed -i.bak 's/^defaultTargets.*/defaultTargets = ["Elf"]/' "$work/bridge_default/Bridge/lakefile.toml"
expect_status 1 bridge_default
bridge bridge_file
touch "$work/bridge_file/Bridge.lean"
expect_status 1 bridge_file
# A root or glob builds the modules it names from its own project's sources, whichever project's they are.
toml bridge_shadow ''
mkdir -p "$work/bridge_shadow/Bridge/Elf" "$work/bridge_shadow/Proofs/elf/Bridge"
echo module > "$work/bridge_shadow/Bridge/Elf/Basic.lean"
echo module > "$work/bridge_shadow/Proofs/elf/Bridge/Evil.lean"
sed -i.bak 's/^globs = \["Bridge.SphincsAsm.Statement.+"\]/globs = ["Bridge.SphincsAsm.Statement.+", "Bridge.+"]/' "$work/bridge_shadow/Bridge/lakefile.toml"
expect_status 1 bridge_shadow
grep -F "\`SphincsAsmStatement\`'s glob 'Bridge.+' names \`Bridge.Evil\`, a module of \`Proofs/elf\`" "$work/bridge_shadow.out"
toml proof_shadows_bridge '
[[lean_exe]]
name = "x"
root = "Bridge.Elf.Basic"'
mkdir -p "$work/proof_shadows_bridge/Bridge/Elf"
echo module > "$work/proof_shadows_bridge/Bridge/Elf/Basic.lean"
expect_status 1 proof_shadows_bridge
grep -F "\`x\`'s exe 'Bridge.Elf.Basic' names \`Bridge.Elf.Basic\`, a module of \`Bridge\`" "$work/proof_shadows_bridge.out"
toml proof_beside_bridge ''
mkdir -p "$work/proof_beside_bridge/Bridge/Elf" "$work/proof_beside_bridge/Proofs/elf/Elf/Sym"
echo module > "$work/proof_beside_bridge/Bridge/Elf/Basic.lean"
echo module > "$work/proof_beside_bridge/Proofs/elf/Elf/Sym/Run.lean"
expect_status 0 proof_beside_bridge
# `Proofs/elf` lists `spec`, which it does not require, only as what `bridge` brings.
toml elf_inherited ''
elf_manifest elf_inherited "$(entry bridge ../../Bridge), $(entry spec ../../Spec | sed 's/"inherited": false/"inherited": true/')"
expect_status 0 elf_inherited
toml elf_spec_direct ''
elf_manifest elf_spec_direct "$(entry bridge ../../Bridge), $(entry spec ../../Spec)"
expect_status 1 elf_spec_direct
grep -F "an entry \`spec\`, which \`Proofs/elf\` does not require" "$work/elf_spec_direct.out"
toml elf_no_bridge ''
elf_manifest elf_no_bridge ''
expect_status 1 elf_no_bridge

# A proof project requires `spec` at exactly `../../Spec` and `security` at exactly `../../Security`
# where `REQUIRES` says, and declares no library `Spec` or `Security`. `proof` writes a clean `Spec` and
# `Security` and a project ($4, `Proofs/lean_vm` when empty) with its lakefile's requirements ($2) and
# libraries ($3), and a manifest whose entries are the statement's.
ENTRIES="$(entry spec ../../Spec), $(entry security ../../Security)"
manifest() {
  printf '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [%s], "name": "«lean-vm»", "lakeDir": ".lake", "fixedToolchain": false}\n' \
    "$2" > "$work/$1/${3:-Proofs/lean_vm}/lake-manifest.json"
}
proof() {
  local dir=${4:-Proofs/lean_vm}
  security "$1"
  mkdir -p "$work/$1/$dir"
  echo "$TC" > "$work/$1/$dir/lean-toolchain"
  printf 'name = "lean-vm"\n%s\n[[lean_lib]]\nname = "LeanVM"\n%s\n' "$2" "${3:-}" > "$work/$1/$dir/lakefile.toml"
  manifest "$1" "$ENTRIES" "$dir"
}
PIN='[[require]]
name = "spec"
path = "../../Spec"

[[require]]
name = "security"
path = "../../Security"'
SPEC_ONLY='[[require]]
name = "spec"
path = "../../Spec"'
proof proof_ok "$PIN"
expect_status 0 proof_ok
proof proof_none ''
expect_status 1 proof_none
proof proof_other_path '[[require]]
name = "spec"
path = "../../tools/NotTheSpec"

[[require]]
name = "security"
path = "../../Security"'
expect_status 1 proof_other_path
proof proof_git '[[require]]
name = "spec"
git = "https://example.com/spec"

[[require]]
name = "security"
path = "../../Security"'
expect_status 1 proof_git
proof proof_other_name "$PIN
[[require]]
name = \"shadow\"
path = \"../../Spec\""
expect_status 1 proof_other_name
proof proof_shadow "$PIN" '
[[lean_lib]]
name = "Spec"
srcDir = "shadow"'
expect_status 1 proof_shadow
proof proof_shadow_security "$PIN" '
[[lean_lib]]
name = "Security"
roots = ["LeanVM.Security"]'
expect_status 1 proof_shadow_security
grep -F "it declares a library \`Security\`" "$work/proof_shadow_security.out"
proof proof_shadow_bridge "$PIN" '
[[lean_lib]]
name = "Shadow"
roots = []
globs = ["Bridge.Elf.+"]'
expect_status 1 proof_shadow_bridge
# `security` is required at its path, by its name.
proof security_missing "$SPEC_ONLY"
expect_status 1 security_missing
grep -F "it does not require \`security\`" "$work/security_missing.out"
proof security_other_path "$SPEC_ONLY
[[require]]
name = \"security\"
path = \"../../Proofs/Security\""
expect_status 1 security_other_path
proof security_long_path "$SPEC_ONLY
[[require]]
name = \"security\"
path = \"../../Spec/../Security\""
expect_status 1 security_long_path
# A project that `REQUIRES` keeps from `security`, `Proofs/lean_sig_asm`, which requires `spec` and `bridge`.
SIG_ASM_PIN="$SPEC_ONLY

$BRIDGE_PIN"
sig_asm() {
  proof "$1" "$2" '' Proofs/lean_sig_asm
  bridge "$1"
  manifest "$1" "$(entry spec ../../Spec), $(entry bridge ../../Bridge)" Proofs/lean_sig_asm
  sed -i.bak 's/^name = "LeanVM"/name = "SphincsAsm"/' "$work/$1/Proofs/lean_sig_asm/lakefile.toml"
}
sig_asm sig_asm_ok "$SIG_ASM_PIN"
expect_status 0 sig_asm_ok
sig_asm sig_asm_no_bridge "$SPEC_ONLY"
expect_status 1 sig_asm_no_bridge
grep -F "it does not require \`bridge\`" "$work/sig_asm_no_bridge.out"
sig_asm sig_asm_bridge_path "$SPEC_ONLY
[[require]]
name = \"bridge\"
path = \"../Bridge\""
expect_status 1 sig_asm_bridge_path
sig_asm sig_asm_security "$SIG_ASM_PIN
[[require]]
name = \"security\"
path = \"../../Security\""
manifest sig_asm_security "$(entry spec ../../Spec), $(entry bridge ../../Bridge), $(entry security ../../Security)" Proofs/lean_sig_asm
expect_status 1 sig_asm_security
grep -F "it requires \`security\`, which \`Proofs/lean_sig_asm\` does not" "$work/sig_asm_security.out"
grep -F "an entry \`security\`, which \`Proofs/lean_sig_asm\` does not require" "$work/sig_asm_security.out"
# A project that `REQUIRES` keeps from `security`, `Proofs/fast`, which requires `spec` alone.
fast() {
  proof "$1" "$2" '' Proofs/fast
  manifest "$1" "$3" Proofs/fast
  sed -i.bak 's/^name = "LeanVM"/name = "Fast"/' "$work/$1/Proofs/fast/lakefile.toml"
}
fast fast_ok "$SPEC_ONLY" "$(entry spec ../../Spec)"
expect_status 0 fast_ok
fast fast_security "$PIN" "$ENTRIES"
expect_status 1 fast_security
grep -F "it requires \`security\`, which \`Proofs/fast\` does not" "$work/fast_security.out"
# `Proofs/fast` requires no git package and no proof project.
fast fast_mathlib "$SPEC_ONLY
[[require]]
name = \"mathlib\"
git = \"https://example.com/mathlib4\"
rev = \"v4.36.0\"" "$(entry spec ../../Spec)"
expect_status 1 fast_mathlib
grep -F "\`Proofs/fast\` requires {'name': 'mathlib'" "$work/fast_mathlib.out"
fast fast_common "$SPEC_ONLY
[[require]]
name = \"common\"
path = \"../common\"" "$(entry spec ../../Spec), $(entry common ../common)"
mkdir -p "$work/fast_common/Proofs/common"
echo "$TC" > "$work/fast_common/Proofs/common/lean-toolchain"
printf 'name = "common"\n%s\n[[lean_lib]]\nname = "Common"\n' "$PIN" > "$work/fast_common/Proofs/common/lakefile.toml"
manifest fast_common "$ENTRIES" Proofs/common
expect_status 1 fast_common
grep -F "\`Proofs/fast\` requires {'name': 'common'" "$work/fast_common.out"
grep -F "\`Proofs/fast\` lists \`common\`, beyond its requirements" "$work/fast_common.out"
# Lake trims nothing: a requirement ` spec` by path is a second package, from a shadow directory.
proof name_trim "$PIN
[[require]]
name = \" spec\"
path = \"shadow\""
expect_status 1 name_trim
proof require_source "$PIN
[[require]]
name = \"shadow\"
source = { type = \"path\", dir = \"shadow\" }"
expect_status 1 require_source
proof require_copy '[[require]]
name = "spec"
path = "../../Spec"
copy = true

[[require]]
name = "security"
path = "../../Security"'
expect_status 1 require_copy
proof require_nested "$PIN
[[require]]
name = \"sub\"
path = \"sub\""
expect_status 1 require_nested

# Lake materializes a path dependency from the manifest's entry: its `dir`, `configFile` and
# `manifestFile`, not the lakefile's `path`.
proof manifest_dir "$PIN"
manifest manifest_dir "$(entry spec ../lean_vm/shadow), $(entry security ../../Security)"
expect_status 1 manifest_dir
grep -F "no entry \`spec\` at" "$work/manifest_dir.out"
proof manifest_cfg "$PIN"
manifest manifest_cfg "${ENTRIES/\"configFile\": \"lakefile.toml\"/\"configFile\": \"../lean_vm/alt.lean\"}"
expect_status 1 manifest_cfg
proof manifest_manifest_file "$PIN"
manifest manifest_manifest_file "${ENTRIES/\"manifestFile\": \"lake-manifest.json\"/\"manifestFile\": \"../lean_vm/m.json\"}"
expect_status 1 manifest_manifest_file
proof manifest_copy "$PIN"
manifest manifest_copy "${ENTRIES/\"copy\": false/\"copy\": true}"
expect_status 1 manifest_copy
proof manifest_none "$PIN"
manifest manifest_none ''
expect_status 1 manifest_none
proof manifest_no_security "$PIN"
manifest manifest_no_security "$(entry spec ../../Spec)"
expect_status 1 manifest_no_security
grep -F "no entry \`security\` at '../../Security'" "$work/manifest_no_security.out"
proof manifest_twice "$PIN"
manifest manifest_twice "$ENTRIES, $(entry spec ../lean_vm/shadow)"
expect_status 1 manifest_twice
proof manifest_git "$PIN"
manifest manifest_git "$(entry security ../../Security), "'{"url": "https://example.com/spec", "type": "git", "subDir": null, "scope": "", "rev": "0000000000000000000000000000000000000000", "name": "spec", "manifestFile": "lake-manifest.json", "inputRev": "main", "inherited": false, "configFile": "lakefile.toml"}'
expect_status 1 manifest_git
proof manifest_extra "$PIN"
manifest manifest_extra "$ENTRIES, $(entry shadow shadow)"
expect_status 1 manifest_extra
proof manifest_packages_dir "$PIN"
sed -i.bak 's|"packagesDir": ".lake/packages"|"packagesDir": "../lean_vm/pkgs"|' "$work/manifest_packages_dir/Proofs/lean_vm/lake-manifest.json"
expect_status 1 manifest_packages_dir
proof overrides "$PIN"
mkdir -p "$work/overrides/Proofs/lean_vm/.lake"
echo "{\"version\": \"1.3.0\", \"packages\": [$(entry spec ../lean_vm/shadow)]}" > "$work/overrides/Proofs/lean_vm/.lake/package-overrides.json"
expect_status 1 overrides

# A Lean lakefile, or a TOML one, below a project or in `Proofs/` itself.
proof nested_lean "$PIN"
mkdir -p "$work/nested_lean/Proofs/lean_vm/sub"
printf 'import Lake\nopen Lake DSL\npackage sub\nlean_lib Sub\n' > "$work/nested_lean/Proofs/lean_vm/sub/lakefile.lean"
expect_status 1 nested_lean
proof nested_toml "$PIN"
mkdir -p "$work/nested_toml/Proofs/lean_vm/sub"
printf 'name = "sub"\n' > "$work/nested_toml/Proofs/lean_vm/sub/lakefile.toml"
expect_status 1 nested_toml
proof proofs_toml "$PIN"
printf 'name = "proofs"\n' > "$work/proofs_toml/Proofs/lakefile.toml"
expect_status 1 proofs_toml
grep -F "Proofs/lakefile.toml: a lakefile outside" "$work/proofs_toml.out"
bridge bridge_toml
mkdir -p "$work/bridge_toml/Bridge/x"
printf 'name = "x"\n' > "$work/bridge_toml/Bridge/x/lakefile.toml"
expect_status 1 bridge_toml
grep -F "Bridge/x/lakefile.toml: a lakefile outside" "$work/bridge_toml.out"
proof deep_toml "$PIN"
mkdir -p "$work/deep_toml/Proofs/x/y"
printf 'name = "y"\n' > "$work/deep_toml/Proofs/x/y/lakefile.toml"
expect_status 1 deep_toml
grep -F "Proofs/x/y/lakefile.toml: a lakefile outside" "$work/deep_toml.out"

# A library's roots and globs stay under the project's own prefixes: a root `Spec` from another
# directory shadows the statement's modules.
proof shadow_roots "$PIN" '
[[lean_lib]]
name = "Shadow"
srcDir = "shadow"
roots = ["Spec"]'
expect_status 1 shadow_roots
proof shadow_globs "$PIN" '
[[lean_lib]]
name = "Shadow"
srcDir = "shadow"
globs = ["Security.+"]'
expect_status 1 shadow_globs
proof shadow_name "$PIN" '
[[lean_lib]]
name = "Security.Theorems"'
expect_status 1 shadow_name
proof shadow_sibling "$PIN" '
[[lean_lib]]
name = "Shadow"
roots = "Common.Defs"'
expect_status 1 shadow_sibling
proof shadow_exe "$PIN" '
[[lean_exe]]
name = "x"
root = "Spec.LeanVm"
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

# A glob `Spec` builds `FORMAL_DIR/Spec.lean` as the module `Spec`; likewise `Security`.
spec glob_root '' 'globs = ["Spec", "Spec.Keccak"]'
expect_status 1 glob_root
spec spec_file ''
touch "$work/spec_file/Spec.lean"
expect_status 1 spec_file
security security_file
touch "$work/security_file/Security.lean"
expect_status 1 security_file
grep -F "Security.lean: a root or glob \`Security\` builds it as the module \`Security\`" "$work/security_file.out"

# Every `lean-toolchain` is the root's, an official release, at both depths.
spec toolchain_ok ''
expect_status 0 toolchain_ok
spec toolchain_other ''
echo 'leanprover/lean4:v4.35.0' > "$work/toolchain_other/Spec/lean-toolchain"
expect_status 1 toolchain_other
spec toolchain_nightly ''
echo 'leanprover/lean4:nightly-evil' > "$work/toolchain_nightly/lean-toolchain"
echo 'leanprover/lean4:nightly-evil' > "$work/toolchain_nightly/Spec/lean-toolchain"
expect_status 1 toolchain_nightly
spec toolchain_missing ''
rm "$work/toolchain_missing/Spec/lean-toolchain"
expect_status 1 toolchain_missing
spec toolchain_fork ''
echo 'evil/lean4:v4.36.0' > "$work/toolchain_fork/lean-toolchain"
echo 'evil/lean4:v4.36.0' > "$work/toolchain_fork/Spec/lean-toolchain"
expect_status 1 toolchain_fork
proof toolchain_proof "$PIN"
echo 'leanprover/lean4:v4.35.0' > "$work/toolchain_proof/Proofs/lean_vm/lean-toolchain"
expect_status 1 toolchain_proof
proof toolchain_proof_missing "$PIN"
rm "$work/toolchain_proof_missing/Proofs/lean_vm/lean-toolchain"
expect_status 1 toolchain_proof_missing

# Keys that pass arguments to `lean` or load native code into it, whatever they hold, in any spelling.
for key in dynlibs moreServerOptions more_lean_args; do
  toml "arg_$key" "$key = [\"x\"]"
  expect_status 1 "arg_$key"
  grep -F "key \`lean_lib[0].$key\`" "$work/arg_$key.out"
done
toml arg_package_level ''
# A line after the first, portably (BSD `sed` has no one-line `a`).
f="$work/arg_package_level/Proofs/elf/lakefile.toml"
{ head -n 1 "$f"; echo 'plugins = ["libx.so"]'; tail -n +2 "$f"; } > "$f.new" && mv "$f.new" "$f"
expect_status 1 arg_package_level
grep -F 'key `plugins`' "$work/arg_package_level.out"

# Dependencies: a git commit hash or release tag pins the source; a branch does not. `requires` writes
# the requirements ($2) after the library, with a manifest of the `bridge` entry and the entries $3.
requires() {
  toml "$1" "
$2"
  elf_manifest "$1" "$(entry bridge ../../Bridge)${3:+, $3}"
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
for f in "$here"/../*/lakefile.toml "$here"/../Proofs/*/lakefile.toml; do p=${f#"$here"/../}; all+=("${p%/lakefile.toml}"); done
real real_all "${all[@]}"
expect_status 0 real_all
# Another commit of Kraken's repository in `elf`'s lakefile, its manifest untouched: Lake builds the
# manifest's commit with a warning.
OTHER=019a72cb0f494d26cdceefb2fd40aad19f704ed9
pin=$(sed -n 's/^rev = "\([0-9a-f]\{40\}\)"$/\1/p' "$here/../Proofs/elf/lakefile.toml")
real elf_kraken Spec Bridge Proofs/elf
sed -i.bak "s/^rev = \"$pin\"$/rev = \"$OTHER\"/" "$work/elf_kraken/Proofs/elf/lakefile.toml"
expect_status 1 elf_kraken
grep -F "/elf_kraken/Proofs/elf/lake-manifest.json: \`require\` 'Kraken' has \`rev\` '$OTHER' in lakefile.toml, but the manifest entry has \`inputRev\` '$pin' and \`rev\` '$pin', which Lake builds" "$work/elf_kraken.out"
real sig_kraken Spec Bridge Proofs/fast Proofs/elf Proofs/lean_sig_asm
expect_status 0 sig_kraken
sed -i.bak "s/^rev = \"$pin\"$/rev = \"$OTHER\"/" "$work/sig_kraken/Proofs/lean_sig_asm/lakefile.toml"
expect_status 1 sig_kraken
grep -F "/sig_kraken/Proofs/lean_sig_asm/lake-manifest.json: \`require\` 'Kraken' has \`rev\` '$OTHER'" "$work/sig_kraken.out"
# A release tag other than the manifest's `inputRev`, the entry's `rev` the commit of the old tag.
real sig_tag Spec Bridge Proofs/fast Proofs/elf Proofs/lean_sig_asm
sed -i.bak 's/^rev = "v4.36.0"$/rev = "v4.35.0"/' "$work/sig_tag/Proofs/lean_sig_asm/lakefile.toml"
expect_status 1 sig_tag
grep -F "\`require\` 'mathlib' has \`rev\` 'v4.35.0' in lakefile.toml, but the manifest entry has \`inputRev\` 'v4.36.0'" "$work/sig_tag.out"

# The fetched checkout of a package in `SCANNED_PACKAGES` is read by a project lakefile's rules.
KRAKEN='[[require]]
name = "Kraken"
git = "https://example.com/kraken"
rev = "6930e39c710ac5e5307612e985f97520858023ab"'
kraken() {
  requires "$1" "$KRAKEN" "$(git_entry Kraken https://example.com/kraken $B $B)"
  mkdir -p "$work/$1/Proofs/elf/.lake/packages/Kraken"
}
kraken kraken_clean
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\n' > "$work/kraken_clean/Proofs/elf/.lake/packages/Kraken/lakefile.toml"
expect_status 0 kraken_clean
kraken kraken_plugin
printf 'name = "Kraken"\n[[lean_lib]]\nname = "Kraken"\nmoreLeanArgs = ["-Dx"]\n' \
  > "$work/kraken_plugin/Proofs/elf/.lake/packages/Kraken/lakefile.toml"
expect_status 1 kraken_plugin
grep -F '/Proofs/elf/.lake/packages/Kraken/lakefile.toml: key `lean_lib[0].moreLeanArgs`' "$work/kraken_plugin.out"
kraken kraken_branch
printf 'name = "Kraken"\n[[require]]\nname = "d"\ngit = "https://example.com/d"\nrev = "main"\n' \
  > "$work/kraken_branch/Proofs/elf/.lake/packages/Kraken/lakefile.toml"
expect_status 1 kraken_branch
kraken kraken_lean
printf 'import Lake\n' > "$work/kraken_lean/Proofs/elf/.lake/packages/Kraken/lakefile.lean"
expect_status 1 kraken_lean
grep -F "a scanned package's lakefile is TOML, not Lean" "$work/kraken_lean.out"

echo "lakefile-scan: all cases behave"
