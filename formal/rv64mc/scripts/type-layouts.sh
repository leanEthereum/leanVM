#!/usr/bin/env bash
# Writes the layouts rustc gives the types a spec names: layouts.txt, written to Rv64mc/Gen/Layouts.lean (namespace
# Rv64mc.Gen.Layouts), from guest/ built as `regen.sh` builds it (no rustflags, `--locked`), in a fresh directory under
# out/ where guest/verifier, the link to crates/verifier, is a copy (version and edition the workspace's, its lints
# dropped).
#
#   scripts/type-layouts.sh [--check]
#
# Two sources, both rustc's: `-Zprint-type-sizes` on a release build of the guest (the field names and offsets of
# alloc's types, which no module can name), and `#[rustc_dump_layout(debug)]` on an alias of each other type, added to
# a copy of its module and type-checked (sizes, field offsets, and an enum's tag and encoding, which
# `-Zprint-type-sizes` does not print). Neither changes a layout: they only print it.
# --check writes nothing and exits 1 if Layouts.lean would change.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
check=
while [ $# -gt 0 ]; do
  case $1 in
    --check) check=--check ;;
    *) echo "usage: $0 [--check]" >&2; exit 2 ;;
  esac
  shift
done
mkdir -p "$here/out"
tmp=$(mktemp -d "$here/out/layouts.XXXXXX")
# LAYOUTS_KEEP=1 keeps the directory, to rerun `type-layouts.py gen` on its outputs.
[ -n "${LAYOUTS_KEEP:-}" ] || trap 'rm -rf "${tmp:?}"' EXIT
b=$tmp/guest
spec=$here/layouts.txt out=$here/Rv64mc/Gen/Layouts.lean src=$b/verifier/src
locked=(--locked)
fresh() {
  rm -rf "$b/src" "$b/verifier"
  mkdir -p "$b/verifier"
  (cd "$here/guest" && cp -r .cargo Cargo.toml Cargo.lock build.rs link.x rust-toolchain.toml src "$b/")
  cp -r "$here/guest/verifier/src" "$b/verifier/"
  # Outside the repository's workspace, the copy cannot inherit from it: its version and edition are written in.
  python3 -I -c 'import sys, tomllib
w = tomllib.load(open(sys.argv[1], "rb"))["workspace"]["package"]
out, lints = [], False
for line in open(sys.argv[2]):
    k = line.strip().removesuffix(".workspace = true")
    lints = line.strip() == "[lints]" or (lints and not line.startswith("["))
    if not lints:
        out.append(f"{k} = \"{w[k]}\"\n" if k in w and k != line.strip() else line)
open(sys.argv[3], "w").write("".join(out))' "$here/../../Cargo.toml" "$here/guest/verifier/Cargo.toml" \
    "$b/verifier/Cargo.toml"
}
# No rustflags but the probes' (an empty CARGO_ENCODED_RUSTFLAGS replaces every configured one).
flags() {
  local IFS=$'\x1f'
  echo "$*"
}
# rustc prints a crate's own types without the crate's name (the guest's `Heap` and the allocator's are both
# `Heap`): each line a crate prints gets the prefix `[CRATE] `, which type-layouts.py reads.
cat > "$tmp/prefix-crate.sh" <<'WRAPPER'
#!/usr/bin/env bash
set -o pipefail
crate= prev=
for a in "$@"; do
  [ "$prev" = --crate-name ] && crate=$a
  prev=$a
done
case $crate in
  "" | ___) exec "$@" ;;
esac
"$@" | sed "s/^/[$crate] /"
WRAPPER
chmod +x "$tmp/prefix-crate.sh"
pts_build() { RUSTC_WRAPPER=$tmp/prefix-crate.sh cargo_in "$@"; }
cargo_in() {
  (cd "$b" && CARGO_ENCODED_RUSTFLAGS=$1 CARGO_TARGET_DIR=$b/target timeout 1800 cargo "${@:2}")
}
fresh
pts_build "$(flags -Z print-type-sizes)" build --release "${locked[@]}" >"$tmp/pts.txt" 2>"$tmp/build.log" ||
  { tail -20 "$tmp/build.log"; exit 1; }
# Each check fails by design: every dumped layout is an error.
python3 -I "$here/scripts/type-layouts.py" probe "$spec" "$src" "$b/src/main.rs" lib
cargo_in "$(flags)" check --release "${locked[@]}" -p verifier 2>"$tmp/dump.txt" &&
  { echo "the probes printed nothing" >&2; exit 1; }
fresh
python3 -I "$here/scripts/type-layouts.py" probe "$spec" "$src" "$b/src/main.rs" main
cargo_in "$(flags)" check --release "${locked[@]}" --bin verifier-rv64 2>>"$tmp/dump.txt" &&
  { echo "the probes printed nothing" >&2; exit 1; }
python3 -I "$here/scripts/type-layouts.py" gen "$spec" "$src" "$b/src/main.rs" "$tmp/pts.txt" "$tmp/dump.txt" "$out" \
  $check
