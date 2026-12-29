#!/usr/bin/env bash
# Mutation tests of the prover pin's inventory. `scripts/inventory-gen.py --check` accepts the modules of
# `ProverAsm/Inventory/Parsed/` and rejects a copy with a changed byte, without a module or with one more. The kernel's
# comparison with the ingested lists accepts a function's directives and a list's tables as the script read them, and
# rejects them with one operand or one byte changed.
# Runs in a temporary directory and never modifies the working tree.
#
# Usage, after `scripts/inventory-gen.py` and `lake build ProverAsmInventory`: run/test-inventory-gen.sh
set -euo pipefail
pkg=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
parsed=$pkg/ProverAsm/Inventory/Parsed
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }

gen() { python3 -I "$pkg/scripts/inventory-gen.py" --check --dir "$tmp/parsed" > "$tmp/out" 2>&1; }
# `rejects WHAT TEXT`: `--check` fails on the changed copy and names the file. Then the copy is made again.
rejects() {
  if gen; then fail "--check accepts $1"; fi
  grep -qF "$2" "$tmp/out" || { cat "$tmp/out" >&2; fail "--check fails on $1 for another reason"; }
  rm -rf "$tmp/parsed"
  cp -R "$parsed" "$tmp/parsed"
}
cp -R "$parsed" "$tmp/parsed"
gen || { cat "$tmp/out" >&2; fail "--check rejects the modules of ProverAsm/Inventory/Parsed"; }
python3 -I - "$tmp/parsed/Tables.lean" <<'PY'
import pathlib, sys
path = pathlib.Path(sys.argv[1])
data = bytearray(path.read_bytes())
data[len(data) // 2] ^= 1
path.write_bytes(data)
PY
rejects "a changed byte" "Tables.lean differs"
rm "$tmp/parsed/CodeEq1.lean"
rejects "a missing module" "CodeEq1.lean is missing"
cp "$tmp/parsed/Code1.lean" "$tmp/parsed/Code1b.lean"
rejects "a module more" "Code1b.lean is not one of the script's"
echo "inventory-gen.py --check rejects a changed byte, a missing module and a module more"

# One file with the last module of directives, or the tables, and the kernel's check of it, as it is and changed.
python3 -I - "$parsed" "$tmp" <<'PY'
import pathlib, re, sys
parsed, tmp = map(pathlib.Path, sys.argv[1:])
last = max(int(p.stem[4:]) for p in parsed.glob("Code[0-9]*.lean"))

def body(name):
    """The imports from outside `Parsed/` and the declarations of a generated module."""
    text = (parsed / f"{name}.lean").read_text()
    imports = [i for i in re.findall(r"^public import (\S+)$", text, re.M) if ".Parsed." not in i]
    return imports, text.split("namespace ProverAsm.Inventory.Parsed\n", 1)[1].rsplit("\nend ProverAsm", 1)[0]

def write(name, data, check, old, new):
    """`<name>.lean` and `<name>Changed.lean`, whose data has the first match of `old` replaced by `new`."""
    (imports, text), (more, theorems) = body(data), body(check)
    changed, n = re.subn(old, new, text, count=1)
    assert n == 1 and changed != text, name
    for suffix, defs in ("", text), ("Changed", changed):
        header = "".join(f"import {i}\n" for i in dict.fromkeys(imports + more)) + "\nnamespace InventoryTest\n"
        (tmp / f"{name}{suffix}.lean").write_text(header + defs + theorems + "\nend InventoryTest\n")

write("Code", f"Code{last}", f"CodeEq{last}", r"\(\.reg \(\.low \.(?!rdx\b)\w+ ", "(.reg (.low .rdx ")
write("Table", "Tables", "TablesEq0", r"(\(\"[^\"]+\",\s*\[)(\d+)", lambda m: m[1] + str(int(m[2]) ^ 1))
PY
cd "$pkg"
for name in Code Table; do
  lake env lean "$tmp/$name.lean" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; fail "Lean rejects $name.lean unchanged"; }
  if lake env lean "$tmp/${name}Changed.lean" > "$tmp/out" 2>&1; then fail "Lean accepts ${name}Changed.lean"; fi
  grep -q "error: .*decide.* proved that the proposition" "$tmp/out" ||
    { cat "$tmp/out" >&2; fail "Lean rejects ${name}Changed.lean for another reason"; }
done
echo "the kernel rejects a changed operand of a directive and a changed byte of a table"
