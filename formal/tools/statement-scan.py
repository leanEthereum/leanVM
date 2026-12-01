#!/usr/bin/env python3
"""Check inter-project Lake layering and statement-only import boundaries under `formal/`.

  python3 -I formal/tools/statement-scan.py FORMAL_DIR

Two checks, both using a real Lean header parser (skipping `--` and nested `/- ... -/` comments):

1. Lake project layering: each directory `FORMAL_DIR/P` with a `lakefile.toml` owns the module roots
   declared by its libraries and executables. Fails if two projects declare the same root, if a local
   `[[require]]` path names no project, or if a `.lean` file under `P` imports a root owned by a
   project that `P` does not transitively require.

2. Statement-only import fence: auto-discovers `FORMAL_DIR/Statement/` and every per-project
   `FORMAL_DIR/P/<Root>/Statement/` directory.
   - `FORMAL_DIR/Statement/` may import only `Mathlib`, `VCVio`, `CompPoly`, `FastFields`,
     `Statement`, and `all Statement.Data.*` (never `Kraken`, `Elf`, or proof projects).
   - `SphincsAsm/Statement/` may import only `Mathlib`, `VCVio`, `CompPoly`, `FastFields`,
     `Statement`, `Kraken`, `SphincsAsm.Statement.*`, pure ELF host/layout definitions in `Elf`
     (never `Sym`), pure wire decoders (`Native.Bytes`, `Native.Sphincs.Layout`), and pure ingested
     assembly/label data (`NativeRustc{X64,Arm}.Rodata.Names`, `NativeRustc{X64,Arm}.Code.*`).
   - Any other per-project `<Root>/Statement/` may import only `Mathlib`, `VCVio`, `CompPoly`,
     `FastFields`, `Statement`, and `*.Statement.*`.
"""

import os
import re
import sys
import tomllib

IDENT = re.compile(
    r"(?:«[^»]*»|[^\s«»/()\[\]{},:;\-][^\s«»/()\[\]{},:;]*)"
    r"(?:\.(?:«[^»]*»|[^\s.«»/()\[\]{},:;]+))*"
)
HEADER_WORDS = {"module", "public", "private", "meta", "all"}

PURE_ELF_STATEMENT_MODS = {
    "Elf.MultiLayout",
    "Elf.ReadRegions",
    "Elf.ElfWitness",
    "Elf.X64.ElfHost",
    "Elf.X64.Basic",
    "Elf.X64.Data",
    "Elf.X64.Restrict",
    "Elf.X64.Spec.Mem",
    "Elf.X64.Spec.Got",
    "Elf.Arm.Host",
    "Elf.Arm.ElfHost",
    "Elf.Arm.Basic",
    "Elf.Arm.Data",
    "Elf.Arm.Restrict",
    "Elf.Arm.Spec.Mem",
}

PURE_SPHINCS_ASM_DATA_MODS = {
    "Native.Bytes",
    "Native.Sphincs.Layout",
    "NativeRustcX64.Rodata.Names",
    "NativeRustcArm.Rodata.Names",
}

BASE_STATEMENT_ROOTS = {"Mathlib", "VCVio", "CompPoly", "FastFields", "Statement"}


def projects(formal: str) -> list[str]:
    return sorted(
        d for d in os.listdir(formal)
        if os.path.isfile(os.path.join(formal, d, "lakefile.toml"))
    )


def first(name: str) -> str:
    name = name.strip()
    if name.startswith("«"):
        return name[1 : name.index("»")]
    return name.split(".")[0]


def read_lakefiles(formal: str) -> tuple[dict[str, str], dict[str, set[str]], list[str]]:
    names = projects(formal)
    owner: dict[str, str] = {}
    direct: dict[str, set[str]] = {}
    hits: list[str] = []
    for p in names:
        path = os.path.join(formal, p, "lakefile.toml")
        with open(path, "rb") as f:
            doc = tomllib.load(f)
        roots = set()
        for lib in doc.get("lean_lib", []):
            for r in lib.get("roots", [lib["name"]] if "globs" not in lib else []):
                roots.add(first(r))
            for g in lib.get("globs", []):
                roots.add(first(g))
        for exe in doc.get("lean_exe", []):
            roots.add(first(exe.get("root", exe["name"])))
        for r in sorted(roots):
            if r in owner and owner[r] != p:
                hits.append(f"{path}: module root `{r}` is also declared by `{owner[r]}`")
            owner.setdefault(r, p)
        direct[p] = set()
        for req in doc.get("require", []):
            if "path" not in req:
                continue
            q = os.path.basename(os.path.normpath(os.path.join(formal, p, req["path"])))
            if q in names:
                direct[p].add(q)
            else:
                hits.append(f"{path}: `require` {req['name']!r} at {req['path']!r} names no project")
    closure: dict[str, set[str]] = {}

    def reach(p: str) -> set[str]:
        if p not in closure:
            closure[p] = {p}
            for q in direct[p]:
                closure[p] |= reach(q)
        return closure[p]

    for p in names:
        reach(p)
    return owner, closure, hits


def strip_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def parse_header(code: str) -> tuple[list[tuple[int, str, bool]], bool]:
    imports: list[tuple[int, str, bool]] = []
    pos, n, expect_name, saw_all = 0, len(code), False, False
    while True:
        while pos < n and code[pos].isspace():
            pos += 1
        if pos >= n:
            return imports, False
        m = IDENT.match(code, pos)
        if not m:
            return imports, True
        word = m.group(0)
        if expect_name:
            if word == "all":
                saw_all = True
            else:
                imports.append((code.count("\n", 0, pos) + 1, word, saw_all))
                expect_name = False
                saw_all = False
        elif word == "import":
            expect_name = True
            saw_all = False
        elif word not in HEADER_WORDS:
            return imports, True
        pos = m.end()
        if pos >= n:
            return imports, False


def header_imports(path: str) -> list[tuple[int, str, bool]]:
    size = 1 << 12
    with open(path, encoding="utf-8", errors="replace") as f:
        text = f.read(size)
        while True:
            imports, complete = parse_header(strip_comments(text))
            more = "" if complete else f.read(size)
            if not more:
                return imports
            text += more
            size *= 2


def lean_files(top: str):
    for dirpath, dirnames, filenames in os.walk(top):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for name in sorted(filenames):
            if name.endswith(".lean") and name != "lakefile.lean":
                yield os.path.join(dirpath, name)


def allowed_in_statement(project: str, root: str, module: str, is_all: bool) -> bool:
    parts = module.split(".")
    mod_root = parts[0]
    if project == "Statement":
        if is_all:
            return module.startswith("Statement.Data.")
        return mod_root in BASE_STATEMENT_ROOTS
    if is_all:
        return False
    if mod_root in BASE_STATEMENT_ROOTS:
        return True
    if len(parts) >= 2 and parts[1] == "Statement":
        return True
    if project == "lean_sphincs_asm" and root == "SphincsAsm":
        if mod_root == "Kraken":
            return True
        if module in PURE_ELF_STATEMENT_MODS or module in PURE_SPHINCS_ASM_DATA_MODS:
            return True
        if module.startswith(("NativeRustcX64.Code.", "NativeRustcArm.Code.")):
            return True
        return False
    return False


def scan(formal: str) -> list[str]:
    owner, closure, hits = read_lakefiles(formal)
    for p in projects(formal):
        p_dir = os.path.join(formal, p)
        # 1. Layering check across every .lean file in project `p`
        for path in lean_files(p_dir):
            for line, module, _is_all in header_imports(path):
                q = owner.get(first(module))
                if q is not None and q not in closure[p]:
                    hits.append(f"{path}:{line}: imports `{module}` from `{q}`, which `{p}` does not require")

        # 2. Statement import-fence check for `formal/Statement` and any `formal/P/<Root>/Statement`
        stmt_dirs: list[tuple[str, str]] = []
        if p == "Statement":
            stmt_dirs.append(("Statement", p_dir))
        else:
            for entry in sorted(os.listdir(p_dir)):
                cand = os.path.join(p_dir, entry, "Statement")
                if os.path.isdir(cand):
                    stmt_dirs.append((entry, cand))
        for root, sdir in stmt_dirs:
            for path in lean_files(sdir):
                for line, module, is_all in header_imports(path):
                    if not allowed_in_statement(p, root, module, is_all):
                        kind = "import all" if is_all else "import"
                        hits.append(f"{path}:{line}: statement module forbids `{kind} {module}`")
    return hits


def main(args: list[str]) -> int:
    if len(args) != 1:
        print("usage: statement-scan.py FORMAL_DIR", file=sys.stderr)
        return 2
    hits = scan(args[0])
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} layering/statement boundary violation(s)", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
