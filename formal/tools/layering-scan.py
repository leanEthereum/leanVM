#!/usr/bin/env python3
"""Forbid an import of a project the importing project does not require, and the instance's names in the
generic layers.

  python3 -I tools/layering-scan.py FORMAL_DIR [PATH...]

Each Lake project is a directory `FORMAL_DIR/P` with a `lakefile.toml`. A module root (the first
component of a module name) belongs to the project whose lakefile declares it: a library's `roots`
(its name by default) and `globs`, an executable's `root` (its name by default). A project may import
its own roots and those of the projects it requires, directly or not (`[[require]]` with a `path`);
a root no project declares is an external package's (Lean's, Mathlib, VCVio, CompPoly, ...) and passes.
Fails, listing each hit as `file:line: import`, on:

* an import, in a `.lean` file under `FORMAL_DIR/P` (its tests, executables and scripts included), of a
  root of a project `P` does not require: Lake builds it in a workspace that holds that project
  (`guest`'s), never in `P`'s own;
* a root two projects declare, and a local `require` that names no project;
* in a statement, a file under `FORMAL_DIR/P/R/Statement/` (`R` a root of `P`), an import of anything but
  Mathlib, VCVio, CompPoly, FastFields and the projects' statements (`R'.Statement.*`), and an `import all`
  of anything but the guest's data (`Guest.Statement.Data.*`, from the guest's statement alone);
* in the generic layers (`GENERIC`: `common`, `cost`, `iop`, `pcs`, `snark`), a name of the instance
  anywhere in a `.lean` file, comments included: `leanVM` or `leanISA` in any case, or a path of its
  verifier or its documents (`crates/verifier`, `doc/leanvm`). A copyright header (`/- Copyright ... -/`)
  and a derived-source attribution (the paragraph from `Derived from`) are skipped: a licence keeps them
  verbatim.

The imports are read from each file's header (`module`, then `public`, `meta`, `import`, `all` and the
module names), past comments, so an `import` in a docstring passes; guillemet names (`A.«/-»`) are names,
not comments. With `PATH`s, only the files under
them are searched. Directories named `.lake` are not searched. `check-all.sh` runs it on each project it
checks, and the CI on every one; `bash tools/test-lakefile-scan.sh` tests it.
"""
import os
import re
import sys
import tomllib

IDENT = re.compile(r"(?:«[^»]*»|[^\s.«»/()\[\]{},:;\-][^\s.«»/()\[\]{},:;]*)(?:\.(?:«[^»]*»|[^\s.«»/()\[\]{},:;]+))*")
HEADER_WORDS = {"module", "public", "private", "meta", "all"}
# What a statement may import besides the projects' statements.
STATEMENT_EXTERNAL = {"Mathlib", "VCVio", "CompPoly", "FastFields"}
# The layers below the instance, which name none of it.
GENERIC = {"common", "cost", "iop", "pcs", "snark"}
INSTANCE = re.compile(r"leanvm|leanisa|crates/verifier", re.IGNORECASE)
# What a licence keeps verbatim: copyright headers, and a derived-source attribution's paragraph.
ATTRIBUTION = re.compile(r"/-\s*Copyright.*?-/|^Derived from .*?(?=\n[ \t]*\n|-/)", re.DOTALL | re.MULTILINE)
# The guest's data, the one `import all` of a statement, and the statement that may write it.
DATA, DATA_IMPORTER = "Guest.Statement.Data.", os.path.join("guest", "Guest", "Statement")


def projects(formal: str) -> list[str]:
    return sorted(d for d in os.listdir(formal) if os.path.isfile(os.path.join(formal, d, "lakefile.toml")))


def first(name: str) -> str:
    """The root of a module name or glob (`Guest.*`, `Sphincs.Statement.+`)."""
    name = name.strip()
    if name.startswith("«"):
        return name[1 : name.index("»")]
    return name.split(".")[0]


def read_lakefiles(formal: str) -> tuple[dict[str, str], dict[str, set[str]], list[str]]:
    """The roots' projects, each project's transitive requirements (itself included), and the hits."""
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
                hits.append(f"{path}: the module root `{r}` is also {owner[r]}'s")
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
    """The text with comments blanked, lines kept (a comment still open at the end blanked too);
    a guillemet name (`«/-»`) is kept whole."""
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
        elif text[i] == "«":
            j = text.find("»", i + 1)
            j = n if j < 0 else j + 1
            out.append(text[i:j])
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def header_imports(path: str) -> list[tuple[int, str, bool]]:
    """The modules the header imports, with their lines and whether `import all`."""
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


def parse_header(code: str) -> tuple[list[tuple[int, str, bool]], bool]:
    """The header's imports, and whether the header ended within `code` (a token after it)."""
    imports = []
    pos, n, expect_name, all_ = 0, len(code), False, False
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
                all_ = True
            else:
                imports.append((code.count("\n", 0, pos) + 1, word, all_))
                expect_name, all_ = False, False
        elif word == "import":
            expect_name = True
        elif word not in HEADER_WORDS:
            return imports, True
        pos = m.end()
        if pos >= n:
            return imports, False


def lean_files(top: str):
    if os.path.isfile(top):
        yield top
        return
    for dirpath, dirnames, filenames in os.walk(top):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for name in sorted(filenames):
            if name.endswith(".lean") and name != "lakefile.lean":
                yield os.path.join(dirpath, name)


def scan(formal: str, paths: list[str]) -> list[str]:
    owner, closure, hits = read_lakefiles(formal)
    formal_abs = os.path.abspath(formal)
    tops = paths or [os.path.join(formal, p) for p in projects(formal)]
    for top in tops:
        rel = os.path.relpath(os.path.abspath(top), formal_abs)
        project = rel.split(os.sep)[0]
        if rel.startswith("..") or project not in closure:
            hits.append(f"{top}: not in a project of {formal}")
            continue
        for path in lean_files(top):
            if project in GENERIC:
                with open(path, encoding="utf-8", errors="replace") as f:
                    text = ATTRIBUTION.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), f.read())
                for m in INSTANCE.finditer(text):
                    hits.append(f"{path}:{text.count(chr(10), 0, m.start()) + 1}: names the instance "
                                f"(`{m.group(0)}`) in a generic layer")
            parts = os.path.relpath(os.path.abspath(path), formal_abs).split(os.sep)
            statement = len(parts) > 3 and owner.get(parts[1]) == project and parts[2] == "Statement"
            for line, module, all_ in header_imports(path):
                q = owner.get(first(module))
                if q is not None and q not in closure[project]:
                    hits.append(f"{path}:{line}: imports {module}, of {q}, which {project} does not require")
                if not statement:
                    continue
                names = module.split(".")
                if not (first(module) in STATEMENT_EXTERNAL or (q is not None and names[1:2] == ["Statement"])):
                    hits.append(f"{path}:{line}: a statement imports {module}, neither Mathlib, VCVio, CompPoly, "
                                f"FastFields nor a statement")
                if all_ and not (module.startswith(DATA) and os.path.join(*parts[:3]) == DATA_IMPORTER):
                    hits.append(f"{path}:{line}: a statement imports all of {module}: only the guest's statement "
                                f"imports all, of its data ({DATA}*)")
    return hits


def main(args: list[str]) -> int:
    if not args:
        print(__doc__, file=sys.stderr)
        return 2
    hits = scan(args[0], args[1:])
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} hit(s) across the projects' layering", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
