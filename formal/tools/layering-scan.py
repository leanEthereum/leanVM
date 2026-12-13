#!/usr/bin/env python3
"""Forbid an import that breaks the layout's layering, and the instance's names in the generic layers.

  python3 -I tools/layering-scan.py FORMAL_DIR [PATH...]

Each Lake package is a directory under `FORMAL_DIR` with a `lakefile.toml`, named by its path from there
(`leanvm`, `leanvm/Theory`, `leanvm/Proofs/zkvm`, `apps/aggregation`); a file belongs to the deepest package
holding it, and its module is named from the package's source directory (`SOURCE`: `leanvm/Theory`'s is
`leanvm`, so its modules are `Theory.*`). A module
root (the first component of a module name) belongs to the package whose lakefile declares it: a library's
`roots` (its name by default) and `globs`, an executable's `root` (its name by default). A root no package
declares is an external package's (Lean's, Mathlib, VCVio, CompPoly, ...). The imports are a file's direct
imports. Fails, listing each hit as `file:line: import`, on:

* an import, in a `.lean` file of a package `P` (its tests, executables and scripts included), of a root of a
  package `P` does not require, directly or not (`[[require]]` with a `path`): Lake builds it in a workspace
  that holds that package (`apps/aggregation`'s), never in `P`'s own;
* a root two packages declare, and a local `require` that names no package;
* in leanVM's trees (the package `leanvm`: `Security` and `Spec`, on Lean's core alone, `CORE`; the package
  `leanvm/Theory`: `Theory`), an import of anything but the three trees and the externals (`CORE` in Security
  and Spec; in Theory `EXTERNAL`: Lean's core, Mathlib, VCVio, CompPoly, and of `common`, which `theory` requires,
  the fields' instances and VCVio's model, `THEORY_COMMON`), so of no other `Proofs/` project and no app, and:
  * Spec imports Spec and Security's foundation files, never `Security.LeanVm`;
  * Security's foundation files (`Isa`, `Permutation`, `CostMachine`, `Snark`) may import any Spec module that does not itself import `Security/LeanVm`.
    They import each other too; `Security.LeanVm` imports Spec and Security; neither imports Theory;
  * Theory imports Spec, Security and Theory;
  * within Spec and within Theory, a component (`Spec.<C>`, `Theory.<C>`) imports only itself and the
    components below it: those whose proof project (`leanvm/Proofs/<c>`) `<c>` requires, directly or not;
* in leanVM (`leanvm` and `leanvm/Proofs/*`), an import of an app's module (a root of a package of `apps/`);
* in an app's statement, a file under `apps/A/R/Statement/` (`R` a root of `apps/A`), an import of anything but
  the externals, leanVM's three trees and the apps' statements (`R'.Statement.*`); but `apps/lean_sig_asm`'s
  statement, which reads the ELF host and the ingested assembly, is fenced by `tools/statement-scan.py`;
* in leanVM's trees and the apps' statements, an `import all` of anything but the guest's generated data
  (`Guest.Statement.Data.*`, from `apps/aggregation/Guest/Statement/` alone);
* in the generic layers (`GENERIC`: `common`, `cost`, `iop`, `pcs`, `snark`; their proof projects
  `leanvm/Proofs/<g>/` and their components' folders in Spec and Theory, `leanvm/Spec/<G>/`,
  `leanvm/Theory/<G>/`), a name of the instance anywhere in a `.lean` file, comments included: `leanVM` or
  `leanISA` in any case, or a path of its verifier or its documents (`crates/verifier`, `doc/leanvm`). A
  copyright header (`/- Copyright ... -/`) and a derived-source attribution (the paragraph from `Derived
  from`) are skipped: a licence keeps them verbatim; so is a path into a generic layer
  (`leanvm/Proofs/iop/`), which names leanVM's folder only. Security's files are leanISA's by design.

The imports are read from each file's header (`module`, then `public`, `meta`, `import`, `all` and the
module names), past comments, so an `import` in a docstring passes; guillemet names (`A.«/-»`) are names,
not comments. With `PATH`s, only the files under them are searched. Directories named `.lake` are not
searched. `check-all.sh` runs it on each project it checks, and the CI on every one;
`bash tools/test-lakefile-scan.sh` tests it.
"""
import os
import re
import sys
import tomllib

IDENT = re.compile(r"(?:«[^»]*»|[^\s.«»/()\[\]{},:;\-][^\s.«»/()\[\]{},:;]*)(?:\.(?:«[^»]*»|[^\s.«»/()\[\]{},:;]+))*")
HEADER_WORDS = {"module", "public", "private", "meta", "all"}
# What Security and Spec may import besides themselves: Lean's core. What Theory and the apps' statements may
# import besides leanVM's trees and the statements.
CORE = {"Init", "Std"}
EXTERNAL = CORE | {"Mathlib", "VCVio", "CompPoly"}
# leanVM's package, Theory's, its trees, its main theorem, its proof projects' folder, and the apps' folder.
LEANVM, THEORY, TREES, MAIN = "leanvm", "leanvm/Theory", ("Security", "Spec", "Theory"), "Security.LeanVm"
PROOFS, APPS = "leanvm/Proofs/", "apps/"
# A package whose sources are found from another directory (`srcDir`): Theory's modules are `Theory.*`.
SOURCE = {THEORY: LEANVM}
# The app whose statement `tools/statement-scan.py` fences: it reads the ELF host and the ingested assembly.
FENCED = "apps/lean_sig_asm"
# What Theory imports of `common`: the fields' instances and VCVio's random-permutation model.
THEORY_COMMON = {"Common.FieldLaws", "Common.RandomPermutation"}
# The layers below the instance, which name none of it.
GENERIC = {"common", "cost", "iop", "pcs", "snark"}
INSTANCE = re.compile(r"leanvm|leanisa|crates/verifier", re.IGNORECASE)
# The generic layers' folders: their proof projects', and their components' in Spec and Theory.
GENERIC_DIRS = sorted(d for g in GENERIC for d in (PROOFS + g, f"{LEANVM}/Spec/{g.capitalize()}",
                                                    f"{LEANVM}/Theory/{g.capitalize()}"))
# What a licence keeps verbatim: copyright headers, and a derived-source attribution's paragraph; and a path
# into a generic layer, which names leanVM's folder only.
ATTRIBUTION = re.compile(r"/-\s*Copyright.*?-/|^Derived from .*?(?=\n[ \t]*\n|-/)|(?:"
                         + "|".join(map(re.escape, GENERIC_DIRS)) + r")(?![\w-])", re.DOTALL | re.MULTILINE)
# The guest's data, the one `import all` of a statement, and the statement that may write it.
DATA, DATA_IMPORTER = "Guest.Statement.Data.", "apps/aggregation/Guest/Statement/"


def walk(top: str):
    """The directories under `top`, `.lake` skipped, with their files."""
    for dirpath, dirnames, filenames in os.walk(top):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        yield dirpath, filenames


def rel(formal: str, path: str) -> str:
    return os.path.relpath(os.path.abspath(path), os.path.abspath(formal)).replace(os.sep, "/")


def packages(formal: str) -> list[str]:
    """Every package, by its path from `formal`."""
    return sorted(rel(formal, d) for d, files in walk(formal)
                  if "lakefile.toml" in files and os.path.abspath(d) != os.path.abspath(formal))


def package_of(names: list[str], path: str) -> str | None:
    """The deepest package holding `path` (from `formal`)."""
    held = [p for p in names if path.startswith(p + "/")]
    return max(held, key=len) if held else None


def first(name: str) -> str:
    """The root of a module name or glob (`Guest.*`, `Sphincs.Statement.+`)."""
    name = name.strip()
    if name.startswith("«"):
        return name[1 : name.index("»")]
    return name.split(".")[0]


def read_lakefiles(formal: str, names: list[str]) -> tuple[dict[str, str], dict[str, set[str]], list[str]]:
    """The roots' packages, each package's transitive requirements (itself included), and the hits."""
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
            q = rel(formal, os.path.normpath(os.path.join(formal, p, req["path"])))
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
    for dirpath, filenames in walk(top):
        for name in sorted(filenames):
            if name.endswith(".lean") and name != "lakefile.lean":
                yield os.path.join(dirpath, name)


def generic(path: str) -> bool:
    """Whether a file (its path from `formal`) is in a generic layer."""
    return any(path.startswith(d + "/") or path == d + ".lean" for d in GENERIC_DIRS)


class Leanvm:
    """The import rule of leanVM's trees."""

    def __init__(self, formal: str, closure: dict[str, set[str]]):
        self.formal, self.closure, self.imports = formal, closure, {}

    def imports_main(self, module: str) -> bool:
        """Whether the module of leanVM's trees imports `Security.LeanVm` directly."""
        if module not in self.imports:
            path = os.path.join(self.formal, LEANVM, *module.split(".")) + ".lean"
            self.imports[module] = os.path.isfile(path) and any(m == MAIN for _, m, _ in header_imports(path))
        return self.imports[module]

    def below(self, tree: str, here: str, there: str) -> str | None:
        """Why component `there` of `tree` is not below component `here`, or `None` if it is."""
        if here == there:
            return None
        project = PROOFS + here.lower()
        if project not in self.closure:
            return f"{tree}.{here} has no proof project ({project}) to order its components"
        if PROOFS + there.lower() in self.closure[project]:
            return None
        return f"{tree}.{there} is not below {tree}.{here} ({project} does not require {PROOFS}{there.lower()})"

    def check(self, module: str, imported: str) -> str | None:
        """Why the module of leanVM's trees may not import `imported`, or `None` if it may."""
        tree, root = module.split(".")[0], first(imported)
        names, parts = imported.split("."), module.split(".")
        if tree != "Theory" and root in CORE or tree == "Theory" and (root in EXTERNAL or imported in THEORY_COMMON):
            return None
        if root not in TREES:
            if tree != "Theory":
                return "Security and Spec import only Security, Spec and Lean's core (Init, Std)"
            return ("Theory imports only Security, Spec, Theory, Lean's core, Mathlib, VCVio, CompPoly and "
                    + ", ".join(sorted(THEORY_COMMON)))
        if tree == "Spec":
            if root == "Theory" or imported == MAIN:
                return "Spec imports only Spec, Security's foundation files and the externals"
        elif tree == "Security":
            if root == "Theory":
                return "Security imports only Spec, Security and the externals"
            if module != MAIN and imported == MAIN:
                return f"a foundation file of Security does not import {MAIN}"
            if module != MAIN and root == "Spec" and self.imports_main(imported):
                return f"a foundation file of Security imports no Spec module that imports {MAIN}"
            return None
        if root == tree and len(parts) > 1 and len(names) > 1:
            return self.below(tree, parts[1], names[1])
        return None


def scan(formal: str, paths: list[str]) -> list[str]:
    names = packages(formal)
    owner, closure, hits = read_lakefiles(formal, names)
    rules = Leanvm(formal, closure)
    seen = set()
    for top in paths or [formal]:
        if rel(formal, top).startswith("..") or not os.path.exists(top):
            hits.append(f"{top}: not in a project of {formal}")
            continue
        for path in lean_files(top):
            here = rel(formal, path)
            project = package_of(names, here)
            if project is None or here in seen:
                continue
            seen.add(here)
            if generic(here):
                with open(path, encoding="utf-8", errors="replace") as f:
                    text = ATTRIBUTION.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), f.read())
                for m in INSTANCE.finditer(text):
                    hits.append(f"{path}:{text.count(chr(10), 0, m.start()) + 1}: names the instance "
                                f"(`{m.group(0)}`) in a generic layer")
            source = SOURCE.get(project, project)
            parts = here[len(source) + 1 :].split("/")
            module = here[len(source) + 1 : -len(".lean")].replace("/", ".")
            in_trees = project in (LEANVM, THEORY) and parts[0] in TREES
            leanvm = project in (LEANVM, THEORY) or project.startswith(PROOFS)
            statement = (project.startswith(APPS) and project != FENCED and len(parts) > 2
                         and owner.get(parts[0]) == project and parts[1] == "Statement")
            for line, imported, all_ in header_imports(path):
                q = owner.get(first(imported))
                if leanvm and q is not None and q.startswith(APPS):
                    hits.append(f"{path}:{line}: imports {imported}, of the app {q}: leanVM imports no app")
                elif q is not None and q not in closure[project]:
                    hits.append(f"{path}:{line}: imports {imported}, of {q}, which {project} does not require")
                if in_trees:
                    why = rules.check(module, imported)
                    if why:
                        hits.append(f"{path}:{line}: {module} imports {imported}: {why}")
                if statement and not (first(imported) in EXTERNAL or first(imported) in TREES and q in (LEANVM, THEORY)
                                      or q is not None and q.startswith(APPS)
                                      and imported.split(".")[1:2] == ["Statement"]):
                    hits.append(f"{path}:{line}: a statement imports {imported}, neither Lean's core, Mathlib, VCVio, "
                                f"CompPoly, leanVM's Security, Spec, Theory nor an app's statement")
                if (in_trees or statement) and all_ and not (imported.startswith(DATA)
                                                             and here.startswith(DATA_IMPORTER)):
                    hits.append(f"{path}:{line}: a statement imports all of {imported}: only the guest's statement "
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
