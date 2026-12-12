#!/usr/bin/env python3
"""Forbid options that skip the kernel in the projects' lakefiles, any requirement of the statement's, and
any way the proofs could build against another statement than `Statement/`'s.

  python3 -I tools/lakefile-scan.py FORMAL_DIR

Fails, listing each hit, on:

* a Lean lakefile (`lakefile.lean`) anywhere under `FORMAL_DIR` but the root's, outside `.lake`
  directories: Lake reads it before a `lakefile.toml`, and Lean code can spell an option from pieces that
  no search of its text finds. The projects' lakefiles are TOML, each `FORMAL_DIR/<project>/lakefile.toml`;
  one deeper is a hit too.
* in a project's `lakefile.toml`, read as TOML (escapes decoded, dotted keys split), any `debug` option
  (`debug.skipKernelTC` and the others): a key `debug`, a key or a string that contains `debug.` or
  `skipKernelTC` (`[leanOptions]`, a library's `leanOptions`, `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]`);
  and any key `moreLeanArgs`, `weakLeanArgs`, `moreServerOptions`, `plugins` or `dynlibs`, which pass
  arguments to `lean` or load native code into it, or `packagesDir` (compared without case, `-` or `_`).
* in `FORMAL_DIR/Statement/lakefile.toml`, any key but `name`, `version`, `defaultTargets`,
  `leanOptions` and one `lean_lib` (`name = "Statement"`, `srcDir = ".."`, `globs`): no `require` in
  any spelling TOML accepts, no other library, roots, arguments, plugins or native libraries; `leanOptions`
  other than `STATEMENT_OPTIONS`, which fix how the statement elaborates, compared with their types
  (`autoImplicit = 0` fails) and as nested tables (a quoted key `"pp.unicode.fun"` fails); a
  `defaultTargets` other than `["Statement"]`; a glob that is not `Statement` followed by one or more
  names and an optional `.+` (`srcDir = ".."` makes a sibling directory's module buildable, and a bare
  `Statement` builds `FORMAL_DIR/Statement.lean`; no `«»`, no `..`); a file `FORMAL_DIR/Statement.lean`;
  and in its `lake-manifest.json`, a package.
* in every other project's `lakefile.toml`, a library root or glob (a library's name, without `roots`) or
  an executable's root outside the project's own module prefixes (`PREFIXES`), which shadows a module
  of the statement or of another project; in `common`, `lean_xmss`, `lean_sphincs`, `lean_da`, `lean_vm`
  and `lean_sig_asm` (`PROOF_PROJECTS`), a `statement` requirement other than exactly
  `{ name = "statement", path = "../Statement" }`, or none; and in every project, a requirement by
  `path`, `source` or `copy` other than exactly
  `{ name = N, path = "../P" }`, `P` a sibling project and `N` its package's name, or a `git` requirement
  under a sibling's name; a requirement by neither `path` nor `git` (Reservoir's), or a `git` one whose
  `rev` is not a 40-digit commit hash or a release tag (`v4.36.0`, `v4.36.0-rc1`): any other `rev` is a
  branch, which moves.
* the lakefile of the checkout of each package in `SCANNED_PACKAGES` that a project requires
  (`FORMAL_DIR/<project>/.lake/packages/<name>/`), when Lake has fetched it, by the rules of a project's
  `lakefile.toml` above (a Lean one is a hit): the proofs import its modules, so its options reach the
  kernel's input.
* in a project's `lake-manifest.json`, which is what Lake materializes path dependencies from (it does not
  check an entry's `dir` against the lakefile's `path`, and it reads the entry's `configFile`): a
  `packagesDir` other than `.lake/packages`; a package listed twice; a `path` entry that is not a sibling
  project `../P` under its package's name, with `configFile = "lakefile.toml"`,
  `manifestFile = "lake-manifest.json"` and no `copy`; a `git` entry under a sibling's name; in the
  projects of `PROOF_PROJECTS`, no `statement` entry. And a `.lake/package-overrides.json` in a
  project, whose entries Lake prefers to the manifest's.
* for each `git` requirement of a project's `lakefile.toml` (`git = URL` or `git = { url = URL }`), no
  `git` entry of its name in the manifest, or one with another `url`, `scope` or `subDir`, or a revision
  that differs from the lakefile's `rev`; and a `rev` inside a `git` table, which Lake does not read.
  Lake checks out the entry's `rev` from the entry's `subDir`, and only warns when the lakefile's `rev`
  or `url` differs from the entry's `inputRev` or `url`, so a lakefile can name one commit while Lake
  builds another. A commit hash must be both the entry's `rev`
  and its `inputRev`, as `lake update` writes them. A release tag must be its `inputRev` (its `rev` is
  the commit the tag named when `lake update` ran).
* a `lean-toolchain` (`FORMAL_DIR` and each project's) that is not an official `leanprover/lean4:vX`
  release, or differs from the first one, or a project without one.

The root `FORMAL_DIR/lakefile.lean`, which builds no Lean but runs `check-all.sh`, is searched as text. The
CI (`.github/workflows/lean.yml`) and `check-all.sh` both run it.
"""
import glob
import json
import os
import re
import sys
import tomllib

TEXT = re.compile(r"skipKernelTC|debug\.")
# Keys that pass arguments to `lean` or load native code into it, or move the fetched packages, by `normal`.
KEYS = {"debug", "moreleanargs", "weakleanargs", "moreserveroptions", "plugins", "dynlibs", "packagesdir"}
COMMIT = re.compile(r"[0-9a-f]{40}")
RELEASE = re.compile(r"v\d+\.\d+\.\d+(?:-rc\d+)?")
# Packages, by their `require` name, whose fetched lakefiles are scanned too.
SCANNED_PACKAGES = {"Kraken"}


def normal(key: str) -> str:
    return key.replace("-", "").replace("_", "").lower()


def forbidden(s: str, key: bool) -> bool:
    return bool(TEXT.search(s)) or (key and normal(s) in KEYS)


def walk(value, path: str, hits: list[str]) -> None:
    if isinstance(value, dict):
        for k, v in value.items():
            here = f"{path}.{k}" if path else k
            if forbidden(k, key=True):
                hits.append(f"key `{here}`")
            walk(v, here, hits)
    elif isinstance(value, list):
        for i, v in enumerate(value):
            walk(v, f"{path}[{i}]", hits)
    elif isinstance(value, str) and forbidden(value, key=False):
        hits.append(f"`{path}` = {value!r}")


STATEMENT_KEYS = {"name", "version", "defaultTargets", "leanOptions", "lean_lib"}
STATEMENT_LIB_KEYS = {"name", "srcDir", "globs"}
STATEMENT_OPTIONS = {"warningAsError": True, "autoImplicit": False, "relaxedAutoImplicit": False,
                     "pp": {"unicode": {"fun": True}}}
PROOF_PROJECTS = ("common", "lean_xmss", "lean_sphincs", "lean_da", "lean_vm", "lean_sig_asm")
# Each project's own module prefixes: its libraries' roots and globs stay under them.
PREFIXES = {
    "common": ("Common",),
    "fast_fields": ("FastFields",),
    "lean_xmss": ("LeanXmss", "XmssSecurity"),
    "lean_sphincs": ("Sphincs", "LeanSphincs"),
    "lean_da": ("PqDas", "LeanDa"),
    "lean_vm": ("LeanVM", "LeanVMTests"),
    "elf": ("Elf", "RustcIngest"),
    "lean_sig_asm": ("Native", "NativeRustc", "NativeRustcArm", "NativeRustcX64", "SphincsAsm",
                     "SphincsAsmStatement", "SphincsAsmWitness"),
}
GLOB = re.compile(r"Statement(\.\w+)+(\.\+)?", re.ASCII)
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
CONFIG_FILE, MANIFEST_FILE = "lakefile.toml", "lake-manifest.json"
TOOLCHAIN = re.compile(r"leanprover/lean4:v\d+\.\d+\.\d+(-rc\d+)?")


def typed(value):
    """The value with each leaf paired with its type, so `0` is not `false` and `1.0` is not `1`."""
    if isinstance(value, dict):
        return {k: typed(v) for k, v in value.items()}
    if isinstance(value, list):
        return [typed(v) for v in value]
    return (type(value).__name__, value)


def statement_hits(doc: dict) -> list[str]:
    """What the statement's lakefile has beyond its one library of its own sources."""
    hits = []
    if "require" in doc:
        hits.append("the statement requires a package")
    hits += [f"the statement's key `{k}`" for k in sorted(set(doc) - STATEMENT_KEYS - {"require"})]
    libs = doc.get("lean_lib", [])
    if not isinstance(libs, list) or len(libs) != 1 or not isinstance(libs[0], dict):
        return hits + ["the statement has one library, `Statement`"]
    lib = libs[0]
    hits += [f"the statement's library key `{k}`" for k in sorted(set(lib) - STATEMENT_LIB_KEYS)]
    if lib.get("name") != "Statement" or lib.get("srcDir") != "..":
        hits.append("the statement's library is `Statement`, with `srcDir = \"..\"`")
    globs = lib.get("globs", [])
    if not isinstance(globs, list):
        globs = [globs]
    hits += [f"the statement's glob {g!r} is not a module of `Statement`" for g in globs
             if not (isinstance(g, str) and GLOB.fullmatch(g))]
    if doc.get("defaultTargets") != ["Statement"]:
        hits.append("the statement's `defaultTargets` is `[\"Statement\"]`")
    options = doc.get("leanOptions", {})
    if typed(options) != typed(STATEMENT_OPTIONS):
        hits.append(f"the statement's `leanOptions` are {options!r}, not {STATEMENT_OPTIONS!r}")
    return hits


def as_list(value) -> list:
    return value if isinstance(value, list) else [value]


def bare(name) -> str:
    """A package name as Lake reads it from a lakefile or a manifest, without `«»`."""
    return name[1:-1] if isinstance(name, str) and name.startswith("«") and name.endswith("»") else name


def module_hits(project: str, doc: dict) -> list[str]:
    """Each library's roots and globs under the project's own prefixes; no executable's root under
    `Statement` or another project's."""
    own = PREFIXES.get(project)
    if own is None:
        return [f"`{project}` is not a known project: list its module prefixes in `PREFIXES`"]
    others = {p for q, ps in PREFIXES.items() if q != project for p in ps} | {"Statement"}
    hits = []
    for lib in as_list(doc.get("lean_lib", [])):
        if not isinstance(lib, dict):
            hits.append(f"a library {lib!r} is not a table")
            continue
        for m in as_list(lib.get("roots", lib.get("name"))) + as_list(lib.get("globs", [])):
            name = re.sub(r"\.[+*]$", "", m) if isinstance(m, str) else m
            if not (isinstance(name, str) and MODULE.fullmatch(name) and name.split(".")[0] in own):
                hits.append(f"library `{lib.get('name')}`'s module {m!r} is not under {', '.join(own)}")
    for exe in as_list(doc.get("lean_exe", [])):
        root = exe.get("root", exe.get("name")) if isinstance(exe, dict) else exe
        if not (isinstance(root, str) and MODULE.fullmatch(root) and root.split(".")[0] not in others):
            hits.append(f"executable root {root!r} is not a module of its own")
    return hits


def pin_hits(r: dict) -> list[str]:
    """Why the requirement `r`, by neither `path` nor `source`, does not pin its source, if it does not."""
    rev = r.get("rev")
    if "git" not in r:
        return [f"it requires {r!r} by neither a `path` nor a `git` repository"]
    if not (isinstance(rev, str) and (COMMIT.fullmatch(rev) or RELEASE.fullmatch(rev))):
        return [f"`require` {r.get('name')!r} has `rev` {rev!r}, neither a 40-digit commit hash nor a release tag"]
    return []


def require_hits(project: str, doc: dict, siblings: dict[str, str]) -> list[str]:
    """Every requirement by path is a sibling project under its package's name; none by git takes a
    sibling's name, and each pins its commit."""
    hits = []
    names = {n for n in siblings.values() if isinstance(n, str)}
    for r in as_list(doc.get("require", [])):
        if not isinstance(r, dict):
            hits.append(f"a requirement {r!r} is not a table")
        elif {"path", "source", "copy"} & set(r):
            sib = r.get("path", "")[3:] if isinstance(r.get("path"), str) and r["path"].startswith("../") else None
            if set(r) != {"name", "path"} or sib not in siblings or sib == project or r["name"] != siblings[sib]:
                hits.append(f"it requires {r!r}, not exactly a sibling `{{ name = N, path = \"../P\" }}`")
        elif bare(r.get("name")) in names or str(r.get("name", "")).strip() in names:
            hits.append(f"it requires {r!r} under a sibling's name, not by path")
        else:
            hits += pin_hits(r)
    return hits


def package_hits(formal: str, project: str, doc: dict) -> list[str]:
    """The fetched lakefiles of the packages in `SCANNED_PACKAGES` that the project requires."""
    hits = []
    for r in as_list(doc.get("require", [])):
        if not (isinstance(r, dict) and r.get("name") in SCANNED_PACKAGES):
            continue
        pkg = os.path.join(formal, project, ".lake", "packages", r["name"])
        if os.path.exists(os.path.join(pkg, "lakefile.lean")):
            hits.append(f"{os.path.join(pkg, 'lakefile.lean')}: a scanned package's lakefile is TOML, not Lean")
        path = os.path.join(pkg, CONFIG_FILE)
        if not os.path.exists(path):
            continue
        with open(path, "rb") as f:
            try:
                pdoc = tomllib.load(f)
            except tomllib.TOMLDecodeError as e:
                hits.append(f"{path}: not TOML: {e}")
                continue
        found = []
        walk(pdoc, "", found)
        for q in as_list(pdoc.get("require", [])):
            found += pin_hits(q) if isinstance(q, dict) and not {"path", "source"} & set(q) else []
        hits += [f"{path}: {h}" for h in found]
    return hits


def proof_project_hits(project: str, doc: dict) -> list[str]:
    """A proof project builds against the statement in `../Statement` and declares no library `Statement`."""
    hits = []
    requires = as_list(doc.get("require", []))
    pinned = [r for r in requires if isinstance(r, dict) and r.get("name") == "statement"]
    exact = {"name": "statement", "path": "../Statement"}
    if project in PROOF_PROJECTS and not pinned:
        hits.append("it does not require `statement`")
    hits += [f"it requires `statement` as {r!r}, not {exact!r}" for r in pinned if r != exact]
    hits += [f"it requires {r!r} from `../Statement` under another name" for r in requires
             if isinstance(r, dict) and r.get("name") != "statement"
             and os.path.normpath(str(r.get("path", ""))) == "../Statement"]
    libs = as_list(doc.get("lean_lib", []))
    hits += ["it declares a library `Statement`" for lib in libs
             if isinstance(lib, dict) and lib.get("name") == "Statement"]
    return hits


def manifest_hits(formal: str, project: str, doc: dict, siblings: dict[str, str]) -> list[str]:
    """The manifest Lake materializes the project's dependencies from: every path entry a sibling project
    with its default files, the statement's in each proof project."""
    hits = []
    overrides = os.path.join(formal, project, ".lake", "package-overrides.json")
    if os.path.exists(overrides):
        hits.append(f"{overrides}: Lake takes its entries before the manifest's")
    path = os.path.join(formal, project, MANIFEST_FILE)
    if not os.path.exists(path):
        return hits + ([f"{path}: missing"] if doc.get("require") else [])
    try:
        with open(path, encoding="utf-8") as f:
            manifest = json.load(f)
    except (OSError, ValueError) as e:
        return hits + [f"{path}: not JSON: {e}"]
    if not isinstance(manifest, dict) or not isinstance(manifest.get("packages", []), list):
        return hits + [f"{path}: not a manifest"]
    if manifest.get("packagesDir", ".lake/packages") != ".lake/packages":
        hits.append(f"{path}: `packagesDir` is {manifest['packagesDir']!r}, not \".lake/packages\"")
    by_name = {}
    names = {n for n in siblings.values() if isinstance(n, str)}
    for e in manifest.get("packages", []):
        if not isinstance(e, dict):
            hits.append(f"{path}: an entry {e!r} is not an object")
            continue
        name = bare(e.get("name"))
        if name in by_name:
            hits.append(f"{path}: `{name}` is listed twice")
        by_name[name] = e
        if e.get("type") == "path":
            d = e.get("dir")
            sib = d[3:] if isinstance(d, str) and d.startswith("../") else None
            if sib not in siblings or sib == project or name != siblings[sib]:
                hits.append(f"{path}: the entry `{e.get('name')}` at {d!r} is not a sibling project under its name")
            if e.get("configFile") != CONFIG_FILE or e.get("manifestFile") != MANIFEST_FILE or e.get("copy", False):
                hits.append(f"{path}: the entry `{e.get('name')}` reads {e.get('configFile')!r} and "
                            f"{e.get('manifestFile')!r}{' copied' if e.get('copy') else ''}, not "
                            f"{CONFIG_FILE!r} and {MANIFEST_FILE!r} in place")
        elif name in names or str(e.get("name", "")).strip() in names:
            hits.append(f"{path}: the entry `{e.get('name')}` takes a sibling's name, not by path")
    if project in PROOF_PROJECTS:
        e = by_name.get("statement")
        if e is None or e.get("type") != "path" or e.get("dir") != "../Statement":
            hits.append(f"{path}: no entry `statement` at \"../Statement\"")
    return hits + [f"{path}: {h}" for h in git_entry_hits(doc, by_name)]


def git_entry_hits(doc: dict, by_name: dict) -> list[str]:
    """Each `git` requirement of the lakefile has the manifest entry that Lake checks out, with the
    lakefile's `url`, `scope`, `subDir` and revision."""
    hits = []
    for r in as_list(doc.get("require", [])):
        if not isinstance(r, dict) or "git" not in r or {"path", "source", "copy"} & set(r):
            continue
        name, rev, g = bare(r.get("name")), r.get("rev"), r["git"]
        # Lake reads `git = { url, subDir }` or `git = URL` with `subDir` beside it, and `rev` beside `git`.
        url, sub = (g.get("url"), g.get("subDir")) if isinstance(g, dict) else (g, r.get("subDir"))
        if isinstance(g, dict) and "rev" in g:
            hits.append(f"`require` {name!r} has a `rev` in its `git` table, which Lake does not read")
        e = by_name.get(name) if isinstance(name, str) else None
        if e is None or e.get("type") != "git":
            hits.append(f"`require` {name!r} (`rev` {rev!r} in {CONFIG_FILE}) has no `git` entry in the manifest")
            continue
        for key, want, absent in (("url", url, None), ("scope", r.get("scope", ""), ""), ("subDir", sub, None)):
            if e.get(key, absent) != want:
                hits.append(f"`require` {name!r} has `{key}` {want!r} in {CONFIG_FILE}, but the manifest entry "
                            f"has {e.get(key, absent)!r}")
        keys = ("rev", "inputRev") if isinstance(rev, str) and COMMIT.fullmatch(rev) else ("inputRev",)
        if any(e.get(key) != rev for key in keys):
            hits.append(f"`require` {name!r} has `rev` {rev!r} in {CONFIG_FILE}, but the manifest entry has "
                        f"`inputRev` {e.get('inputRev')!r} and `rev` {e.get('rev')!r}, which Lake builds")
    return hits


def lakefile_hits(formal: str) -> list[str]:
    """A Lean lakefile anywhere but the root, and a TOML one deeper than a project's."""
    hits = []
    for root, dirs, files in os.walk(formal):
        dirs[:] = sorted(d for d in dirs if d != ".lake")
        depth = os.path.relpath(root, formal).count(os.sep) + 1 if root != formal else 0
        for name in sorted(files):
            path = os.path.join(root, name)
            if name == "lakefile.lean" and depth > 0:
                hits.append(f"{path}: a project's lakefile is TOML, not Lean")
            elif name == CONFIG_FILE and depth != 1:
                hits.append(f"{path}: a lakefile outside `FORMAL_DIR/<project>/`")
    return hits


def toolchain_hits(formal: str) -> list[str]:
    """Every project's `lean-toolchain` is the root's, an official release."""
    paths = [os.path.join(formal, "lean-toolchain")]
    projects = sorted(os.path.dirname(p) for p in glob.glob(os.path.join(formal, "*", "lakefile.toml")))
    paths += [os.path.join(p, "lean-toolchain") for p in projects]
    hits, first = [], None
    for path in paths:
        if not os.path.isfile(path):
            if path != paths[0]:
                hits.append(f"{path}: missing")
            continue
        with open(path, encoding="utf-8") as f:
            text = f.read().strip()
        if not TOOLCHAIN.fullmatch(text):
            hits.append(f"{path}: {text!r} is not an official `leanprover/lean4:vX` release")
        elif first is None:
            first = text
        elif text != first:
            hits.append(f"{path}: {text!r} differs from {first!r}")
    return hits


def scan(formal: str) -> list[str]:
    hits = []
    root = os.path.join(formal, "lakefile.lean")
    if os.path.exists(root):
        with open(root, encoding="utf-8") as f:
            for k, line in enumerate(f, 1):
                if TEXT.search(line):
                    hits.append(f"{root}:{k}: {line.strip()}")
    hits += lakefile_hits(formal)
    docs = {}
    for path in sorted(glob.glob(os.path.join(formal, "*", CONFIG_FILE))):
        with open(path, "rb") as f:
            try:
                docs[os.path.basename(os.path.dirname(path))] = tomllib.load(f)
            except tomllib.TOMLDecodeError as e:
                hits.append(f"{path}: not TOML: {e}")
    siblings = {p: d.get("name") for p, d in docs.items()}
    for project, doc in docs.items():
        path = os.path.join(formal, project, CONFIG_FILE)
        found = []
        walk(doc, "", found)
        hits += [f"{path}: {h}" for h in found]
        if project == "Statement":
            hits += [f"{path}: {h}" for h in statement_hits(doc)]
        else:
            hits += [f"{path}: {h}" for h in proof_project_hits(project, doc) + module_hits(project, doc)]
        hits += [f"{path}: {h}" for h in require_hits(project, doc, siblings)]
        hits += package_hits(formal, project, doc)
        hits += manifest_hits(formal, project, doc, siblings)
    if os.path.exists(os.path.join(formal, "Statement.lean")):
        hits.append(f"{os.path.join(formal, 'Statement.lean')}: the statement's library builds it as `Statement`")
    hits += toolchain_hits(formal)
    manifest = os.path.join(formal, "Statement", "lake-manifest.json")
    if os.path.exists(manifest):
        with open(manifest, encoding="utf-8") as f:
            if json.load(f).get("packages"):
                hits.append(f"{manifest}: the statement has a package")
    return hits


def main(args: list[str]) -> int:
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    hits = scan(args[0])
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} forbidden item(s) in the lakefiles", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
