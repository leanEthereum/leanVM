#!/usr/bin/env python3
"""Forbid options that skip the kernel, or load code into `lean`, in the projects' lakefiles, any requirement
of the statement's, and any way the proofs could build against another statement than `leanvm/`'s.

  python3 -I tools/lakefile-scan.py FORMAL_DIR

The projects are the Lake packages of `PREFIXES` that have a `lakefile.toml`, each a directory under
`FORMAL_DIR`: the statement `leanvm` (`Security` and `Spec`), `leanvm/Theory`, the proof projects
`leanvm/Proofs/*` and the applications `apps/*`. Fails, listing each hit, on:

* a Lean lakefile (`lakefile.lean`) anywhere under `FORMAL_DIR` but the root's, outside `.lake`
  directories: Lake reads it before a `lakefile.toml`, and Lean code can spell an option from pieces that
  no search of its text finds. The projects' lakefiles are TOML, each in a project's directory; a
  `lakefile.toml` in any other directory is a hit too.
* in a project's `lakefile.toml`, read as TOML (escapes decoded, dotted keys split), any `debug` option
  (`debug.skipKernelTC` and the others): a key `debug`, a key or a string that contains `debug.` or
  `skipKernelTC` (`[leanOptions]`, a library's `leanOptions`, `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]`);
  and any key `moreLeanArgs`, `weakLeanArgs`, `moreServerArgs`, `moreServerOptions`, `plugins` or `dynlibs`,
  which pass arguments to `lean` or its server or load native code into it, or `packagesDir` (compared
  without case, `-` or `_`), but the one `PACKAGES_DIRS` names: `executable` builds from the guest's
  packages.
* in the statement's `leanvm/lakefile.toml`, any key but `name`, `version`, `defaultTargets`, `leanOptions`
  and the two `lean_lib`s `Security` and `Spec` (`name`, `globs`): no `require` in any spelling TOML
  accepts, no other library, `srcDir`, roots, arguments, plugins or native libraries; `leanOptions` other
  than `STATEMENT_OPTIONS`, which fix how the statement elaborates, compared with their types
  (`autoImplicit = 0` fails) and as nested tables (a quoted key `"pp.unicode.fun"` fails); a
  `defaultTargets` other than `["Security", "Spec"]`; a glob that is not its library's name followed by one
  or more names, or by `.+` (a bare `Security` builds `leanvm/Security.lean`; no `«»`, no `..`); a file
  `leanvm/Security.lean` or `leanvm/Spec.lean`; and in its `lake-manifest.json`, a package.
* in every other project's `lakefile.toml`, a library root or glob (a library's name, without `roots`) or
  an executable's root outside the project's own module prefixes (`PREFIXES`), which shadows a module of
  the statement or of another project; in every project but the statement and `apps/elf`
  (`PROOF_PROJECTS`), a `leanvm` requirement other than exactly `{ name = "leanvm", path = P }`, `P` the
  statement's directory from the project's (`"../.."` from `leanvm/Proofs/zkvm`, `".."` from
  `leanvm/Theory`), or none; and in every project, a requirement by `path`, `source` or `copy` other than
  exactly `{ name = N, path = P }`, `P` another project's directory from the project's, as `os.path.relpath`
  writes it, and `N` its package's name, or a `git` requirement under a project's name; a requirement by
  neither `path` nor `git` (Reservoir's), or a `git` one whose `rev` is not a 40-digit commit hash or a
  release tag (`v4.36.0`, `v4.36.0-rc1`): any other `rev` is a branch, which moves.
* the lakefile of the checkout of each package in `SCANNED_PACKAGES` that a project requires
  (`<project>/.lake/packages/<name>/`), when Lake has fetched it, by the rules of a project's
  `lakefile.toml` above (a Lean one is a hit): the proofs import its modules, so its options reach the
  kernel's input.
* in a project's `lake-manifest.json`, which is what Lake materializes path dependencies from (it does not
  check an entry's `dir` against the lakefile's `path`, and it reads the entry's `configFile`): a
  `packagesDir` other than `.lake/packages`, or the one `PACKAGES_DIRS` names; a package listed twice; a
  `path` entry that is not another project's directory from the project's under its package's name, with
  `configFile = "lakefile.toml"`, `manifestFile = "lake-manifest.json"` and no `copy`; a `git` entry under a
  project's name; in the projects of `PROOF_PROJECTS`, no `leanvm` entry at the statement's directory. And a
  `.lake/package-overrides.json` in a project, whose entries Lake prefers to the manifest's.
* a `lean-toolchain` (`FORMAL_DIR` and each project's) that is not an official `leanprover/lean4:vX`
  release, or differs from the first one, or a project without one.

The root `FORMAL_DIR/lakefile.lean`, which builds no Lean but runs `check-all.sh`, is searched as text. The
CI (`.github/workflows/lean.yml`) and `check-all.sh` both run it.
"""
import json
import os
import re
import sys
import tomllib

TEXT = re.compile(r"skipKernelTC|debug\.")
# Keys that pass arguments to `lean` or its server or load native code into it, or move the fetched packages,
# by `normal`.
KEYS = {"debug", "moreleanargs", "weakleanargs", "moreserverargs", "moreserveroptions", "plugins", "dynlibs",
        "packagesdir"}
COMMIT = re.compile(r"[0-9a-f]{40}")
RELEASE = re.compile(r"v\d+\.\d+\.\d+(?:-rc\d+)?")
# Packages, by their `require` name, whose fetched lakefiles are scanned too.
SCANNED_PACKAGES = {"Kraken"}
# The statement: `Security` and `Spec`, on Lean's core alone.
STATEMENT = "leanvm"
STATEMENT_LIBS = ("Security", "Spec")
# Each project's own module prefixes: its libraries' roots and globs stay under them (a library's name is a root
# too, for Lake, even beside `globs`: `CostProofs`).
PREFIXES = {
    "leanvm": STATEMENT_LIBS,
    "leanvm/Theory": ("Theory",),
    "leanvm/Proofs/common": ("Common",),
    "leanvm/Proofs/cost": ("Cost", "CostProofs", "CostTests"),
    "leanvm/Proofs/iop": ("Iop", "IopProofs", "IopTests"),
    "leanvm/Proofs/pcs": ("Pcs", "PcsProofs", "PcsTests"),
    "leanvm/Proofs/isa": ("Isa", "IsaProofs", "IsaTests"),
    "leanvm/Proofs/snark": ("Snark", "SnarkProofs", "SnarkTests"),
    "leanvm/Proofs/zkvm": ("Zkvm", "ZkvmProofs", "ZkvmTests"),
    "leanvm/Proofs/executable": ("Executable", "ExecutableProofs", "ExecutableTests"),
    "apps/hash_signatures": ("HashSignatures", "HashSignaturesStatement"),
    "apps/aggregation": ("Guest", "GuestStatement", "GuestProofs", "GuestTests"),
    "apps/lean_xmss": ("LeanXmss", "LeanXmssStatement", "XmssSecurity"),
    "apps/lean_sphincs": ("Sphincs", "SphincsStatement", "LeanSphincs"),
    "apps/lean_da": ("PqDas", "LeanDa", "DaStatement"),
    "apps/elf": ("Elf", "RustcIngest"),
    "apps/lean_sig_asm": ("Native", "NativeRustc", "NativeRustcArm", "NativeRustcX64", "SphincsAsm",
                          "SphincsAsmStatement", "SphincsAsmWitness"),
}
# The projects that build against the statement: all but the statement and the ELF package.
PROOF_PROJECTS = tuple(p for p in PREFIXES if p not in (STATEMENT, "apps/elf"))
# A project that builds from another project's packages, and the only `packagesDir` it may name: `executable`
# builds beside the guest's workspace, from its packages and their builds.
PACKAGES_DIRS = {"leanvm/Proofs/executable": "../../../apps/aggregation/.lake/packages"}
STATEMENT_KEYS = {"name", "version", "defaultTargets", "leanOptions", "lean_lib"}
STATEMENT_LIB_KEYS = {"name", "globs"}
STATEMENT_OPTIONS = {"warningAsError": True, "autoImplicit": False, "relaxedAutoImplicit": False,
                     "pp": {"unicode": {"fun": True}}}
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
CONFIG_FILE, MANIFEST_FILE = "lakefile.toml", "lake-manifest.json"
TOOLCHAIN = re.compile(r"leanprover/lean4:v\d+\.\d+\.\d+(-rc\d+)?")


def normal(key: str) -> str:
    return key.replace("-", "").replace("_", "").lower()


def forbidden(s: str, key: bool) -> bool:
    return bool(TEXT.search(s)) or (key and normal(s) in KEYS)


def walk(value, path: str, hits: list[str], packages_dir: str | None = None) -> None:
    """The forbidden keys and strings of `value`; `packages_dir`, the top-level `packagesDir` allowed, if any."""
    if isinstance(value, dict):
        for k, v in value.items():
            here = f"{path}.{k}" if path else k
            allowed = not path and k == "packagesDir" and packages_dir is not None and v == packages_dir
            if forbidden(k, key=True) and not allowed:
                hits.append(f"key `{here}`")
            walk(v, here, hits)
    elif isinstance(value, list):
        for i, v in enumerate(value):
            walk(v, f"{path}[{i}]", hits)
    elif isinstance(value, str) and forbidden(value, key=False):
        hits.append(f"`{path}` = {value!r}")


def typed(value):
    """The value with each leaf paired with its type, so `0` is not `false` and `1.0` is not `1`."""
    if isinstance(value, dict):
        return {k: typed(v) for k, v in value.items()}
    if isinstance(value, list):
        return [typed(v) for v in value]
    return (type(value).__name__, value)


def statement_hits(doc: dict) -> list[str]:
    """What the statement's lakefile has beyond its two libraries of its own sources."""
    hits = []
    if "require" in doc:
        hits.append("the statement requires a package")
    hits += [f"the statement's key `{k}`" for k in sorted(set(doc) - STATEMENT_KEYS - {"require"})]
    libs = doc.get("lean_lib", [])
    if not isinstance(libs, list) or not all(isinstance(lib, dict) for lib in libs) \
            or sorted(lib.get("name") for lib in libs) != sorted(STATEMENT_LIBS):
        return hits + [f"the statement's libraries are {', '.join(f'`{n}`' for n in STATEMENT_LIBS)}"]
    for lib in libs:
        name = lib["name"]
        hits += [f"the statement's library `{name}`'s key `{k}`" for k in sorted(set(lib) - STATEMENT_LIB_KEYS)]
        globs = lib.get("globs", [])
        if not isinstance(globs, list):
            globs = [globs]
        if not globs:
            hits.append(f"the statement's library `{name}` has no glob")
        glob = re.compile(re.escape(name) + r"(?:(\.\w+)+|\.\+|(\.\w+)+\.\+)", re.ASCII)
        hits += [f"the statement's glob {g!r} is not a module of `{name}`" for g in globs
                 if not (isinstance(g, str) and glob.fullmatch(g))]
    if doc.get("defaultTargets") != list(STATEMENT_LIBS):
        hits.append(f"the statement's `defaultTargets` is {list(STATEMENT_LIBS)!r}")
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
    another project's."""
    own = PREFIXES[project]
    others = {p for q, ps in PREFIXES.items() if q != project for p in ps}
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


def target(project: str, path) -> str | None:
    """The project at `path` from `project`'s directory, if `path` is written as `os.path.relpath` writes
    a project's directory."""
    if not isinstance(path, str):
        return None
    found = os.path.normpath(os.path.join(project, path)).replace(os.sep, "/")
    return found if found in PREFIXES and os.path.relpath(found, project).replace(os.sep, "/") == path else None


def require_hits(project: str, doc: dict, names: dict[str, str]) -> list[str]:
    """Every requirement by path is another project under its package's name; none by git takes a
    project's name, and each pins its commit."""
    hits = []
    taken = {n for n in names.values() if isinstance(n, str)}
    for r in as_list(doc.get("require", [])):
        if not isinstance(r, dict):
            hits.append(f"a requirement {r!r} is not a table")
        elif {"path", "source", "copy"} & set(r):
            q = target(project, r.get("path"))
            if set(r) != {"name", "path"} or q not in names or q == project or r["name"] != names[q]:
                hits.append(f"it requires {r!r}, not exactly another project `{{ name = N, path = P }}`")
        elif bare(r.get("name")) in taken or str(r.get("name", "")).strip() in taken:
            hits.append(f"it requires {r!r} under a project's name, not by path")
        else:
            hits += pin_hits(r)
    return hits


def package_hits(formal: str, project: str, doc: dict) -> list[str]:
    """The fetched lakefiles of the packages in `SCANNED_PACKAGES` that the project requires."""
    hits = []
    packages = os.path.join(formal, project, PACKAGES_DIRS.get(project, ".lake/packages"))
    for r in as_list(doc.get("require", [])):
        if not (isinstance(r, dict) and r.get("name") in SCANNED_PACKAGES):
            continue
        pkg = os.path.join(packages, r["name"])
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


def statement_dir(project: str) -> str:
    return os.path.relpath(STATEMENT, project).replace(os.sep, "/")


def proof_project_hits(project: str, doc: dict) -> list[str]:
    """A proof project builds against the statement in `leanvm/` and declares none of its libraries."""
    hits = []
    requires = as_list(doc.get("require", []))
    pinned = [r for r in requires if isinstance(r, dict) and r.get("name") == STATEMENT]
    exact = {"name": STATEMENT, "path": statement_dir(project)}
    if project in PROOF_PROJECTS and not pinned:
        hits.append(f"it does not require `{STATEMENT}`")
    hits += [f"it requires `{STATEMENT}` as {r!r}, not {exact!r}" for r in pinned if r != exact]
    hits += [f"it requires {r!r} from `{STATEMENT}/` under another name" for r in requires
             if isinstance(r, dict) and r.get("name") != STATEMENT and isinstance(r.get("path"), str)
             and os.path.normpath(os.path.join(project, r["path"])) == STATEMENT]
    libs = as_list(doc.get("lean_lib", []))
    hits += [f"it declares a library `{lib['name']}`, the statement's" for lib in libs
             if isinstance(lib, dict) and lib.get("name") in STATEMENT_LIBS]
    return hits


def manifest_hits(formal: str, project: str, doc: dict, names: dict[str, str]) -> list[str]:
    """The manifest Lake materializes the project's dependencies from: every path entry another project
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
    packages_dir = PACKAGES_DIRS.get(project, ".lake/packages")
    if manifest.get("packagesDir", ".lake/packages") != packages_dir:
        hits.append(f"{path}: `packagesDir` is {manifest['packagesDir']!r}, not {packages_dir!r}")
    by_name = {}
    taken = {n for n in names.values() if isinstance(n, str)}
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
            q = target(project, d)
            if q not in names or q == project or name != bare(names[q]):
                hits.append(f"{path}: the entry `{e.get('name')}` at {d!r} is not another project under its name")
            if e.get("configFile") != CONFIG_FILE or e.get("manifestFile") != MANIFEST_FILE or e.get("copy", False):
                hits.append(f"{path}: the entry `{e.get('name')}` reads {e.get('configFile')!r} and "
                            f"{e.get('manifestFile')!r}{' copied' if e.get('copy') else ''}, not "
                            f"{CONFIG_FILE!r} and {MANIFEST_FILE!r} in place")
        elif name in taken or str(e.get("name", "")).strip() in taken:
            hits.append(f"{path}: the entry `{e.get('name')}` takes a project's name, not by path")
    if project in PROOF_PROJECTS:
        e = by_name.get(STATEMENT)
        if e is None or e.get("type") != "path" or e.get("dir") != statement_dir(project):
            hits.append(f"{path}: no entry `{STATEMENT}` at {statement_dir(project)!r}")
    if project == STATEMENT and manifest.get("packages"):
        hits.append(f"{path}: the statement has a package")
    return hits


def lakefile_hits(formal: str) -> list[str]:
    """A Lean lakefile anywhere but the root, and a TOML one outside the projects' directories."""
    hits = []
    for root, dirs, files in os.walk(formal):
        dirs[:] = sorted(d for d in dirs if d != ".lake")
        rel = os.path.relpath(root, formal).replace(os.sep, "/")
        for name in sorted(files):
            path = os.path.join(root, name)
            if name == "lakefile.lean" and rel != ".":
                hits.append(f"{path}: a project's lakefile is TOML, not Lean")
            elif name == CONFIG_FILE and rel not in PREFIXES:
                hits.append(f"{path}: a lakefile outside the projects' directories (`PREFIXES`)")
    return hits


def toolchain_hits(formal: str, projects: list[str]) -> list[str]:
    """Every project's `lean-toolchain` is the root's, an official release."""
    paths = [os.path.join(formal, "lean-toolchain")] + [os.path.join(formal, p, "lean-toolchain") for p in projects]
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
    projects = [p for p in PREFIXES if os.path.exists(os.path.join(formal, p, CONFIG_FILE))]
    for project in projects:
        path = os.path.join(formal, project, CONFIG_FILE)
        with open(path, "rb") as f:
            try:
                docs[project] = tomllib.load(f)
            except tomllib.TOMLDecodeError as e:
                hits.append(f"{path}: not TOML: {e}")
    names = {p: bare(d.get("name")) for p, d in docs.items()}
    for project, doc in docs.items():
        path = os.path.join(formal, project, CONFIG_FILE)
        found = []
        walk(doc, "", found, PACKAGES_DIRS.get(project))
        hits += [f"{path}: {h}" for h in found]
        if project == STATEMENT:
            hits += [f"{path}: {h}" for h in statement_hits(doc)]
        else:
            hits += [f"{path}: {h}" for h in proof_project_hits(project, doc) + module_hits(project, doc)]
        hits += [f"{path}: {h}" for h in require_hits(project, doc, names)]
        hits += package_hits(formal, project, doc)
        hits += manifest_hits(formal, project, doc, names)
    for lib in STATEMENT_LIBS:
        stray = os.path.join(formal, STATEMENT, f"{lib}.lean")
        if os.path.exists(stray):
            hits.append(f"{stray}: a module `{lib}` beside the statement's library `{lib}`")
    hits += toolchain_hits(formal, projects)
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
