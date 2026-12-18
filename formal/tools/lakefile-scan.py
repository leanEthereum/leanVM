#!/usr/bin/env python3
"""Forbid options that skip the kernel in the projects' lakefiles, any requirement of the statement's projects
but their own, and any way the proofs could build against another statement than `Spec/`'s, `Security/`'s
and `Bridge/`'s.

  python3 -I tools/lakefile-scan.py FORMAL_DIR

A project is a directory with a `lakefile.toml`, `FORMAL_DIR/<P>` (`Spec`, `Security`, `Bridge`) or
`FORMAL_DIR/<G>/<P>` for a folder `G` of `GROUPS` (`Proofs`), named below by its path from `FORMAL_DIR`
(`Proofs/lean_vm`). A project's modules are its `.lean` files, named from `FORMAL_DIR` in `Spec`, `Security`
and `Bridge` (`srcDir = ".."`, so `Bridge/Elf/Infix.lean` is `Bridge.Elf.Infix`) and from the project's
directory elsewhere. Fails, listing each hit, on:

* a Lean lakefile (`lakefile.lean`) anywhere under `FORMAL_DIR` but the root's, outside `.lake`
  directories: Lake reads it before a `lakefile.toml`, and Lean code can spell an option from pieces that
  no search of its text finds. A `lakefile.toml` anywhere but a project's is a hit too
  (`FORMAL_DIR/Proofs/lakefile.toml`, one deeper than a project's).
* in a project's `lakefile.toml`, read as TOML (escapes decoded, dotted keys split), any `debug` option
  (`debug.skipKernelTC` and the others): a key `debug`, a key or a string that contains `debug.` or
  `skipKernelTC` (`[leanOptions]`, a library's `leanOptions`, `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]`);
  and any key `moreLeanArgs`, `weakLeanArgs`, `moreServerOptions`, `plugins` or `dynlibs`, which pass
  arguments to `lean` or load native code into it, or `packagesDir` (compared without case, `-` or `_`).
* in the lakefile of a project of `BASE_PACKAGES` (`Spec`, `Security`, `Bridge`, `Proofs/fast`), a
  requirement, in any spelling TOML accepts, beyond the statement's projects that `REQUIRES` names (none
  for `Spec`, `spec` for the others) and the git packages that `BASE_PACKAGES` names (`Kraken` and
  `mathlib` for `Bridge`); and in its `lake-manifest.json`, a package beyond those, but what they bring
  (`inherited`).
* in `Spec`'s and `Security`'s lakefiles (`SINGLE`), any key but `name`, `version`, `defaultTargets`,
  `leanOptions`, `require` and one `lean_lib` (named as the project, `srcDir = ".."`, `globs`): no other
  library, roots, arguments, plugins or native libraries; `leanOptions` other than `BASE_OPTIONS`, which
  fix how the statement elaborates, compared with their types (`autoImplicit = 0` fails) and as nested
  tables (a quoted key `"pp.unicode.fun"` fails); a `defaultTargets` other than the library alone; a glob
  that is not the library's name followed by one or more names and an optional `.+` (`srcDir = ".."`
  makes a sibling directory's module buildable, and a bare `Spec` builds `FORMAL_DIR/Spec.lean`; no `«»`,
  no `..`); and a file `FORMAL_DIR/Spec.lean`, `FORMAL_DIR/Security.lean` or `FORMAL_DIR/Bridge.lean`.
* in `Bridge`'s lakefile, any key but `name`, `version`, `defaultTargets`, `leanOptions`, `require`,
  `input_file` and `lean_lib`, and in a library any key but `name`, `srcDir`, `roots`, `globs` and `needs`
  (no executable, arguments or native libraries); a library without `srcDir = ".."`, or with a root that
  is not `Bridge` followed by one or more names, or a glob that is not one followed by an optional `.+` or
  `.*`; a default target that is none of its libraries.
* in every project, a requirement of `spec`, `security` or `bridge` other than exactly
  `{ name = "spec", path = "<path to Spec>" }` (`../../Spec` from a proof project, `../Spec` from
  `Security`) and likewise the others, each required where its project's row of `REQUIRES` names it and
  nowhere else (`Proofs/lean_sig_asm` requires `spec` and `bridge`, `Proofs/fast` `spec` alone,
  `Proofs/elf` `bridge` alone).
* in every project, a library root, glob (a library's name, without `roots`) or executable root that
  matches a module of another project, as Lake matches them (a root `X` matches `X` and every `X.Y`, a
  glob `X.+` every `X.Y`, `X.*` both, `X` only `X`): Lake gives a module to the first package with a
  library that matches it, the root first, so it would build another project's module from this one's
  sources. And in every proof project, a library named `Spec`, `Security` or `Bridge`, a library root or
  glob outside the project's own module prefixes (`PREFIXES`), or an executable root under `Spec`,
  `Security`, `Bridge` or another proof project's prefixes.
* in every project, a requirement by `path`, `source` or `copy` other than exactly `{ name = N, path = P }`,
  `P` another project's path from this one's directory (`../common`, `../../Spec`) and `N` its package's
  name, or a `git` requirement under a project's package name; a requirement by neither `path` nor `git`
  (Reservoir's), or a `git` one whose `rev` is not a 40-digit commit hash or a release tag (`v4.36.0`,
  `v4.36.0-rc1`): any other `rev` is a branch, which moves.
* the lakefile of the checkout of each package in `SCANNED_PACKAGES` that a project requires
  (`<project>/.lake/packages/<name>/`), when Lake has fetched it, by the rules of a project's
  `lakefile.toml` above (a Lean one is a hit): the proofs import its modules, so its options reach the
  kernel's input.
* in a project's `lake-manifest.json`, which is what Lake materializes path dependencies from (it does not
  check an entry's `dir` against the lakefile's `path`, and it reads the entry's `configFile`): a
  `packagesDir` other than `.lake/packages`; a package listed twice; a `path` entry that is not another
  project at its path from this one's directory under its package's name, with
  `configFile = "lakefile.toml"`, `manifestFile = "lake-manifest.json"` and no `copy`; a `git` entry under
  a project's package name; no `path` entry `spec`, `security` or `bridge` at its path where `REQUIRES`
  names it, or one where it does not that is not `inherited`. And a `.lake/package-overrides.json` in a
  project, whose entries Lake prefers to the manifest's.
* for each `git` requirement of a project's `lakefile.toml` (`git = URL` or `git = { url = URL }`), no
  `git` entry of its name in the manifest, or one with another `url`, `scope` or `subDir`, or a revision
  that differs from the lakefile's `rev`; and a `rev` inside a `git` table, which Lake does not read.
  Lake checks out the entry's `rev` from the entry's `subDir`, and only warns when the lakefile's `rev`
  or `url` differs from the entry's `inputRev` or `url`, so a lakefile can name one commit while Lake
  builds another. A commit hash must be both the entry's `rev`
  and its `inputRev`, as `lake update` writes them. A release tag must be its `inputRev` (its `rev` is
  the commit the tag named when `lake update` ran).
* a `lean-toolchain` (`FORMAL_DIR`'s and each project's) that is not an official `leanprover/lean4:vX`
  release, or differs from the first one, or a project without one.

The root `FORMAL_DIR/lakefile.lean`, which builds no Lean but runs `check-all.sh`, is searched as text. The
CI (`.github/workflows/lean.yml`) and `check-all.sh` both run it.
"""
import glob
import json
import os
import posixpath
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


# The folders whose subdirectories are projects; none is a project itself.
GROUPS = ("Proofs",)
# The statement's projects, by package name: what an implementation computes, what is proved of it, and the
# machine code's statements with what they read.
BASES = {"Spec": "spec", "Security": "security", "Bridge": "bridge"}
# The projects that require nothing but the statement's projects that `REQUIRES` names and these git packages:
# the statement's, and `Proofs/fast`, which the machine-code proofs build on beside `Bridge`.
BASE_PACKAGES = {"Spec": (), "Security": (), "Bridge": ("Kraken", "mathlib"), "Proofs/fast": ()}
# The projects of `BASES` that are one library of their own name, whose modules are named from `FORMAL_DIR`.
SINGLE = ("Spec", "Security")
SINGLE_KEYS = {"name", "version", "defaultTargets", "leanOptions", "require", "lean_lib"}
SINGLE_LIB_KEYS = {"name", "srcDir", "globs"}
BASE_OPTIONS = {"warningAsError": True, "autoImplicit": False, "relaxedAutoImplicit": False,
                "pp": {"unicode": {"fun": True}}}
BRIDGE_KEYS = {"name", "version", "defaultTargets", "leanOptions", "require", "input_file", "lean_lib"}
BRIDGE_LIB_KEYS = {"name", "srcDir", "roots", "globs", "needs"}
BRIDGE_ROOT = re.compile(r"Bridge(\.\w+)+", re.ASCII)
BRIDGE_GLOB = re.compile(r"Bridge(\.\w+)+(\.[+*])?", re.ASCII)
# The statement's projects each project requires; it requires no other of them.
REQUIRES = {
    "Spec": (),
    "Security": ("Spec",),
    "Bridge": ("Spec",),
    "Proofs/fast": ("Spec",),
    "Proofs/common": ("Spec", "Security"),
    "Proofs/lean_vm": ("Spec", "Security"),
    "Proofs/lean_sig_asm": ("Spec", "Bridge"),
    "Proofs/elf": ("Bridge",),
    "Proofs/field_asm": ("Spec", "Bridge"),
}
# Each proof project's own module prefixes: its libraries' roots and globs stay under them.
PREFIXES = {
    "Proofs/fast": ("Fast",),
    "Proofs/common": ("Common",),
    "Proofs/lean_vm": ("LeanVM", "LeanVMTests"),
    "Proofs/elf": ("Elf", "RustcIngest"),
    "Proofs/lean_sig_asm": ("Native", "NativeRustc", "NativeRustcArm", "NativeRustcX64", "SphincsAsm",
                            "SphincsAsmWitness", "XmssAsm", "XmssAsmWitness"),
    "Proofs/field_asm": ("FieldAsm",),
}
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
CONFIG_FILE, MANIFEST_FILE = "lakefile.toml", "lake-manifest.json"
TOOLCHAIN = re.compile(r"leanprover/lean4:v\d+\.\d+\.\d+(-rc\d+)?")


def is_project(rel: list[str]) -> bool:
    """Whether the directory at path `rel` from `FORMAL_DIR`, as a list of names, may hold a project."""
    return (len(rel) == 1 and rel[0] not in GROUPS) or (len(rel) == 2 and rel[0] in GROUPS)


def projects(formal: str) -> list[str]:
    """Each project's path from `FORMAL_DIR`, `<P>` or `<G>/<P>`, with a `lakefile.toml`."""
    found = glob.glob(os.path.join(formal, "*", CONFIG_FILE))
    found += [p for g in GROUPS for p in glob.glob(os.path.join(formal, g, "*", CONFIG_FILE))]
    keys = (os.path.relpath(os.path.dirname(p), formal).replace(os.sep, "/") for p in found)
    return sorted(k for k in keys if is_project(k.split("/")))


def modules(formal: str, project: str) -> set[str]:
    """The project's modules: its `.lean` files outside `.lake`, named from `FORMAL_DIR` in `BASES`."""
    top = os.path.join(formal, project)
    named_from = formal if project in BASES else top
    found = set()
    for root, dirs, files in os.walk(top):
        dirs[:] = [d for d in dirs if d != ".lake"]
        for name in files:
            if name.endswith(".lean") and name != "lakefile.lean":
                rel = os.path.relpath(os.path.join(root, name[:-5]), named_from)
                found.add(rel.replace(os.sep, "."))
    return found


def typed(value):
    """The value with each leaf paired with its type, so `0` is not `false` and `1.0` is not `1`."""
    if isinstance(value, dict):
        return {k: typed(v) for k, v in value.items()}
    if isinstance(value, list):
        return [typed(v) for v in value]
    return (type(value).__name__, value)


def as_list(value) -> list:
    return value if isinstance(value, list) else [value]


def bare(name) -> str:
    """A package name as Lake reads it from a lakefile or a manifest, without `«»`."""
    return name[1:-1] if isinstance(name, str) and name.startswith("«") and name.endswith("»") else name


def resolve(project: str, path, packages: dict[str, str]) -> str | None:
    """The other project that `path`, written from `project`'s directory, names exactly, if any."""
    if not isinstance(path, str):
        return None
    target = posixpath.normpath(posixpath.join(project, path))
    if target == project or target not in packages or path != posixpath.relpath(target, project):
        return None
    return target


def base_require_hits(project: str, doc: dict) -> list[str]:
    """A requirement of a project of `BASE_PACKAGES` beyond its statement projects and its git packages."""
    wanted = {BASES[b] for b in REQUIRES[project]}
    allowed = BASE_PACKAGES[project]
    return [f"`{project}` requires {r!r}, beyond {sorted(wanted)} and the git packages {list(allowed)}"
            for r in as_list(doc.get("require", []))
            if not (isinstance(r, dict) and (r.get("name") in wanted or (
                r.get("name") in allowed and "git" in r and not {"path", "source", "copy"} & set(r))))]


def single_hits(project: str, doc: dict) -> list[str]:
    """What `Spec`'s or `Security`'s lakefile has beyond its one library of its own sources."""
    hits = [f"`{project}`'s key `{k}`" for k in sorted(set(doc) - SINGLE_KEYS)]
    libs = doc.get("lean_lib", [])
    if not isinstance(libs, list) or len(libs) != 1 or not isinstance(libs[0], dict):
        return hits + [f"`{project}` has one library, `{project}`"]
    lib = libs[0]
    hits += [f"`{project}`'s library key `{k}`" for k in sorted(set(lib) - SINGLE_LIB_KEYS)]
    if lib.get("name") != project or lib.get("srcDir") != "..":
        hits.append(f"`{project}`'s library is `{project}`, with `srcDir = \"..\"`")
    glob_re = re.compile(re.escape(project) + r"(\.\w+)+(\.\+)?", re.ASCII)
    hits += [f"`{project}`'s glob {g!r} is not a module of `{project}`" for g in as_list(lib.get("globs", []))
             if not (isinstance(g, str) and glob_re.fullmatch(g))]
    if doc.get("defaultTargets") != [project]:
        hits.append(f"`{project}`'s `defaultTargets` is `[\"{project}\"]`")
    options = doc.get("leanOptions", {})
    if typed(options) != typed(BASE_OPTIONS):
        hits.append(f"`{project}`'s `leanOptions` are {options!r}, not {BASE_OPTIONS!r}")
    return hits


def bridge_hits(doc: dict) -> list[str]:
    """What `Bridge`'s lakefile has beyond its libraries of its own modules, `Bridge.*`, and their inputs."""
    hits = [f"`Bridge`'s key `{k}`" for k in sorted(set(doc) - BRIDGE_KEYS)]
    names = set()
    for lib in as_list(doc.get("lean_lib", [])):
        if not isinstance(lib, dict):
            hits.append(f"a library {lib!r} is not a table")
            continue
        names.add(lib.get("name"))
        hits += [f"`Bridge`'s library `{lib.get('name')}` has the key `{k}`"
                 for k in sorted(set(lib) - BRIDGE_LIB_KEYS)]
        if lib.get("srcDir") != "..":
            hits.append(f"`Bridge`'s library `{lib.get('name')}` has no `srcDir = \"..\"`")
        hits += [f"`Bridge`'s library `{lib.get('name')}` has the root {r!r}, not a module of `Bridge`"
                 for r in as_list(lib.get("roots", lib.get("name")))
                 if not (isinstance(r, str) and BRIDGE_ROOT.fullmatch(r))]
        hits += [f"`Bridge`'s library `{lib.get('name')}` has the glob {g!r}, not a module of `Bridge`"
                 for g in as_list(lib.get("globs", []))
                 if not (isinstance(g, str) and BRIDGE_GLOB.fullmatch(g))]
    hits += [f"`Bridge`'s default target {t!r} is none of its libraries"
             for t in as_list(doc.get("defaultTargets", [])) if t not in names]
    return hits


def statement_require_hits(project: str, doc: dict) -> list[str]:
    """The project requires the statement's projects exactly where `REQUIRES` says, each at its path."""
    hits = []
    wanted = REQUIRES.get(project, ())
    requires = [r for r in as_list(doc.get("require", [])) if isinstance(r, dict)]
    for base, name in BASES.items():
        exact = {"name": name, "path": posixpath.relpath(base, project)}
        pinned = [r for r in requires if r.get("name") == name]
        if base not in wanted:
            hits += [f"it requires `{name}`, which `{project}` does not" for _ in pinned]
            continue
        if not pinned:
            hits.append(f"it does not require `{name}`")
        hits += [f"it requires `{name}` as {r!r}, not {exact!r}" for r in pinned if r != exact]
    return hits


def matches(pattern: str, kind: str, module: str) -> bool:
    """Whether a library's root (`kind = "root"`), glob or an executable's root (`"exe"`) names `module`."""
    if kind == "root":
        return module == pattern or module.startswith(pattern + ".")
    if kind == "glob" and pattern.endswith((".+", ".*")):
        stem = pattern[:-2]
        return module.startswith(stem + ".") or (pattern.endswith(".*") and module == stem)
    return module == pattern


def shadow_hits(project: str, doc: dict, others: dict[str, set[str]]) -> list[str]:
    """Each library root or glob and executable root that names a module of another project."""
    named = []
    for lib in as_list(doc.get("lean_lib", [])):
        if isinstance(lib, dict):
            named += [(lib.get("name"), "root", r) for r in as_list(lib.get("roots", lib.get("name")))]
            named += [(lib.get("name"), "glob", g) for g in as_list(lib.get("globs", []))]
    for exe in as_list(doc.get("lean_exe", [])):
        if isinstance(exe, dict):
            named.append((exe.get("name"), "exe", exe.get("root", exe.get("name"))))
    hits = []
    for target, kind, pattern in named:
        if not isinstance(pattern, str):
            continue
        for q, mods in others.items():
            hit = next((m for m in sorted(mods) if matches(pattern, kind, m)), None)
            if q != project and hit is not None:
                hits.append(f"`{target}`'s {kind} {pattern!r} names `{hit}`, a module of `{q}`")
    return hits


def module_hits(project: str, doc: dict) -> list[str]:
    """Each library's roots and globs under the project's own prefixes, none named `Spec`, `Security` or
    `Bridge`; no executable's root under theirs or another proof project's."""
    own = PREFIXES.get(project)
    if own is None:
        return [f"`{project}` is not a known project: list its module prefixes in `PREFIXES`"]
    others = {p for q, ps in PREFIXES.items() if q != project for p in ps} | set(BASES)
    hits = []
    for lib in as_list(doc.get("lean_lib", [])):
        if not isinstance(lib, dict):
            hits.append(f"a library {lib!r} is not a table")
            continue
        if lib.get("name") in BASES:
            hits.append(f"it declares a library `{lib['name']}`")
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
    url = r["git"].get("url") if isinstance(r["git"], dict) else r["git"]
    if not (isinstance(url, str) and url.startswith("https://")):
        return [f"`require` {r.get('name')!r} has `git` {r['git']!r}, not an https:// URL"]
    if not (isinstance(rev, str) and (COMMIT.fullmatch(rev) or RELEASE.fullmatch(rev))):
        return [f"`require` {r.get('name')!r} has `rev` {rev!r}, neither a 40-digit commit hash nor a release tag"]
    return []


def require_hits(project: str, doc: dict, packages: dict[str, str]) -> list[str]:
    """Every requirement by path is another project, at its path from this one's directory, under its
    package's name; none by git takes a project's package name, and each pins its commit."""
    hits = []
    names = {n for n in packages.values() if isinstance(n, str)}
    for r in as_list(doc.get("require", [])):
        if not isinstance(r, dict):
            hits.append(f"a requirement {r!r} is not a table")
        elif {"path", "source", "copy"} & set(r):
            target = resolve(project, r.get("path"), packages)
            if set(r) != {"name", "path"} or target is None or r["name"] != packages[target]:
                hits.append(f"it requires {r!r}, not exactly another project `{{ name = N, path = P }}`")
        elif bare(r.get("name")) in names or str(r.get("name", "")).strip() in names:
            hits.append(f"it requires {r!r} under a project's name, not by path")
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


def manifest_hits(formal: str, project: str, doc: dict, packages: dict[str, str]) -> list[str]:
    """The manifest Lake materializes the project's dependencies from: every path entry another project
    with its default files, the statement's projects where `REQUIRES` names them, and in a project of
    `BASE_PACKAGES` nothing beyond them and its git packages."""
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
    names = {n for n in packages.values() if isinstance(n, str)}
    wanted = REQUIRES.get(project, ())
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
            target = resolve(project, d, packages)
            if target is None or name != packages[target]:
                hits.append(f"{path}: the entry `{e.get('name')}` at {d!r} is not another project under its name")
            if e.get("configFile") != CONFIG_FILE or e.get("manifestFile") != MANIFEST_FILE or e.get("copy", False):
                hits.append(f"{path}: the entry `{e.get('name')}` reads {e.get('configFile')!r} and "
                            f"{e.get('manifestFile')!r}{' copied' if e.get('copy') else ''}, not "
                            f"{CONFIG_FILE!r} and {MANIFEST_FILE!r} in place")
        elif name in names or str(e.get("name", "")).strip() in names:
            hits.append(f"{path}: the entry `{e.get('name')}` takes a project's name, not by path")
        if project in BASE_PACKAGES and name not in {BASES[b] for b in wanted} and not (
                e.get("type") == "git" and (name in BASE_PACKAGES[project]
                                            or (BASE_PACKAGES[project] and e.get("inherited") is True))):
            hits.append(f"{path}: `{project}` lists `{e.get('name')}`, beyond its requirements")
    for base, name in BASES.items():
        e, d = by_name.get(name), posixpath.relpath(base, project)
        if base in wanted and (e is None or e.get("type") != "path" or e.get("dir") != d):
            hits.append(f"{path}: no entry `{name}` at {d!r}")
        elif base not in wanted and e is not None and e.get("inherited") is not True:
            hits.append(f"{path}: an entry `{name}`, which `{project}` does not require")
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
    """A Lean lakefile anywhere but the root, and a TOML one anywhere but a project's."""
    hits = []
    for root, dirs, files in os.walk(formal):
        dirs[:] = sorted(d for d in dirs if d != ".lake")
        rel = os.path.relpath(root, formal).replace(os.sep, "/").split("/") if root != formal else []
        for name in sorted(files):
            path = os.path.join(root, name)
            if name == "lakefile.lean" and rel:
                hits.append(f"{path}: a project's lakefile is TOML, not Lean")
            elif name == CONFIG_FILE and not is_project(rel):
                hits.append(f"{path}: a lakefile outside `FORMAL_DIR/<project>/` and `FORMAL_DIR/<group>/<project>/`")
    return hits


def toolchain_hits(formal: str) -> list[str]:
    """Every project's `lean-toolchain` is the root's, an official release."""
    paths = [os.path.join(formal, "lean-toolchain")]
    paths += [os.path.join(formal, p, "lean-toolchain") for p in projects(formal)]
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


def same_pin_hits(formal: str, docs: dict[str, dict]) -> list[str]:
    """A package required by git from several projects has one source and one `rev` in all of them."""
    first, hits = {}, []
    for project, doc in sorted(docs.items()):
        for r in as_list(doc.get("require", [])):
            if isinstance(r, dict) and "git" in r:
                git = r["git"] if isinstance(r["git"], dict) else {"url": r["git"]}
                pin = (str(git.get("url")).removesuffix(".git"), git.get("subDir"), r.get("rev"))
                seen = first.setdefault(r.get("name"), (project, pin))
                if seen[1] != pin:
                    path = os.path.join(formal, project, CONFIG_FILE)
                    hits.append(f"{path}: it pins `{r.get('name')}` at {pin!r}, `{seen[0]}` at {seen[1]!r}")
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
    for project in projects(formal):
        path = os.path.join(formal, project, CONFIG_FILE)
        with open(path, "rb") as f:
            try:
                docs[project] = tomllib.load(f)
            except tomllib.TOMLDecodeError as e:
                hits.append(f"{path}: not TOML: {e}")
    packages = {p: d.get("name") for p, d in docs.items()}
    mods = {p: modules(formal, p) for p in docs}
    for project, doc in docs.items():
        path = os.path.join(formal, project, CONFIG_FILE)
        found = []
        walk(doc, "", found)
        if project in BASE_PACKAGES:
            found += base_require_hits(project, doc)
        if project in BASES:
            found += single_hits(project, doc) if project in SINGLE else bridge_hits(doc)
        else:
            found += module_hits(project, doc)
        found += shadow_hits(project, doc, mods)
        found += statement_require_hits(project, doc) + require_hits(project, doc, packages)
        hits += [f"{path}: {h}" for h in found]
        hits += package_hits(formal, project, doc)
        hits += manifest_hits(formal, project, doc, packages)
    hits += same_pin_hits(formal, docs)
    for base in BASES:
        path = os.path.join(formal, f"{base}.lean")
        if os.path.exists(path):
            hits.append(f"{path}: a root or glob `{base}` builds it as the module `{base}`")
    hits += toolchain_hits(formal)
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
