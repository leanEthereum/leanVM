#!/usr/bin/env python3
"""Forbid options that skip the kernel in the projects' lakefiles, and any requirement of the statement's.

  python3 -I tools/lakefile-scan.py FORMAL_DIR

Fails, listing each hit, on:

* a project's `lakefile.lean` (`FORMAL_DIR/*/lakefile.lean`): Lake reads it before a `lakefile.toml`, and
  Lean code can spell an option from pieces that no search of its text finds. The projects' lakefiles are
  TOML.
* in a project's `lakefile.toml`, read as TOML (escapes decoded, dotted keys split), any `debug` option
  (`debug.skipKernelTC` and the others): a key `debug`, a key or a string that contains `debug.` or
  `skipKernelTC` (`[leanOptions]`, a library's `leanOptions`, `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]`).
* in `FORMAL_DIR/Statement/lakefile.toml`, any key but `name`, `version`, `defaultTargets`,
  `leanOptions` and one `lean_lib` (`name = "Statement"`, `srcDir = ".."`, `globs`): no `require` in
  any spelling TOML accepts, no other library, roots, arguments, plugins or native libraries; and in
  its `lake-manifest.json`, a package.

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


def forbidden(s: str, key: bool) -> bool:
    return bool(TEXT.search(s)) or (key and s == "debug")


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
    return hits


def scan(formal: str) -> list[str]:
    hits = []
    root = os.path.join(formal, "lakefile.lean")
    if os.path.exists(root):
        with open(root, encoding="utf-8") as f:
            for k, line in enumerate(f, 1):
                if TEXT.search(line):
                    hits.append(f"{root}:{k}: {line.strip()}")
    for path in sorted(glob.glob(os.path.join(formal, "*", "lakefile.lean"))):
        hits.append(f"{path}: a project's lakefile is TOML, not Lean")
    for path in sorted(glob.glob(os.path.join(formal, "*", "lakefile.toml"))):
        with open(path, "rb") as f:
            try:
                doc = tomllib.load(f)
            except tomllib.TOMLDecodeError as e:
                hits.append(f"{path}: not TOML: {e}")
                continue
        found = []
        walk(doc, "", found)
        hits += [f"{path}: {h}" for h in found]
        if os.path.basename(os.path.dirname(path)) == "Statement":
            hits += [f"{path}: {h}" for h in statement_hits(doc)]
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
