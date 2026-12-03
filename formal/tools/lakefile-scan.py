#!/usr/bin/env python3
"""Forbid options that skip the kernel or load code into Lean, and floating dependencies, in the lakefiles.

  python3 -I tools/lakefile-scan.py FORMAL_DIR

Fails, listing each hit, on:

* a project's `lakefile.lean` (`FORMAL_DIR/*/lakefile.lean`): Lake reads it before a `lakefile.toml`, and
  Lean code can spell an option from pieces that no search of its text finds. The projects' lakefiles are
  TOML.
* in a project's `lakefile.toml`, read as TOML (escapes decoded, dotted keys split), any `debug` option
  (`debug.skipKernelTC` and the others): a key `debug`, a key or a string that contains `debug.` or
  `skipKernelTC` (`[leanOptions]`, a library's `leanOptions`, `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]`).
* a key, at any depth, that passes arguments to `lean` or loads native code into it: `plugins`,
  `dynlibs`, `moreLeanArgs`, `weakLeanArgs`, `moreServerOptions` (compared without case, `-` or `_`).
* a `[[require]]` that names neither a `path` nor a `git` repository, or a `git` one whose `rev` is not a
  40-digit commit hash or a release tag (`v4.36.0`, `v4.36.0-rc1`): any other `rev` is a branch, which
  moves.

The same rules read the lakefile of the checkout of each package in `SCANNED_PACKAGES` that a project
requires (`FORMAL_DIR/*/.lake/packages/<name>/`), when Lake has fetched it: the proofs import its
modules, so its options reach the kernel's input.

The root `FORMAL_DIR/lakefile.lean`, which builds no Lean but runs `check-all.sh`, is searched as text. The
CI (`.github/workflows/lean.yml`) and `check-all.sh` both run it.
"""
import glob
import os
import re
import sys
import tomllib

TEXT = re.compile(r"skipKernelTC|debug\.")

# Keys that pass arguments to `lean` or load native code into it, normalized by `normal`.
ARG_KEYS = {"plugins", "dynlibs", "moreleanargs", "weakleanargs", "moreserveroptions"}

COMMIT = re.compile(r"[0-9a-f]{40}")
RELEASE = re.compile(r"v\d+\.\d+\.\d+(?:-rc\d+)?")

# Packages, by their `require` name, whose fetched lakefiles are scanned too.
SCANNED_PACKAGES = {"Kraken"}


def normal(key: str) -> str:
    return key.replace("-", "").replace("_", "").lower()


def forbidden(s: str, key: bool) -> bool:
    return bool(TEXT.search(s)) or (key and (s == "debug" or normal(s) in ARG_KEYS))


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


def require_hits(req) -> list[str]:
    """Why the `[[require]]` table `req` does not pin its source, if it does not."""
    if not isinstance(req, dict):
        return ["a `require` that is not a table"]
    name = req.get("name")
    source = req.get("source") if isinstance(req.get("source"), dict) else {}
    if "path" in req or source.get("type") == "path":
        return []
    if "git" not in req and source.get("type") != "git":
        return [f"`require` {name!r} names neither a `path` nor a `git` repository"]
    rev = req.get("rev", source.get("rev"))
    if not isinstance(rev, str) or not (COMMIT.fullmatch(rev) or RELEASE.fullmatch(rev)):
        return [f"`require` {name!r} has `rev` {rev!r}, neither a 40-digit commit hash nor a release tag"]
    return []


def scan_toml(path: str, hits: list[str]) -> dict:
    """Adds the hits of the lakefile `path` to `hits`; returns its contents."""
    with open(path, "rb") as f:
        try:
            doc = tomllib.load(f)
        except tomllib.TOMLDecodeError as e:
            hits.append(f"{path}: not TOML: {e}")
            return {}
    found = []
    walk(doc, "", found)
    requires = doc.get("require", [])
    for req in requires if isinstance(requires, list) else [requires]:
        found += require_hits(req)
    hits += [f"{path}: {h}" for h in found]
    return doc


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
    packages = set()
    for path in sorted(glob.glob(os.path.join(formal, "*", "lakefile.toml"))):
        doc = scan_toml(path, hits)
        requires = doc.get("require", [])
        for req in requires if isinstance(requires, list) else []:
            if isinstance(req, dict) and req.get("name") in SCANNED_PACKAGES:
                packages.add(os.path.join(os.path.dirname(path), ".lake", "packages", req["name"]))
    for pkg in sorted(packages):
        if os.path.exists(os.path.join(pkg, "lakefile.lean")):
            hits.append(f"{os.path.join(pkg, 'lakefile.lean')}: a scanned package's lakefile is TOML, not Lean")
        if os.path.exists(os.path.join(pkg, "lakefile.toml")):
            scan_toml(os.path.join(pkg, "lakefile.toml"), hits)
    return hits


def main(args: list[str]) -> int:
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    hits = scan(args[0])
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} forbidden setting(s) in the lakefiles", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
