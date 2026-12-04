#!/usr/bin/env python3
"""Forbid options that skip the kernel, or run code in `lean`, in the projects' lakefiles.

  python3 -I tools/lakefile-scan.py FORMAL_DIR

Fails, listing each hit, on:

* a project's `lakefile.lean` (any `lakefile.lean` under `FORMAL_DIR` but its own, nested projects such as
  `leanvm/Proofs/zkvm` included): Lake reads it before a `lakefile.toml`, and Lean code can spell an option
  from pieces that no search of its text finds. The projects' lakefiles are TOML.
* in a project's `lakefile.toml` (any under `FORMAL_DIR`), read as TOML (escapes decoded, dotted keys split), any `debug` option
  (`debug.skipKernelTC` and the others): a key `debug`, a key or a string that contains `debug.` or
  `skipKernelTC` (`[leanOptions]`, a library's `leanOptions`, `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]`);
* in the arguments a lakefile passes to `lean` or its server (`moreLeanArgs`, `weakLeanArgs`, `moreServerArgs`,
  `moreServerOptions`, `leanOptions`, ...), `--trust` or `-t` (a trust level that skips checks) and `--plugin`
  (native code run inside `lean`), with or without a value.

The root `FORMAL_DIR/lakefile.lean`, which builds no Lean but runs `check-all.sh`, is searched as text.
Directories named `.lake` (Lake's fetched packages) are not searched. The CI (`.github/workflows/lean.yml`) and
`check-all.sh` both run it.
"""
import os
import re
import sys
import tomllib

TEXT = re.compile(r"skipKernelTC|debug\.")
# The keys whose strings `lean` or its server reads as arguments.
ARGS_KEY = re.compile(r"(?:lean|server)\w*(?:args|options)$", re.I)
ARG = re.compile(r"(?:--trust|--plugin)(?:=.*)?|-t.*", re.S)


def forbidden(s: str, key: bool) -> bool:
    return bool(TEXT.search(s)) or (key and s == "debug")


def walk(value, path: str, hits: list[str], args: bool = False) -> None:
    if isinstance(value, dict):
        for k, v in value.items():
            here = f"{path}.{k}" if path else k
            if forbidden(k, key=True):
                hits.append(f"key `{here}`")
            walk(v, here, hits, args or bool(ARGS_KEY.search(k)))
    elif isinstance(value, list):
        for i, v in enumerate(value):
            walk(v, f"{path}[{i}]", hits, args)
    elif isinstance(value, str):
        if forbidden(value, key=False):
            hits.append(f"`{path}` = {value!r}")
        elif args and any(ARG.fullmatch(t) for t in value.split()):
            hits.append(f"`{path}` = {value!r}: a `lean` argument that trusts or loads code")


def lakefiles(formal: str, name: str) -> list[str]:
    """Every file `name` under `formal` but its own, `.lake` skipped."""
    found = []
    for dirpath, dirnames, filenames in os.walk(formal):
        dirnames[:] = [d for d in dirnames if d != ".lake"]
        if name in filenames and os.path.abspath(dirpath) != os.path.abspath(formal):
            found.append(os.path.join(dirpath, name))
    return sorted(found)


def scan(formal: str) -> list[str]:
    hits = []
    root = os.path.join(formal, "lakefile.lean")
    if os.path.exists(root):
        with open(root, encoding="utf-8") as f:
            for k, line in enumerate(f, 1):
                if TEXT.search(line):
                    hits.append(f"{root}:{k}: {line.strip()}")
    for path in lakefiles(formal, "lakefile.lean"):
        hits.append(f"{path}: a project's lakefile is TOML, not Lean")
    for path in lakefiles(formal, "lakefile.toml"):
        with open(path, "rb") as f:
            try:
                doc = tomllib.load(f)
            except tomllib.TOMLDecodeError as e:
                hits.append(f"{path}: not TOML: {e}")
                continue
        found = []
        walk(doc, "", found)
        hits += [f"{path}: {h}" for h in found]
    return hits


def main(args: list[str]) -> int:
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    hits = scan(args[0])
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} kernel-skipping option(s) in the lakefiles", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
