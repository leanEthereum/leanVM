#!/usr/bin/env python3
"""Forbid a project's imports outside the allowed modules.

  python3 -I tools/import-scan.py PROJECT_DIR --allow PREFIX... [--allow-all PREFIX...]

Reads each `.lean` file's header as Lean's `whitespace` does (a block comment skips the character after
its `/-` before it counts nesting, and `/--` and `/-!` are tokens that end the header): comments removed, then `module`, `prelude` and any
number of `[public] [meta] import [all] Name`, in any layout, up to the first other token. Fails,
listing each hit, on an import whose module matches no `--allow` entry, an `import all`
whose module matches no `--allow-all` entry (an entry ending in `.` is a prefix, any other is one
module), a header name written with `«»` (which
this reading does not follow), a byte order mark, a symbolic link, or a project with no `.lean` file. The CI
(`.github/workflows/lean.yml`) and `check-all.sh` both run it.
"""
import argparse
import os
import sys

KEYWORDS = ("module", "prelude", "public", "meta", "import", "all")


def header_tokens(text: str) -> list[str]:
    """The header's tokens, comments removed, up to the first token that ends it."""
    tokens, depth, i = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
        elif text.startswith("/-", i):
            if text[i + 2:i + 3] in ("-", "!"):
                tokens.append("/-" + text[i + 2])
                break
            depth, i = 1, i + 3
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text[i].isspace():
            i += 1
        else:
            j = i
            while j < len(text) and not text[j].isspace() and not text.startswith("/-", j) \
                    and not text.startswith("--", j):
                j += 1
            tokens.append(text[i:j])
            i = j
            if tokens[-1] not in KEYWORDS and (len(tokens) < 2 or tokens[-2] not in ("import", "all")):
                break
    return tokens


def header_imports(tokens: list[str]) -> list[tuple[bool, str]]:
    """The header's imports, as (`import all`, module) pairs."""
    imports, k = [], 0
    while k < len(tokens) and tokens[k] in ("module", "prelude"):
        k += 1
    while k < len(tokens):
        while k < len(tokens) and tokens[k] in ("public", "meta"):
            k += 1
        if k >= len(tokens) or tokens[k] != "import":
            break
        k += 1
        is_all = k < len(tokens) and tokens[k] == "all"
        k += is_all
        if k < len(tokens):
            imports.append((is_all, tokens[k]))
        k += 1
    return imports


def allowed(module: str, entries: list[str]) -> bool:
    return any(module.startswith(e) if e.endswith(".") else module == e for e in entries)


def scan(project: str, allow: list[str], allow_all: list[str]) -> list[str]:
    if os.path.islink(project) or not os.path.isdir(project):
        return [f"{project}: not a directory"]
    hits, files = [], 0
    for dirpath, dirnames, filenames in os.walk(project):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        hits += [f"{os.path.join(dirpath, n)}: a symbolic link" for n in sorted(dirnames + filenames)
                 if os.path.islink(os.path.join(dirpath, n))]
        for name in sorted(filenames):
            path = os.path.join(dirpath, name)
            if not name.endswith(".lean") or os.path.islink(path):
                continue
            files += 1
            with open(path, encoding="utf-8") as f:
                text = f.read()
            if text.startswith("\ufeff"):
                hits.append(f"{path}: a byte order mark")
            tokens = header_tokens(text)
            if any("«" in t for t in tokens):
                hits.append(f"{path}: a header name written with `«»`")
            for is_all, module in header_imports(tokens):
                if is_all and not allowed(module, allow_all):
                    hits.append(f"{path}: import all {module}")
                elif not is_all and not allowed(module, allow):
                    hits.append(f"{path}: import {module}")
    if not files:
        hits.append(f"{project}: no `.lean` file")
    return hits


def main(args: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("project")
    parser.add_argument("--allow", nargs="+", required=True)
    parser.add_argument("--allow-all", nargs="*", default=[])
    a = parser.parse_args(args)
    hits = scan(a.project, a.allow, a.allow_all)
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} import(s) outside {a.project}'s allowed modules", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
