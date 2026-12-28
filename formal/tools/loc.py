#!/usr/bin/env python3
"""Lines of Lean in the statement's folders, as `README.md`'s "formal verification" table states them.

A folder's count is the number of non-blank lines of its git-tracked `.lean` files once comments are
removed: `--` line comments and `/- ... -/` blocks (docstrings and module docs included, nested blocks
too). String literals are kept as written. `python3 formal/tools/loc.py` prints the counts;
`--check` exits with `1` when the README's table states other counts.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FOLDERS = ("Spec", "Security", "Bridge")


INTERPOLATING = ("throwError", "throwErrorAt", "logInfo", "logWarning", "logError")


def interpolated(text: str, quote: int) -> bool:
    """Whether the string literal opening at `quote` interpolates `{...}`: after `s!`, `m!`, `f!` or a
    logging or error command."""
    before = text[:quote].rstrip()
    return before.endswith("!") or before.endswith(INTERPOLATING)


def char_literal(text: str, i: int) -> int:
    """The length of the character literal at `i` (`'a'`, `'\\n'`, `'"'`), or `0` when `'` is part of an
    identifier or not a literal."""
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'!?."):
        return 0
    if text.startswith("\\", i + 1) and i + 3 < len(text) and text[i + 3] == "'":
        return 4
    if i + 2 < len(text) and text[i + 1] not in "\\\n'" and text[i + 2] == "'":
        return 3
    return 0


def code_lines(text: str) -> int:
    """The non-blank lines of `text` once its comments are removed: `--` to the end of the line and nested
    `/- ... -/` blocks, outside string and character literals (interpolated strings' `{...}` are code)."""
    kept: list[str] = []
    # Each frame is ("code", braces) or ("string", interpolates); the file is code.
    frames: list[tuple[str, object]] = [("code", 0)]
    depth, i, n = 0, 0, len(text)
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                kept.append("\n" if c == "\n" else "")
                i += 1
            continue
        kind, data = frames[-1]
        if kind == "string":
            if c == "\\":
                kept.append(text[i : i + 2])
                i += 2
                continue
            if c == '"':
                frames.pop()
            elif c == "{" and data:
                frames.append(("code", 0))
            kept.append(c)
            i += 1
            continue
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = n if end < 0 else end
            continue
        if text.startswith("/-", i):
            depth, i = 1, i + 2
            continue
        if c == "'" and (k := char_literal(text, i)):
            kept.append(text[i : i + k])
            i += k
            continue
        if c == '"':
            frames.append(("string", interpolated(text, i)))
        elif c == "{" and len(frames) > 1:
            frames[-1] = ("code", data + 1)
        elif c == "}" and len(frames) > 1:
            if data == 0:
                frames.pop()
            else:
                frames[-1] = ("code", data - 1)
        kept.append(c)
        i += 1
    return sum(1 for line in "".join(kept).split("\n") if line.strip())


def count(folder: str) -> int:
    """The lines of Lean of `formal/<folder>`'s tracked files."""
    files = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "-z", "--", f"formal/{folder}/*.lean"],
        capture_output=True, text=True, check=True,
    ).stdout.split("\0")
    return sum(code_lines((ROOT / f).read_text(encoding="utf-8")) for f in files if f)


def readme_counts() -> dict[str, int]:
    """The counts `README.md`'s table states, by folder."""
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\|\s*\[?`(\w+)/`(?:\]\([^)]*\))?\s*\|\s*([\d,]+)\s*\|", text, flags=re.M)
    return {folder: int(lines.replace(",", "")) for folder, lines in rows}


def main() -> int:
    counts = {folder: count(folder) for folder in FOLDERS}
    if sys.argv[1:] == ["--check"]:
        stated = readme_counts()
        wrong = [f for f in FOLDERS if stated.get(f) != counts[f]]
        for f in wrong:
            print(f"README.md states {stated.get(f)} lines for `{f}/`, the tree has {counts[f]:,}", file=sys.stderr)
        return 1 if wrong else 0
    for folder in FOLDERS:
        print(f"{folder}/\t{counts[folder]:,}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
