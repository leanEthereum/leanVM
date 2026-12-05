#!/usr/bin/env python3
"""Forbid proof escapes in the `.lean` files under the given directories.

  python3 -I tools/escape-scan.py DIR...

Fails, listing each hit as `file:line: text`, on any of these outside comments:

* `sorry`, `sorryAx`, `admit`, `admitGoal`, `native_decide`, `bv_decide`, `decide +native` (`+native`), `unsafe`,
  `implemented_by`, `@[extern]` and `#exit`;
* the keyword `axiom` anywhere, so an `axiom` declaration whatever comes before it (`private axiom`,
  `meta axiom`, `@[simp] axiom`, `open Nat in axiom`, ...);
* the ways to skip the kernel that `#print axioms` cannot see: `skipKernelTC`, `addDeclCore`,
  `addDeclWithoutChecking`, `doCheck`, `ofReduceBool`, `trustCompiler`, and adding to the environment
  past `addDecl`: `addConstAsync`, `commitConst`, `Kernel.Environment.add`, `setEnv` (`ALLOWED` lists
  the benign uses), an axiom added by a metaprogram (`axiomDecl`), and `open private`, which reaches
  private definitions such as the kernel's environment's own.

Comments (`--` to the end of the line, `/- ... -/` nested, docstrings included) are blanked
before the search, keeping the lines, so a forbidden word in a comment passes and one in code
after a comment on the same line does not. String, raw string (`r"..."`, `r#"..."#`) and character
literals are kept as code (a `--` or `/-` inside one opens no comment). Directories named `.lake`
(Lake's fetched packages and build outputs) are not searched, and symbolic links to directories are
not followed, but Lake builds a module through either like any other (`import Pkg.«.lake».Hidden`):
any file git tracks under a `.lake` directory, and any symbolic link git tracks, fails the scan. It
therefore needs a git work tree and fails without one. `.lean` files only, so `lake-build.py`'s
`--dev`, which names `skipKernelTC`, is exempt. The CI (`.github/workflows/lean.yml`) and
`check-all.sh` both run it.
"""
import os
import re
import subprocess
import sys

WORDS = ("sorry|sorryAx|admit|admitGoal|native_decide|bv_decide|unsafe|implemented_by|skipKernelTC|addDeclCore|"
         "addDeclWithoutChecking|doCheck|ofReduceBool|trustCompiler|addConstAsync|commitConst|"
         "Environment\\.add|setEnv|axiomDecl|run_cmd|addDecl|addAndCompile|modifyEnv|setBool|setOption|withOptions")
PATTERN = re.compile(
    r"\b(?:" + WORDS + r")\b"
    r"|#exit\b"
    r"|\bopen\s+private\b"
    r"|\+native\b"
    r"|(?:@|\battribute\s*)\[[^\]]*\bextern\b"
    r"|(?<![.«`'])\baxiom\b(?!['?!])")

# Every hit contains one of these words, and blanking comments only removes text: a file without
# any of them needs no scan.
QUICK = re.compile(r"(?:" + WORDS + r"|#exit|\+native|extern|axiom|private)")

# The benign uses, by file (its path's end) and word: meta tactics/elaborators that add checked
# declarations or tweak non-kernel options. Any other file touching the Lean environment at meta
# level fails the scan.
ALLOWED = {
    ("Elf/Arm/Sym/Tactic.lean", "addDecl"),
    ("Elf/X64/Sym/Tactic.lean", "addDecl"),
    ("FORS/Axioms.lean", "run_cmd"),
    ("LeanVM/Guest/KernelCopy.lean", "addDecl"),
    ("LeanVM/Guest/KernelLit.lean", "addDecl"),
    ("LeanVM/Guest/KernelRfl.lean", "withOptions"),
    ("LeanVM/Guest/OffsetOf.lean", "addDecl"),
    ("LeanVM/Guest/VcTactic.lean", "withOptions"),
    ("LeanVM/Prover/Fast/Copy.lean", "addDecl"),
    ("LeanVM/Prover/Fast/Copy.lean", "setEnv"),
    ("LeanVM/Ram/Compiler.lean", "addDecl"),
    ("LeanVM/Ram/Compiler.lean", "modifyEnv"),
    ("LeanVM/Ram/Compiler/Basic.lean", "addDecl"),
    ("LeanVM/Ram/Compiler/Basic.lean", "modifyEnv"),
    ("LeanVM/Ram/Compiler/Price.lean", "addDecl"),
    ("LeanVM/Ram/Compiler/Translate.lean", "addDecl"),
    ("LeanVM/Ram/Compiler/Translate.lean", "modifyEnv"),
}

RAW = re.compile(r'r(#*)"')

CHAR = re.compile(r"'(?:\\[^']{1,8}|[^'\\\n])'")


def strip_comments(text: str) -> str:
    """The text with every comment's characters replaced by spaces (newlines kept)."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("//", i):
            # Lean parses `//` (subtype token) as a single symbol, so `{x // -1 < x}` / `{x //-1 < x}`
            # does NOT open a `/-` block comment.
            out.append("//")
            i += 2
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == "«":
            j = text.find("»", i + 1)
            j = n if j < 0 else j + 1
            out.append(text[i:j])
            i = j
        elif c == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?.")) \
                and RAW.match(text, i):
            m = RAW.match(text, i)
            j = text.find('"' + m.group(1), m.end())
            j = n if j < 0 else j + 1 + len(m.group(1))
            out.append(text[i:j])
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif c == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?")) \
                and CHAR.match(text, i):
            m = CHAR.match(text, i)
            out.append(m.group(0))
            i = m.end()
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan(path: str) -> list[str]:
    with open(path, encoding="utf-8") as f:
        text = f.read()
    if not QUICK.search(text):
        return []
    hits = []
    original = text.split("\n")
    allowed = {w for f, w in ALLOWED if path.replace(os.sep, "/").endswith(f)}
    for k, line in enumerate(strip_comments(text).split("\n")):
        if any(m.group(0) not in allowed for m in PATTERN.finditer(line)):
            hits.append(f"{path}:{k + 1}: {original[k].strip()}")
    return hits


def tracked_hits(path: str) -> list[str]:
    """The files git tracks at or under `path` that Lake may build but the walk does not search: under
    a `.lake` directory (in their path in the repo), or symbolic links."""
    if os.path.isdir(path):
        base, spec = path, "."
    else:
        base, spec = os.path.dirname(path) or ".", os.path.basename(path)
    outputs = []
    for args in (["rev-parse", "--show-prefix"], ["ls-files", "-s", "-z", "--", spec]):
        try:
            r = subprocess.run(["git", "-C", base, *args], capture_output=True, encoding="utf-8",
                               errors="surrogateescape")
        except OSError as e:
            raise SystemExit(f"error: {path}: cannot run git to list its tracked files: {e}")
        if r.returncode != 0:
            raise SystemExit(f"error: {path}: not in a git work tree: {r.stderr.strip()}")
        outputs.append(r.stdout)
    prefix = outputs[0].rstrip("\n")
    hits = []
    for entry in filter(None, outputs[1].split("\0")):
        mode, f = entry.split(" ", 1)[0], entry.split("\t", 1)[1]
        shown = os.path.join(base, f) if spec == "." else path
        if ".lake" in (prefix + f).split("/"):
            hits.append(f"{shown}: tracked by git under a `.lake` directory")
        if mode == "120000":
            hits.append(f"{shown}: tracked symbolic link")
    return hits


def main(dirs: list[str]) -> int:
    if not dirs:
        print(__doc__, file=sys.stderr)
        return 2
    hits = []
    for d in dirs:
        hits += tracked_hits(d)
        if os.path.isfile(d):
            hits += scan(d)
            continue
        for root, subdirs, files in os.walk(d):
            subdirs[:] = sorted(s for s in subdirs if s != ".lake")
            for name in sorted(files):
                if name.endswith(".lean"):
                    hits += scan(os.path.join(root, name))
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} proof escape(s)", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
