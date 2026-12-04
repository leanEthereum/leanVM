#!/usr/bin/env python3
"""Forbid proof escapes in the `.lean` files under the given directories.

  python3 -I tools/escape-scan.py DIR...

Fails, listing each hit as `file:line: text`, on any of these outside comments:

* `sorry`, `sorryAx`, `admit`, `admitGoal`, `native_decide`, `bv_decide`, `decide +native` (`+native`),
  `decide (native := true)` (any `native :=`, also in a `config`), `unsafe`, `implemented_by`,
  `@[extern]` (also inside an attribute list that spans lines) and `#exit`;
* the keyword `axiom` anywhere, so an `axiom` declaration whatever comes before it (`private axiom`,
  `meta axiom`, `@[simp] axiom`, `open Nat in axiom`, ...);
* the ways to skip the kernel that `#print axioms` cannot see: `skipKernelTC`, `addDeclCore`,
  `addDeclWithoutChecking`, `doCheck`, `ofReduceBool`, `trustCompiler`, and adding to the environment
  past `addDecl`: `addConstAsync`, `commitConst`, `Kernel.Environment.add`, `setEnv` (`ALLOWED` lists
  the benign uses), an axiom added by a metaprogram (`axiomDecl`), and `open private`, which reaches
  private definitions such as the kernel's environment's own;
* the ways to run code or elaborate text built at elaboration time, which can do all of the above
  with none of its words in the file: `#eval`, `run_cmd`, `run_elab`, `run_meta`, `elabCommand`,
  `runParserCategory`, `evalExpr`, `evalConst`, and `modifyScope` (which sets an option, such as
  `debug.skipKernelTC`, from a name built from pieces);
* a `notation`, `macro`, `syntax`, `infix`, `infixl`, `infixr`, `prefix` or `postfix` command whose
  token holds `--`: each use of the token then looks like a comment to this scan, and hides the rest
  of its line.

`ALLOWED` names each benign use by the file's path from the repository root (the directory that
holds `.git`) and the word.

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
import functools
import os
import re
import subprocess
import sys

WORDS = ("sorry|sorryAx|admit|admitGoal|native_decide|bv_decide|unsafe|implemented_by|skipKernelTC|addDeclCore|"
         "addDeclWithoutChecking|doCheck|ofReduceBool|trustCompiler|addConstAsync|commitConst|"
         "Environment\\.add|setEnv|axiomDecl|run_cmd|addDecl|addAndCompile|modifyEnv|setBool|setOption|withOptions|"
         "run_elab|run_meta|elabCommand|runParserCategory|evalExpr|evalConst|modifyScope")
NOTATION = r"notation\d?|macro|syntax|infixl?|infixr|prefix|postfix"
# Searched in the whole text (comments blanked), so that a hit may span lines.
PATTERN = re.compile(
    r"\b(?:" + WORDS + r")\b"
    r"|#exit\b"
    r"|#eval\b"
    r"|\bopen\s+private\b"
    r"|\+native\b"
    r"|(?:\bnative\b|«native»)\s*:="
    r"|(?:@|\battribute\s*)\[[^\]]*\bextern\b"
    r"|(?<![.«`'])\baxiom\b(?!['?!])"
    # A notation-like command, then up to its `=>` or `:=`, a string literal that holds `--`.
    r"|(?<![.\w«`'])(?:" + NOTATION + r")\b(?:(?!=>|:=)[^\"]|\"(?:[^\"\\]|\\.)*\")*?\"(?:[^\"\\]|\\.)*--")

# Every hit contains one of these words, and blanking comments only removes text: a file without
# any of them needs no scan.
QUICK = re.compile(r"(?:" + WORDS + "|" + NOTATION + r"|#exit|#eval|\+native|native|extern|axiom|private)")

# The benign uses, by path from the repository root and word: meta tactics and elaborators that add
# checked declarations, tweak non-kernel options, or elaborate text that the file writes itself; and
# tests that print values with `#eval`. Any other file touching the Lean environment at meta level
# fails the scan.
ALLOWED = {
    # `sym_block`: parses its own term, adds its `Eq.refl` theorem through the kernel, by `#eval`.
    ("formal/elf/Elf/Arm/Sym/Tactic.lean", "#eval"),
    ("formal/elf/Elf/Arm/Sym/Tactic.lean", "addDecl"),
    ("formal/elf/Elf/Arm/Sym/Tactic.lean", "runParserCategory"),
    ("formal/elf/Elf/X64/Sym/Tactic.lean", "#eval"),
    ("formal/elf/Elf/X64/Sym/Tactic.lean", "addDecl"),
    ("formal/elf/Elf/X64/Sym/Tactic.lean", "runParserCategory"),
    # Elaborates the commands of the assembly modules that `RustcIngest` generates.
    ("formal/elf/RustcIngest/Command.lean", "elabCommand"),
    ("formal/lean_sphincs/FORS/Axioms.lean", "run_cmd"),
    # `data%`: elaborates a slice of its own literal as a term.
    ("formal/lean_vm/LeanVM/Guest/DataLit.lean", "runParserCategory"),
    # `data%` also adds its definition, through the kernel (`addDecl`), and marks it noncomputable.
    ("formal/lean_vm/LeanVM/Guest/DataLit.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Guest/DataLit.lean", "modifyEnv"),
    # Firewalls: fail the build when a module's imports reach a forbidden module.
    ("formal/lean_vm/LeanVM/Guest/B1/FnFirewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/B2C/CertFirewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/B2C/CertFirewallVerifier.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/DecoderTables/Firewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/Bridge/Firewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/Fast/Firewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/GenericFirewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/Mode/Firewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/ViewFirewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Parameters/PohligHellmanFirewall.lean", "#eval"),
    ("formal/lean_vm/LeanVM/Guest/KernelCopy.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Guest/KernelLit.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Guest/KernelRfl.lean", "withOptions"),
    ("formal/lean_vm/LeanVM/KernelRfl.lean", "withOptions"),
    ("formal/lean_vm/LeanVM/Guest/OffsetOf.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Guest/VcTactic.lean", "withOptions"),
    ("formal/lean_vm/LeanVM/Prover/Fast/Copy.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Prover/Fast/Copy.lean", "setEnv"),
    ("formal/lean_vm/LeanVM/Ram/Compiler.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Ram/Compiler.lean", "modifyEnv"),
    ("formal/lean_vm/LeanVM/Ram/Compiler/Basic.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Ram/Compiler/Basic.lean", "modifyEnv"),
    ("formal/lean_vm/LeanVM/Ram/Compiler/Price.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Ram/Compiler/Translate.lean", "addDecl"),
    ("formal/lean_vm/LeanVM/Ram/Compiler/Translate.lean", "modifyEnv"),
    # Scripts and tests that print values, and the `vc` tactic's tests.
    ("formal/lean_vm/scripts/decoder-tables-entries.lean", "#eval"),
    ("formal/lean_vm/scripts/decoder-tables-inputs.lean", "#eval"),
    ("formal/lean_vm/tests/LeanVMTests/Guest/DiscreteLog.lean", "#eval"),
    ("formal/lean_vm/tests/LeanVMTests/Guest/Expand.lean", "#eval"),
    ("formal/lean_vm/tests/LeanVMTests/Guest/Vc.lean", "run_meta"),
    ("formal/lean_vm/tests/LeanVMTests/Guest/Vc.lean", "#eval"),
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


@functools.cache
def repo_root(directory: str) -> str | None:
    """The nearest directory at or above `directory` that holds `.git` (a directory or, in a linked
    worktree, a file)."""
    while True:
        if os.path.exists(os.path.join(directory, ".git")):
            return directory
        parent = os.path.dirname(directory)
        if parent == directory:
            return None
        directory = parent


def repo_path(path: str) -> str:
    """`path` from the repository root, with `/` separators; `path` as given outside a repository."""
    full = os.path.abspath(path)
    root = repo_root(os.path.dirname(full))
    return (os.path.relpath(full, root) if root else path).replace(os.sep, "/")


def scan(path: str) -> list[str]:
    with open(path, encoding="utf-8") as f:
        text = f.read()
    if not QUICK.search(text):
        return []
    original = text.split("\n")
    stripped = strip_comments(text)
    rel = None
    lines: list[int] = []
    for m in PATTERN.finditer(stripped):
        if rel is None:
            rel = repo_path(path)
        if (rel, m.group(0)) in ALLOWED:
            continue
        k = stripped.count("\n", 0, m.start())
        if k not in lines:
            lines.append(k)
    return [f"{path}:{k + 1}: {original[k].strip()}" for k in sorted(lines)]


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
