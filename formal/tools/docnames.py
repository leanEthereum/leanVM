#!/usr/bin/env python3
"""Names the documentation cites that no Lean file declares or mentions, and paths it cites that do not exist.

  python3 -I tools/docnames.py [FILE ...]     (default: every README.md)
  python3 -I tools/docnames.py --paths        (the comments of every project's `.lean` files, and `formal/*.md`)

A backticked name that looks like a Lean declaration (`foo_bar`, `Foo.barBaz`, `fooBar`) and does not
appear in any `.lean` file of the seventeen packages is printed with its place: most are declarations
renamed or removed since the prose was written. The prose also cites leanVM's Rust and Python, so
some hits are not Lean names; read them, do not trust the list blindly.

`--paths` is a check (`check-all.sh` runs it): a backticked repository path is printed with its place, and
the exit code is `1`, unless it exists. A path is one with a `/` that ends in a file's extension or starts at a
package (`leanvm/`, `apps/`, `Proofs/`, `zkvm/`), a package's root folder (`Spec/`, `Zkvm/`, `GuestTests/`), `scripts/`, `tests/`, `cli/`, `crates/`, `guests/`,
`doc/`, `./` or `../`; one with a placeholder (`<j>`, `{m}`, `…`) is not checked. It exists if a file or folder
git tracks or would add ends with it (`.lean` may be left out; `crates/<crate>/` may be in either prover
tree; `*`, `{a,b}` and `{0..3}` as in the shell), a path from `./` or `../` from the citing file's folder or
one above it, or if git ignores it under a project, a root folder, or the citing file's folder or one above
it (a generated file, `.lake/`). Only the files git tracks or would add are read, so generated files cite
nothing.
"""
import fnmatch
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The packages, by their directories: leanVM's (`leanvm`, its proof projects and `Theory`, nested in it) and the apps.
PROJECTS = ["leanvm/Proofs/common", "leanvm/Proofs/cost", "leanvm/Proofs/iop", "leanvm/Proofs/pcs",
            "leanvm/Proofs/isa", "leanvm/Proofs/snark", "leanvm/Proofs/zkvm", "leanvm/Proofs/executable", "leanvm",
            "leanvm/Theory", "apps/hash_signatures", "apps/lean_xmss", "apps/lean_sphincs", "apps/lean_da",
            "apps/aggregation", "apps/elf", "apps/lean_sig_asm"]
# The first folders of a cited path that start at a package: the trees' (`leanvm/`, `apps/`), `Proofs/`, and a
# package's own folder (`zkvm/`, `aggregation/`).
HEADS = {p.split("/")[0] for p in PROJECTS} | {p.rsplit("/", 1)[-1] for p in PROJECTS} | {"Proofs"}
REPO = os.path.dirname(ROOT)
CITED = re.compile(r"`([A-Za-z_][A-Za-z0-9_'.]*[A-Za-z0-9_'])`")
LEANISH = re.compile(r"(_|[a-z][A-Z]|\.[A-Za-z])")
NOT_LEAN = re.compile(r"\.(lean|md|py|rs|toml|sh|tex|json|txt|bin|yml)$|^(crates|scripts|tests)\b")


def docs(args):
    if args:
        return args
    found = []
    for top, dirs, names in os.walk(ROOT):
        dirs[:] = [d for d in dirs if not d.startswith(".") and d not in ("scripts",)]
        found += [os.path.join(top, n) for n in names if n == "README.md"]
    return [f for f in found if os.path.exists(f)]


def lean_words():
    words = set()
    for project in PROJECTS:
        for top, dirs, names in os.walk(os.path.join(ROOT, project)):
            # a nested package (`leanvm/Proofs/`'s) is its own
            dirs[:] = [d for d in dirs if d != ".lake" and not os.path.isfile(os.path.join(top, d, "lakefile.toml"))]
            for n in names:
                if n.endswith(".lean"):
                    with open(os.path.join(top, n), encoding="utf-8") as f:
                        words.update(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", f.read()))
    # a qualified name is found when its last components are
    parts = set()
    for w in words:
        pieces = w.split(".")
        for i in range(len(pieces)):
            parts.add(".".join(pieces[i:]))
    return parts


def comments(text):
    """`text`'s comments, `--` and `/- … -/` (nested), every other character but newlines dropped."""
    out, depth, i = [], 0, 0
    for m in re.finditer(r'/-|-/|--|"|\n', text):
        if m.start() < i:
            continue
        tok = m.group()
        if depth:
            if tok == "\n" or tok == '"' or tok == "--":
                continue
            depth += 1 if tok == "/-" else -1
            if depth == 0:
                out.append(text[i:m.start()])
                i = m.end()
            continue
        if tok == "\n":
            out.append("\n")
        elif tok == "/-":
            depth, i = 1, m.end()
        elif tok == "--":
            end = text.find("\n", m.end())
            end = len(text) if end < 0 else end
            out.append(text[m.end():end])
            i = end
        elif tok == '"' and not (text[m.start() - 1:m.start()] == "'" and text[m.end():m.end() + 1] == "'"):
            j = m.end()
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append("\n" * text.count("\n", m.end(), j))
            i = j + 1
    if depth:
        out.append(text[i:])
    return "".join(out)


PATH = re.compile(r"`([A-Za-z0-9_.*{},~-]*/[A-Za-z0-9_.*{},/~-]*)`")
EXT = re.compile(r"\.(lean|md|py|rs|sh|toml|json|yml|tsv|txt|tex|lock|hex)$")
TOPS = {"scripts", "tests", "cli", "crates", "guests", "doc", ".", ".."}
PROVER_TREES = ("crates/stable_prover/", "crates/experimental_prover/")
# a commit's hash, or a port's source: the paragraph cites sources at that commit or in an older tree, which this
# tree need not hold
ELSEWHERE = re.compile(r"\b(?=[0-9a-f]*[a-f])(?=[0-9a-f]*[0-9])[0-9a-f]{7,40}\b|\b[Pp]orted from\b")
# the root folders of the dependencies' sources and of other repositories the comments cite
EXTERNAL = {"Init", "Lean", "Std", "Lake", "Mathlib", "Batteries", "CompPoly", "VCVio", "ArkLib", "Clean", "Cslib", "Leanth"}


def expand(path):
    """`path` with each `{a,b}` and `{0..3}` expanded; `None` for a placeholder (`{m}`)."""
    m = re.search(r"\{([^{}]*)\}", path)
    if not m:
        return [path]
    r = re.fullmatch(r"(\d+)\.\.(\d+)", m.group(1))
    if r:
        alts = [str(k) for k in range(int(r.group(1)), int(r.group(2)) + 1)]
    elif "," in m.group(1):
        alts = m.group(1).split(",")
    else:
        return None
    out = []
    for alt in alts:
        more = expand(path[:m.start()] + alt + path[m.end():])
        if more is None:
            return None
        out += more
    return out


def git_files(cwd, *args):
    return [p for p in subprocess.run(["git", "ls-files", "-co", "--exclude-standard", *args], cwd=cwd,
                                      capture_output=True, text=True, check=True).stdout.split("\n") if p]


def project_dirs():
    """The packages and their root folders (`Security`, `Guest`, `GuestTests`), relative to the repository."""
    found = []
    for project in PROJECTS:
        found.append(f"formal/{project}")
        for sub in ("", "/tests"):
            d = os.path.join(ROOT, project + sub)
            if os.path.isdir(d):
                found += [f"formal/{project}{sub}/{n}" for n in os.listdir(d) if n[:1].isupper() and os.path.isdir(os.path.join(d, n))]
    return found


def cited_paths(roots):
    """`(file, line, path)` for every path the comments of the projects' `.lean` files and `formal/*.md` cite."""
    for rel in git_files(ROOT, "--", *PROJECTS, "*.md"):
        if not (rel.endswith(".lean") or (rel.endswith(".md") and "/" not in rel)):
            continue
        path = os.path.join(ROOT, rel)
        if not os.path.exists(path):
            continue
        with open(path, encoding="utf-8") as f:
            text = f.read()
        if rel.endswith(".lean"):
            text = comments(text)
        lines = text.split("\n")
        start = 0  # the first line of the paragraph (a run of lines with text)
        for n, line in enumerate(lines, 1):
            if not line.strip():
                start = n
                continue
            if not PATH.search(line):
                continue
            end = next((k for k in range(n, len(lines)) if not lines[k].strip()), len(lines))
            if ELSEWHERE.search("\n".join(lines[start:end])):
                continue  # leanVM's sources at a named commit, or another tree's
            for cited in PATH.findall(line):
                head = cited.split("/")[0]
                if "://" in cited or head in EXTERNAL or not (EXT.search(cited.rstrip("/")) or head in HEADS or head in TOPS or head in roots):
                    continue
                yield path, n, cited


def check_paths():
    dirs = project_dirs()
    roots = {d.rsplit("/", 1)[1] for d in dirs}
    files = git_files(REPO)
    # every tracked file and folder, by each of its trailing parts (`leanvm/Security/LeanVm.lean`, `Security/LeanVm.lean`, …)
    tails = set()
    for f in files:
        parts = f.split("/")
        for i in range(len(parts)):
            for j in range(i + 1, len(parts) + 1):
                tails.add("/".join(parts[i:j]))
    missing = []
    for path, n, cited in cited_paths(roots):
        alts = expand(cited)
        if alts is None:
            continue
        here = os.path.relpath(os.path.dirname(path), REPO).split("/")
        anchors = ["/".join(here[:k]) for k in range(len(here), 0, -1)] + [""]
        places, found = set(), False
        for alt in alts:
            alt = alt.rstrip("/")
            if alt.startswith("."):  # from the citing file's folder or one above it, or a project
                tries = [os.path.normpath(os.path.join(a, alt)) for a in anchors + dirs]
                found = found or any(os.path.exists(os.path.join(REPO, t)) for t in tries)
                places.update(t + s for t in tries if not t.startswith("..") for s in ("", "/"))
                continue
            tries = [alt] + ([] if EXT.search(alt) else [alt + ".lean"])
            if alt.startswith("crates/"):
                tries += [tree + t[len("crates/"):] for tree in PROVER_TREES for t in tries]
            if "*" in alt:
                found = found or any(fnmatch.fnmatch(f, "*" + t) for f in files for t in tries)
            else:
                found = found or any(t in tails for t in tries)
            # git is asked about a `*` filled in: generated families are numbered, lettered or bare
            tries = [t.replace("*", fill) for t in tries for fill in ("0", "A", "")] if "*" in alt else tries
            places.update(f"{a}/{t}{s}".lstrip("/") for a in anchors + dirs for t in tries for s in ("", "/"))
        if not found:
            missing.append((path, n, cited, places))
    # a generated file, or one under `.lake/`, cited where it is written
    asked = sorted({p for *_, places in missing for p in places})
    ignored = set(subprocess.run(["git", "check-ignore", "--no-index", "--stdin"], cwd=REPO, input="\n".join(asked),
                                 capture_output=True, text=True).stdout.split("\n")) - {""}
    bad = 0
    for path, n, cited, places in missing:
        if not ignored.intersection(places):
            print(f"{os.path.relpath(path, ROOT)}:{n}: `{cited}` does not exist")
            bad += 1
    print(f"{bad} cited paths do not exist", file=sys.stderr)
    return 1 if bad else 0


def main():
    if sys.argv[1:] == ["--paths"]:
        sys.exit(check_paths())
    known = lean_words()
    missing = 0
    for path in docs(sys.argv[1:]):
        with open(path, encoding="utf-8") as f:
            for n, line in enumerate(f, 1):
                for name in CITED.findall(line):
                    if NOT_LEAN.search(name) or not LEANISH.search(name):
                        continue
                    if name in known or name.split(".")[-1] in known:
                        continue
                    print(f"{os.path.relpath(path, ROOT)}:{n}: `{name}`")
                    missing += 1
    print(f"{missing} cited names found in no Lean file", file=sys.stderr)


if __name__ == "__main__":
    main()
