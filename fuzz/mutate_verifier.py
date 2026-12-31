"""Mutants of the native verifiers for `mutants.sh`: one check disabled each.

    mutate_verifier.py list <repo>             one mutant per line: `<id>\t<file>:<line>\t<kind>\t<code>`
    mutate_verifier.py apply <repo> <id>       rewrite that mutant's file, by a rename (a hard-linked copy stays intact)

The checks are those of `crates/verifier/src` and leanPCS's verifier (`crates/lean_pcs/src` but its prover), outside
their tests. A `require(cond, error)` becomes `require(true, error)`; a block behind `transcript.checked()` (or
`self.checked`) is never entered, and one behind its negation always is.
"""

import os
import re
import sys

DIRS = ["crates/verifier/src", "crates/lean_pcs/src"]
SKIP = {"crates/lean_pcs/src/prover.rs"}


def sources(repo):
    for d in DIRS:
        for name in sorted(os.listdir(os.path.join(repo, d))):
            rel = f"{d}/{name}"
            if name.endswith(".rs") and rel not in SKIP:
                yield rel


def condition_end(text, start):
    """The index of the comma that ends a `require(` condition beginning at `start`, at bracket depth zero."""
    depth = 0
    for i in range(start, len(text)):
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "," and depth == 0:
            return i
    raise ValueError("unbalanced require(")


GUARDS = [
    (r"if transcript\.checked\(\)", "if false"),
    (r"if self\.checked\b", "if false"),
    (r"if !transcript\.checked\(\)", "if true"),
]


def mutants(repo):
    for rel in sources(repo):
        text = open(os.path.join(repo, rel)).read()
        # The tests close each file.
        limit = text.find("#[cfg(test)]\nmod tests {")
        limit = len(text) if limit < 0 else limit
        short = rel.removeprefix("crates/").replace("/src/", "/")
        for m in re.finditer(r"\brequire\(", text[:limit]):
            if text[: m.start()].rstrip().endswith("fn"):
                continue
            start = m.end()
            end = condition_end(text, start)
            line = text.count("\n", 0, m.start()) + 1
            yield (f"{short}:{line}:require", rel, line, (start, end, "true"))
        for pattern, replacement in GUARDS:
            for m in re.finditer(pattern, text[:limit]):
                line = text.count("\n", 0, m.start()) + 1
                yield (f"{short}:{line}:guard", rel, line, (m.start(), m.end(), replacement))


def main():
    command, repo = sys.argv[1], sys.argv[2]
    if command == "list":
        for ident, rel, line, _ in mutants(repo):
            code = open(os.path.join(repo, rel)).read().splitlines()[line - 1].strip()
            print(f"{ident}\t{rel}:{line}\t{ident.rsplit(':', 1)[1]}\t{code}")
    elif command == "apply":
        wanted = sys.argv[3]
        for ident, rel, _, (start, end, replacement) in mutants(repo):
            if ident == wanted:
                path = os.path.join(repo, rel)
                text = open(path).read()
                with open(path + ".mutant", "w") as f:
                    f.write(text[:start] + replacement + text[end:])
                os.replace(path + ".mutant", path)
                return
        sys.exit(f"no mutant {wanted}")


if __name__ == "__main__":
    main()
