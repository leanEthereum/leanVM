"""Mutants of the native checks for `mutants.sh`: one check disabled each.

    mutate_verifier.py list <repo> [subject]         one mutant per line: `<id>\t<file>:<line>\t<kind>\t<code>`
    mutate_verifier.py apply <repo> <id> [subject]   rewrite that mutant's file, by a rename (a hard-linked copy stays
                                                     intact)

The subjects: `verifier` (the default), the checks of `crates/verifier/src` and leanPCS's verifier (`crates/lean_pcs/src`
but its prover); `aggregation`, what `aggregate` and `AggregateProof::verify` check natively, and the claims' decoding.
Tests are left out. A `require(cond, error)` becomes `require(true, error)`; a block behind `transcript.checked()` (or
`self.checked`) is never entered, and one behind its negation always is; an `if cond { return Err(..)` (or `false`,
`None`) never returns; and each of a subject's named expressions becomes what passes.
"""

import os
import re
import sys

SUBJECTS = {
    "verifier": (["crates/verifier/src", "crates/lean_pcs/src"], {"crates/lean_pcs/src/prover.rs"}),
    "aggregation": (["crates/aggregation/src", "crates/claims/src"], {"crates/aggregation/src/tests.rs"}),
}

# Checks that are neither a `require` nor an early return: a file, the expression, and what passes.
NAMED = [
    ("crates/aggregation/src/proof.rs", "DeferredBytecodeClaim::recompute(self.defer.bytecode_point.clone()) == self.defer", "true"),
    ("crates/aggregation/src/hints.rs", "valid.then_some(hints)", "Some(hints)"),
]


def sources(repo, subject):
    dirs, skip = SUBJECTS[subject]
    for d in dirs:
        for name in sorted(os.listdir(os.path.join(repo, d))):
            rel = f"{d}/{name}"
            if name.endswith(".rs") and rel not in skip:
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

# `if cond {` whose block starts by returning a rejection; `cond` is group 1, with no brace, `;` or `let`.
EARLY = re.compile(r"\bif (?!let\b)([^{};]+?)\s*\{\s*return (?:Err\(|false\b|None\b)")


def mutants(repo, subject):
    for rel in sources(repo, subject):
        text = open(os.path.join(repo, rel)).read()
        # The tests close each file.
        limit = text.find("#[cfg(test)]\nmod tests {")
        limit = len(text) if limit < 0 else limit
        short = rel.removeprefix("crates/").replace("/src/", "/")
        line_of = lambda at: text.count("\n", 0, at) + 1
        for m in re.finditer(r"\brequire\(", text[:limit]):
            if text[: m.start()].rstrip().endswith("fn"):
                continue
            start = m.end()
            end = condition_end(text, start)
            yield (f"{short}:{line_of(m.start())}:require", rel, line_of(m.start()), (start, end, "true"))
        for pattern, replacement in GUARDS:
            for m in re.finditer(pattern, text[:limit]):
                yield (f"{short}:{line_of(m.start())}:guard", rel, line_of(m.start()), (m.start(), m.end(), replacement))
        for m in EARLY.finditer(text[:limit]):
            if "checked" in m.group(1):
                continue
            yield (f"{short}:{line_of(m.start())}:early", rel, line_of(m.start()), (m.start(1), m.end(1), "false"))
        for path, expression, replacement in NAMED:
            at = text.find(expression, 0, limit) if path == rel else -1
            if at >= 0:
                yield (f"{short}:{line_of(at)}:named", rel, line_of(at), (at, at + len(expression), replacement))


def main():
    command, repo = sys.argv[1], sys.argv[2]
    if command == "list":
        subject = sys.argv[3] if len(sys.argv) > 3 else "verifier"
        for ident, rel, line, _ in mutants(repo, subject):
            code = open(os.path.join(repo, rel)).read().splitlines()[line - 1].strip()
            print(f"{ident}\t{rel}:{line}\t{ident.rsplit(':', 1)[1]}\t{code}")
    elif command == "apply":
        wanted = sys.argv[3]
        subject = sys.argv[4] if len(sys.argv) > 4 else "verifier"
        for ident, rel, _, (start, end, replacement) in mutants(repo, subject):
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
