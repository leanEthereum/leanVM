#!/usr/bin/env python3
"""Check that `stack_offsets_x64`'s copy of the statement's `stackOffsets`, `log2Ceil` and `bitLength` is the
statement's text, and that its guards hold the entry stub's case data.

  python3 -I tools/spec-copy-scan.py FORMAL_DIR

`stack_offsets_x64` requires Kraken alone, not `Statement`, so `StackOffsetsX64/StackOffsetsSpec.lean` restates
the three definitions, and its end theorems state the result of `stack_offsets` against them. Fails, listing each
hit, on:

* a definition missing from `Statement/Keccak.lean` (`bitLength`, `log2Ceil`), from
  `Statement/Verifier/Layout.lean` (`stackOffsets`) or from the copy, or a copy whose text differs from the
  statement's, whitespace aside. A definition's text is the attribute lines (`@[...]`) directly above its `def`
  line, that line, and the indented lines after it.
* a name of the three declared more than once across `Statement/**/*.lean` (as a `def`, `abbrev`, `theorem`,
  `opaque` or `instance`, with any modifiers), or anywhere but in its file above: another declaration of the name
  could shadow the one compared.
* a case record of `stack_offsets_x64/replay/start-stack-table.S` (`.quad inputN, length, expectedN, log`) with at
  most 96 entries, the lengths that the proofs cover, for which the copy holds no
  `#guard stackOffsets [input] == ([expected], log)` with the record's first `length` input and expected words and
  its log size; or a guard of the copy that matches no such record. `replay.sh` checks the linked Rust's result
  against the same words, so the guards tie the copy to the native runs.
"""
import os
import re
import sys

STATEMENT = {
    "bitLength": "Statement/Keccak.lean",
    "log2Ceil": "Statement/Keccak.lean",
    "stackOffsets": "Statement/Verifier/Layout.lean",
}
COPY = "stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean"
STUB = "stack_offsets_x64/replay/start-stack-table.S"
MAX_LENGTH = 96
GUARD = re.compile(r"#guard stackOffsets \[([^\]]*)\] == \(\[([^\]]*)\], (\d+)\)")
RECORD = re.compile(r"^\s+\.quad\s+(input\w+),\s*(\w+),\s*(expected\w+),\s*(\w+)\s*$")


def definition(text, name):
    """The text of `def name`: the attribute lines directly above it, its first line and the indented lines after it,
    whitespace normalized, or None."""
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if re.match(rf"def {re.escape(name)}\b", line):
            start = i
            while start > 0 and lines[start - 1].lstrip().startswith("@["):
                start -= 1
            body = lines[start:i + 1]
            for rest in lines[i + 1:]:
                if not rest.strip() or not rest[0].isspace():
                    break
                body.append(rest)
            return " ".join(" ".join(body).split())
    return None


DECLARATION = r"^\s*((private|protected|noncomputable|partial|unsafe|@\[[^\]]*\])\s+)*(def|abbrev|theorem|opaque|instance)\s+"


def declarations(formal, name):
    """The files of `Statement/` that declare `name`, once per declaration, as paths from `formal`."""
    found = []
    for root, _, files in os.walk(os.path.join(formal, "Statement")):
        for file in sorted(files):
            if file.endswith(".lean"):
                path = os.path.join(root, file)
                with open(path, encoding="utf-8") as f:
                    for line in f:
                        if re.match(DECLARATION + re.escape(name) + r"\b", line):
                            found.append(os.path.relpath(path, formal))
    return found


def words(items):
    return [int(x, 0) for x in items.replace(",", " ").split()]


def stub_cases(text):
    """The case records of at most `MAX_LENGTH` entries, as (input words, expected words, log size), and the
    records' labels."""
    labels, current = {}, None
    for line in text.splitlines():
        label = re.match(r"^(\w+):\s*$", line)
        if label:
            current = label.group(1)
            labels[current] = []
            continue
        quad = re.match(r"^\s+\.quad\s+(.*)$", line)
        if quad and current is not None and not RECORD.match(line):
            labels[current] += [x.strip() for x in quad.group(1).split(",")]
        elif line.strip():
            current = None
    cases = set()
    for line in text.splitlines():
        record = RECORD.match(line)
        if not record:
            continue
        source, expected = record.group(1), record.group(3)
        length, log = int(record.group(2), 0), int(record.group(4), 0)
        if length > MAX_LENGTH:
            continue
        inputs = [int(x, 0) for x in labels.get(source, [])[:length]]
        outputs = [int(x, 0) for x in labels.get(expected, [])[:length]]
        if len(inputs) < length or len(outputs) < length:
            raise ValueError(f"{STUB}: {source} or {expected} holds fewer than {length} words")
        cases.add((tuple(inputs), tuple(outputs), log))
    return cases


def main(formal):
    hits = []

    def read(path):
        with open(os.path.join(formal, path), encoding="utf-8") as f:
            return f.read()

    copy = read(COPY)
    for name, path in STATEMENT.items():
        found = declarations(formal, name)
        if found != [path]:
            hits.append(f"Statement/: `{name}` is declared in {found or 'no file'}, not once in {path}")
        original, copied = definition(read(path), name), definition(copy, name)
        if original is None:
            hits.append(f"{path}: no `def {name}`")
        elif copied is None:
            hits.append(f"{COPY}: no `def {name}`")
        elif original != copied:
            hits.append(f"{COPY}: `{name}` differs from {path}'s:\n  statement: {original}\n  copy:      {copied}")
    try:
        cases = stub_cases(read(STUB))
    except ValueError as error:
        hits.append(str(error))
        cases = set()
    guards = {(tuple(words(a)), tuple(words(b)), int(c)) for a, b, c in GUARD.findall(" ".join(copy.split()))}
    for inputs, outputs, log in sorted(cases - guards):
        hits.append(f"{COPY}: no guard for the stub's case of {len(inputs)} entries {list(inputs)[:6]}...")
    for inputs, outputs, log in sorted(guards - cases):
        hits.append(f"{COPY}: a guard that is no stub case: {list(inputs)[:6]}... of {len(inputs)} entries")
    if not cases:
        hits.append(f"{STUB}: no case record of at most {MAX_LENGTH} entries")
    for hit in hits:
        print(f"error: {hit}", file=sys.stderr)
    return 1 if hits else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(next(line for line in __doc__.splitlines() if "python3 -I" in line).strip(), file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
