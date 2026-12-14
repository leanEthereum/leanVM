#!/usr/bin/env python3
"""Check that `stack_offsets_x64`'s copy of the statement's `stackOffsets`, `log2Ceil` and `bitLength` is the
statement's text, that the copy holds nothing else but its guards, and that its guards hold the entry stub's case data.

  python3 -I tools/spec-copy-scan.py FORMAL_DIR

`stack_offsets_x64` requires Kraken alone, not `Statement`, so `StackOffsetsX64/StackOffsetsSpec.lean` restates
the three definitions, and its end theorems state the result of `stack_offsets` against them.

Every file is read with its comments blanked by `escape-scan.py`'s `strip_comments` (`--` to the end of the line,
`/- ... -/` nested, string, raw string and character literals and `«»` names kept as code), and then split into
top-level commands: a command starts at a command keyword (`def`, `end`, `open`, `#guard`, any `#` command, ...)
that is not part of a name, with the attributes (`@[...]`) and modifiers (`private`, `public`, ...) directly before
it, and runs to the next command's start, blank and unindented lines included, as Lean reads it. Doc comments
(`/-- ... -/`) and module docs (`/-! ... -/`) are blanked too: Lean parses no code in them, so they cannot change
what a definition computes, and the copy's describe its definitions in its own words. Lean ends a definition at
either, but each is followed by a command whose keyword starts one here, so blanking them moves no definition's
end, and a doc comment planted inside a definition makes it longer, not shorter, which can fail the comparison but
not hide text from it. A keyword inside a term (`open ... in`) also starts a command here, which fails the
comparison or the copy's command list below, never passes text unread.

Fails, listing each hit, on:

* a definition missing from `Statement/Keccak.lean` (`bitLength`, `log2Ceil`), from
  `Statement/Verifier/Layout.lean` (`stackOffsets`) or from the copy, or a copy whose command differs from the
  statement's, whitespace aside: the attributes and modifiers before its `def`, its header and its body to the next
  command.
* a name of the three declared more than once across `Statement/**/*.lean` (as a `def`, `abbrev`, `theorem`,
  `opaque`, `instance` or another declaration, with any modifiers, by its last component), or anywhere but in its
  file above: another declaration of the name could shadow the one compared.
* a command of the copy that is none of `module`, `@[expose] public section`, `namespace`, `end` or `open` of its
  namespace, the three definitions, each once, and a guard `#guard stackOffsets [input] == ([expected], log)` with
  nothing after it: anything else could change what the definitions or the guards mean.
* a case record of `stack_offsets_x64/replay/start-stack-table.S` (`.quad inputN, length, expectedN, log`) with at
  most 96 entries, the lengths that the proofs cover, or a case of `SMALL_CASES`, for which the copy holds no guard
  with the case's input, expected offsets and log size; or a guard that matches no such case. `replay.sh` checks the
  linked Rust's result against the stub's words, so those guards tie the copy to the native runs.
"""
import importlib.util
import os
import re
import sys

_spec = importlib.util.spec_from_file_location(
    "escape_scan", os.path.join(os.path.dirname(os.path.abspath(__file__)), "escape-scan.py"))
_escape_scan = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_escape_scan)
strip_comments = _escape_scan.strip_comments

STATEMENT = {
    "bitLength": "Statement/Keccak.lean",
    "log2Ceil": "Statement/Keccak.lean",
    "stackOffsets": "Statement/Verifier/Layout.lean",
}
COPY = "stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean"
NAMESPACE = "StackOffsetsX64.StackOffsetsSpec"
# The copy's commands besides its definitions and guards, whitespace normalized.
FRAME = {"module", "@[expose] public section", f"namespace {NAMESPACE}", f"end {NAMESPACE}", f"open {NAMESPACE}"}
STUB = "stack_offsets_x64/replay/start-stack-table.S"
MAX_LENGTH = 96
# Inputs that no stub case covers, with their results worked from the definition: one block of `2 ^ 1`, two equal
# blocks placed by index, a larger block placed before an earlier smaller one, and a total that is no power of two.
SMALL_CASES = {
    ((1,), (0,), 1),
    ((0, 0), (0, 1), 1),
    ((0, 1), (2, 0), 2),
    ((0, 0, 0), (0, 1, 2), 2),
}
GUARD = re.compile(r"#guard stackOffsets \[([^\]]*)\] == \(\[([^\]]*)\], (\d+)\)")
RECORD = re.compile(r"^\s+\.quad\s+(input\w+),\s*(\w+),\s*(expected\w+),\s*(\w+)\s*$")

DECLARATIONS = {"def", "theorem", "lemma", "abbrev", "opaque", "instance", "axiom", "example", "structure", "class",
                "inductive", "coinductive"}
MODIFIERS = {"private", "protected", "public", "noncomputable", "partial", "unsafe", "nonrec", "meta", "local",
             "scoped"}
KEYWORDS = DECLARATIONS | {
    "module", "import", "namespace", "section", "end", "open", "export", "variable", "universe", "set_option",
    "attribute", "mutual", "initialize", "builtin_initialize", "macro", "macro_rules", "syntax", "elab",
    "elab_rules", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "declare_syntax_cat"}
# An attribute's opening, or a word: a keyword, a `#` command (but `#v[`, a vector literal) or a name's component. A
# word directly after a name character or a `.` continues a name, as in `Nat.log2` or `x.end`.
WORD = re.compile(r"@\[|(?<![\w.'!?«»])#?[^\W\d][\w'!?]*")


def closing(code, i):
    """The index after the `]` that closes the bracket opened before `i`."""
    depth = 1
    while i < len(code) and depth:
        depth += {"[": 1, "]": -1}.get(code[i], 0)
        i += 1
    return i


def commands(code):
    """The top-level commands of `code`, its comments blanked, whitespace normalized."""
    starts, prefix, i = [], None, 0
    while (word := WORD.search(code, i)):
        i = word.end()
        if word.group() == "@[":
            i = closing(code, i)
            prefix = word.start() if prefix is None else prefix
        elif word.group() in MODIFIERS:
            prefix = word.start() if prefix is None else prefix
        else:
            if word.group() in KEYWORDS or word.group().startswith("#") and not code.startswith("[", i):
                starts.append(word.start() if prefix is None else prefix)
            prefix = None
    if prefix is not None:
        starts.append(prefix)
    bounds = zip([0] + starts, starts + [len(code)])
    return [text for text in (" ".join(code[a:b].split()) for a, b in bounds) if text]


def declared(command):
    """The name that `command` declares, if it is a declaration, else None."""
    i = 0
    while (word := WORD.match(command, i)) and (word.group() == "@[" or word.group() in MODIFIERS):
        i = closing(command, word.end()) if word.group() == "@[" else word.end()
        i += len(command[i:]) - len(command[i:].lstrip())
    header = re.match(r"(\w+) ([^\s(:{\[]+)", command[i:])
    return header.group(2) if header and header.group(1) in DECLARATIONS else None


def read(formal, path):
    with open(os.path.join(formal, path), encoding="utf-8") as f:
        return f.read()


def declarations(formal, name):
    """The files of `Statement/` that declare `name`, as its last component, once per declaration, as paths from
    `formal`."""
    found = []
    for root, _, files in os.walk(os.path.join(formal, "Statement")):
        for file in sorted(files):
            if file.endswith(".lean"):
                path = os.path.relpath(os.path.join(root, file), formal)
                for command in commands(strip_comments(read(formal, path))):
                    if (declared(command) or "").split(".")[-1] == name:
                        found.append(path)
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
    copy = commands(strip_comments(read(formal, COPY)))
    for name, path in STATEMENT.items():
        found = declarations(formal, name)
        if found != [path]:
            hits.append(f"Statement/: `{name}` is declared in {found or 'no file'}, not once in {path}")
        original = [c for c in commands(strip_comments(read(formal, path))) if declared(c) == name]
        copied = [c for c in copy if declared(c) == name]
        if not original:
            hits.append(f"{path}: no `def {name}`")
        elif len(copied) != 1:
            hits.append(f"{COPY}: {len(copied)} declarations of `{name}`, not one")
        elif original[0] != copied[0]:
            hits.append(f"{COPY}: `{name}` differs from {path}'s:\n"
                        f"  statement: {original[0]}\n  copy:      {copied[0]}")
    guards = set()
    for command in copy:
        guard = GUARD.fullmatch(command)
        if guard:
            guards.add((tuple(words(guard.group(1))), tuple(words(guard.group(2))), int(guard.group(3))))
        elif command not in FRAME and declared(command) not in STATEMENT:
            hits.append(f"{COPY}: a command that is no definition, guard or namespace command: {command[:100]}")
    try:
        cases = stub_cases(read(formal, STUB))
    except ValueError as error:
        hits.append(str(error))
        cases = set()
    if not cases:
        hits.append(f"{STUB}: no case record of at most {MAX_LENGTH} entries")
    cases |= SMALL_CASES
    for inputs, outputs, log in sorted(cases - guards):
        hits.append(f"{COPY}: no guard for the case of {len(inputs)} entries {list(inputs)[:6]}...")
    for inputs, outputs, log in sorted(guards - cases):
        hits.append(f"{COPY}: a guard that is no stub or small case: {list(inputs)[:6]}... of {len(inputs)} entries")
    for hit in hits:
        print(f"error: {hit}", file=sys.stderr)
    return 1 if hits else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(next(line for line in __doc__.splitlines() if "python3 -I" in line).strip(), file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
