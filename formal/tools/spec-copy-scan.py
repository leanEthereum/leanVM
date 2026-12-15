#!/usr/bin/env python3
"""Check that `stack_offsets_x64`'s copy of the statement's `stackOffsets`, `log2Ceil` and `bitLength` holds those
three definitions, its namespace's commands and its guards, in that order and nothing else, and that its active guards
hold the entry stub's case data.

  python3 -I tools/spec-copy-scan.py FORMAL_DIR

`stack_offsets_x64` requires Kraken alone, not `Statement`, so `StackOffsetsX64/StackOffsetsSpec.lean` restates
the three definitions. That they mean what the statement's mean is `spec-copy-check.sh`'s check, which compares the
kernel declarations; this scan checks the copy's text around them, which that check does not read: the attributes and
commands that could change how the guards evaluate, and the guards.

The copy is read with `escape-scan.py`'s `read_lean`, which fails on a character that Lean and Python read differently
(a lone carriage return, another control character, a space other than ` `), and its comments are blanked by
`strip_comments` (`--` to the end of the line, `/- ... -/` nested, doc comments and module docs too, with string, raw
string and character literals and `«»` names kept as code). The rest is split into top-level commands: a command
starts at a command keyword (`def`, `end`, `open`, `#guard`, any `#` command, ...) that is not part of a name, with
the attributes (`@[...]`) and modifiers (`private`, `public`, ...) directly before it, and runs to the next command's
start, blank and unindented lines included, as Lean reads it. A keyword inside a term (`open ... in`) also starts a
command here, which fails the frame below, never passes text unread.

Fails, listing each hit, on:

* a character that Lean and Python read differently, on any line of the copy;
* commands of the copy other than, in this order: `module`, `@[expose] public section`,
  `namespace StackOffsetsX64.StackOffsetsSpec`, the definitions of `bitLength`, `log2Ceil` and `stackOffsets`, each
  starting `def` and its name with no attribute or modifier, `end` and `open` of the namespace, and one or more guards
  `#guard stackOffsets [input] == ([expected], log)` with nothing after them;
* in any `.lean` file of `stack_offsets_x64` (`.lake` aside), the copy included, a command or term that adds or
  extends syntax, runs code at elaboration or at import, or exports a name under another (`COMMANDS`: `macro_rules`,
  `macro`, `notation`, `syntax`, `elab`, `export`, `binder_predicate`, `meta`, `run_tac`, `by_elab`, `#eval`,
  `initialize`, ...), an import of Lean's own modules, or an attribute that registers an elaborator, a macro, a
  tactic, a delaborator, an unexpander or code run at import (`init`), or that changes how terms elaborate
  (`instance`, `default_instance`, `coe`, and the command `unif_hint`), also when written `«name»` (`ATTRIBUTES`),
  or a use of `IO.Process.exit` or `searchPathRef`, but the tactic macros of `TACTIC_MACROS`: such a command could
  make unchanged text elaborate to a wrapper in place of the copy's definitions, or run code in a check that imports
  the module (the replays' executables run every imported module's `[init]` code when they start).
  `spec-copy-check.sh` checks the same in the compiled modules that the end theorems import, and this scan, a defense
  in depth, the text of every module;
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
read_lean = _escape_scan.read_lean

COPY = "stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean"
NAMESPACE = "StackOffsetsX64.StackOffsetsSpec"
# The copy's commands before its guards, in order, whitespace normalized: each as it is shown, and the pattern that the
# whole command matches.
FRAME = [(command, re.compile(re.escape(command))) for command in
         ("module", "@[expose] public section", f"namespace {NAMESPACE}")] + \
        [(f"def {name} ...", re.compile(rf"def {name} .*")) for name in ("bitLength", "log2Ceil", "stackOffsets")] + \
        [(command, re.compile(re.escape(command))) for command in (f"end {NAMESPACE}", f"open {NAMESPACE}")]
PACKAGE = "stack_offsets_x64"
# The commands, modifiers and terms that add or extend syntax, run code at elaboration or at import (`meta`,
# `run_tac`, `by_elab`, `#eval`, `initialize`, ...), export a name under another, or import Lean's own modules, each a
# keyword, so no name spells it outside `«»`, which `strip_comments` blanks with the literals; and the names through
# which code run at import could end a check early or tell a check's run from its self-test's (`IO.Process.exit`,
# `searchPathRef`).
COMMANDS = re.compile(r"(?<![\w.'!?«»])(macro_rules|macro|notation|infixl|infixr|infix|prefix|postfix|syntax|"
                      r"declare_syntax_cat|elab_rules|elab|export|binder_predicate|meta|run_tac|by_elab|run_elab|"
                      r"run_meta|run_cmd|#eval|initialize|builtin_initialize|simproc|dsimproc|unif_hint|"
                      r"import\s+(?:all\s+)?Lean\b)(?![\w'!?«»])|"
                      r"(?<![\w'!?«»])((?:[\w']+\.)*(?:Process\.exit|searchPathRef))(?![\w'!?«»])")
# The attributes that register an elaborator, a macro, a tactic, a delaborator, an unexpander or code run at import
# (`init`), or that change how terms naming core or Kraken declarations elaborate (`instance`, `default_instance`,
# `coe`; an `instance` command for the package's own types stays), in `@[...]` or `attribute [...]`, read with each
# `«name»` as `name`.
ATTRIBUTES = re.compile(r"(?:@\[|attribute\s*\[)[^\]]*?(?<![\w.])(term_elab|command_elab|tactic|macro|delab|"
                        r"app_unexpander|init|builtin_\w+|instance|default_instance|coe)(?![\w'!?])")
# What each banned word does, for its hit.
EFFECTS = {
    **dict.fromkeys(("macro_rules", "macro", "notation", "infixl", "infixr", "infix", "prefix", "postfix", "syntax",
                     "declare_syntax_cat", "binder_predicate"), "adds or extends syntax"),
    **dict.fromkeys(("elab_rules", "elab", "meta", "run_tac", "by_elab", "run_elab", "run_meta", "run_cmd", "#eval",
                     "simproc", "dsimproc"), "runs code at elaboration"),
    **dict.fromkeys(("initialize", "builtin_initialize", "init"), "runs code when the module is imported"),
    **dict.fromkeys(("term_elab", "command_elab", "tactic", "delab", "app_unexpander"),
                    "registers an elaborator, a tactic or a pretty printer"),
    **dict.fromkeys(("instance", "default_instance", "coe", "unif_hint"),
                    "changes how terms that name other declarations elaborate"),
    "export": "exports a name under another",
}
# A tactic macro's header: its keyword, its arguments `name:category` and separators `"..."`, and `: tactic =>` closing
# the signature.
TACTIC_MACRO = re.compile(r'macro "(\w+) ?"(?: \w+:\w+(?::\w+)?| "[^"\n]*")* : tactic =>')
# The package's tactic macros, by file and keyword. Each adds a tactic under a keyword that no Lean, Std or Kraken
# syntax uses, so it changes how no existing text elaborates, and runs only in the proofs that call it; no file that
# holds one names `stackOffsets`, `log2Ceil` or `bitLength`. They package repeated proof steps: stepping a row
# (`row_step`, `body_step`, `sort_step`), unfolding an instruction's meaning (`interpret`, `interpret_address`,
# `addressing`, `normalize`), discharging a memory side condition (`address_bound`, `mem_present`, `mem_load`,
# `keep_loads`, `keep_bytes`, `keep_witness_loads`, `words_at`, `sort_store`), a placement from the stub's
# (`from_stub`), the file's lengths and slices (`file_lengths`, `file_slice`) and a sentinel check (`sentinel_check`).
TACTIC_MACROS = {
    ("StackOffsetsX64/Allocator.lean", "normalize"),
    ("StackOffsetsX64/MachineSteps.lean", "address_bound"),
    ("StackOffsetsX64/MachineSteps.lean", "addressing"),
    ("StackOffsetsX64/MachineSteps.lean", "body_step"),
    ("StackOffsetsX64/MachineSteps.lean", "interpret"),
    ("StackOffsetsX64/MachineSteps.lean", "interpret_address"),
    ("StackOffsetsX64/MachineSteps.lean", "keep_loads"),
    ("StackOffsetsX64/MachineSteps.lean", "mem_load"),
    ("StackOffsetsX64/MachineSteps.lean", "mem_present"),
    ("StackOffsetsX64/MachineSteps.lean", "row_step"),
    ("StackOffsetsX64/Program.lean", "from_stub"),
    ("StackOffsetsX64/RunImage.lean", "file_lengths"),
    ("StackOffsetsX64/RunImage.lean", "file_slice"),
    ("StackOffsetsX64/Singleton.lean", "keep_bytes"),
    ("StackOffsetsX64/Singleton.lean", "keep_witness_loads"),
    ("StackOffsetsX64/SortContracts.lean", "words_at"),
    ("StackOffsetsX64/SortEntry.lean", "sort_step"),
    ("StackOffsetsX64/SortEntry.lean", "sort_store"),
    ("StackOffsetsX64/StockRun.lean", "interpret"),
    ("StackOffsetsX64/StockRun.lean", "sentinel_check"),
}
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

MODIFIERS = {"private", "protected", "public", "noncomputable", "partial", "unsafe", "nonrec", "meta", "local",
             "scoped"}
KEYWORDS = {
    "def", "theorem", "lemma", "abbrev", "opaque", "instance", "axiom", "example", "structure", "class", "inductive",
    "coinductive", "module", "import", "namespace", "section", "end", "open", "export", "variable", "universe",
    "set_option", "attribute", "mutual", "initialize", "builtin_initialize", "macro", "macro_rules", "syntax", "elab",
    "elab_rules", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "declare_syntax_cat", "unif_hint",
    "add_decl_doc", "register_option", "binder_predicate"}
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


def syntax_hits(formal):
    """The commands of `COMMANDS` and the attributes of `ATTRIBUTES` in the package's `.lean` files that
    `TACTIC_MACROS` does not list. Characters that Lean and Python read differently are `escape-scan.py`'s to report,
    in these files."""
    hits = []
    top = os.path.join(formal, PACKAGE)
    for root, subdirs, files in os.walk(top):
        subdirs[:] = sorted(d for d in subdirs if d != ".lake")
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            path = os.path.join(root, name)
            rel = os.path.relpath(path, top).replace(os.sep, "/")
            text = read_lean(path)[0]
            stripped = strip_comments(text)
            unquoted = re.sub(r"«([^»\n]*)»", lambda q: f" {q.group(1)} ", stripped)
            blanked = strip_comments(text, literals=True)
            found = [(m.start(), m.group(1) or m.group(2)) for m in COMMANDS.finditer(blanked)] + \
                [(m.start(), m.group(1)) for m in ATTRIBUTES.finditer(unquoted)]
            for start, word in sorted(found):
                tactic = TACTIC_MACRO.match(stripped, start) if word == "macro" else None
                if tactic is None or (rel, tactic.group(1)) not in TACTIC_MACROS:
                    line = stripped.count("\n", 0, start) + 1
                    word = " ".join(word.split())
                    if word.startswith("import"):
                        effect = "imports Lean's own modules"
                    elif word.endswith(("Process.exit", "searchPathRef")):
                        effect = "can end a check early or tell a check from its self-test"
                    else:
                        effect = EFFECTS.get(word, EFFECTS["init"] if word.startswith("builtin_") else "")
                    hits.append(f"{PACKAGE}/{rel}:{line}: `{word}`, which {effect}")
    return hits


def words(items):
    return [int(x, 0) for x in items.replace(",", " ").split()]


def stub_cases(text):
    """The case records of at most `MAX_LENGTH` entries, as (input words, expected words, log size)."""
    labels, current = {}, None
    for line in text.split("\n"):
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
    for line in text.split("\n"):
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
    text, hits = read_lean(os.path.join(formal, COPY))
    copy = commands(strip_comments(text))
    hits += syntax_hits(formal)
    for position, (shown, expected) in enumerate(FRAME):
        command = copy[position] if position < len(copy) else ""
        if not expected.fullmatch(command):
            hits.append(f"{COPY}: command {position + 1} is not `{shown}`: {command[:100] or 'none'}")
    guards = set()
    for command in copy[len(FRAME):]:
        guard = GUARD.fullmatch(command)
        if guard:
            guards.add((tuple(words(guard.group(1))), tuple(words(guard.group(2))), int(guard.group(3))))
        else:
            hits.append(f"{COPY}: a command after the namespace that is no guard: {command[:100]}")
    try:
        with open(os.path.join(formal, STUB), encoding="utf-8", newline="") as f:
            cases = stub_cases(f.read())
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
