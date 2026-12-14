#!/usr/bin/env python3
"""Check that `Statement/Fast/` holds only proved `@[csimp]` fast forms of the statement's definitions.

  python3 -I tools/fast-scan.py DIR...

Each `.lean` file `X.lean` under the given directories may hold only a header (`module`, `import`,
`public import`), comments and docstrings, and one `namespace LeanVM.Fast.X` ... `end LeanVM.Fast.X`
holding `section` ... `end` (`@[expose] public section` included), `open` of names only, `variable`, and
`def`, `theorem`, `private def` and `private theorem`, with their `where`, `termination_by`,
`decreasing_by` and match arms `|` in the first column. So every declaration's name is under
`LeanVM.Fast.X`, where no name the statement resolves can be captured. Fails, listing each hit as
`file:line: text`, on:

* a word that declares or changes anything else, searched in the raw text, comments included, so that
  no reading of a file's tokens can hide it: `instance`, `notation`, `infix`, `infixl`, `infixr`,
  `prefix`, `postfix`, `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `set_option`,
  `attribute`, `local`, `scoped`, `deriving`, `abbrev`, `reducible`, `irreducible`, `initialize`,
  `run_cmd`, `opaque`, `axiom`, `unsafe`, `partial`, `noncomputable`, `structure`, `inductive`, `class`,
  `extern`, `implemented_by`, `export`, `_root_`, and a `#` command (`#eval`; `#v[` and `#[` are terms);
* an attribute `@[...]` anywhere in the raw text, however it spans lines, with an entry outside `csimp`,
  `inline`, `specialize`, `expose` and `simp`;
* with comments removed (as `escape-scan.py` does), any other command at any indentation and at any
  place in a line (`example`, `universe`, `mutual`, `unif_hint`, `declare_syntax_cat`, `include`,
  `meta`, `protected`, `register_...`, `builtin_...`, `declare_...`, ...), and the commands above
  (`def`, `theorem`, `namespace`, `section`, `end`, `open`, `variable`, `import`, `public`,
  `private`) anywhere but at the start of a line in the first column;
* a line in the first column that is none of the above, an `open` with more than names (`open X in`,
  `hiding`, `renaming`, a list), a line that starts with `in` (an `open ... in` split over lines), an
  `in` in an `open`, `variable` or `section` line, a `namespace` other than `LeanVM.Fast.X` or a second
  one, a declaration, `open` or `variable` outside it, an `end` that closes nothing or names another
  scope, and a scope left open;
* as `escape-scan.py`'s `read_lean` reads the file, with no newline translation: a line that holds a
  character that Lean and the scans can read differently, such as a lone carriage return, and a byte
  that is not valid UTF-8.

The CI (`.github/workflows/lean.yml`) and `check-all.sh` both run it.
"""
import importlib.util
import os
import re
import sys

spec = importlib.util.spec_from_file_location(
    "escape_scan", os.path.join(os.path.dirname(os.path.abspath(__file__)), "escape-scan.py"))
escape_scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(escape_scan)

FORBIDDEN = re.compile(
    r"\b(?:instance|notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules"
    r"|set_option|attribute|local|scoped|deriving|abbrev|reducible|irreducible|initialize|run_cmd|opaque"
    r"|axiom|unsafe|partial|noncomputable|structure|inductive|class|extern|implemented_by|export)\b"
    r"|_root_|#(?!v\[)[A-Za-z_]")
ATTRIBUTES = {"csimp", "inline", "specialize", "expose", "simp"}
# Commands, and modifiers that start one, that a fast form never needs, wherever they stand.
OTHER_COMMANDS = re.compile(
    r"example|universe|mutual|include|omit|meta|protected|nonrec|unif_hint|add_decl_doc|binder_predicate"
    r"|seal|unseal|simproc|dsimproc|grind_pattern|init_quot|run_elab|run_meta|prelude|coinductive"
    r"|recommended_spelling|tactic_extension|(?:register|builtin|declare)_\w+")
# Commands allowed only where they start a line in the first column.
LEADING = {"module", "import", "public", "private", "namespace", "section", "end", "open", "variable",
           "def", "theorem"}
NAME = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
TOKEN = re.compile(NAME)
ATTRS = r"(?:@\[[^\]\n]*\]\s*)*"
# A line's own leading command, after its attributes and modifier.
LEAD = re.compile(ATTRS + r"(?:(?:private|public)\s+)?(?:" + "|".join(sorted(LEADING)) + r")\b")
DECL = re.compile(ATTRS + r"(?:private\s+)?(?:def|theorem)\s+(" + NAME + r")(?=[\s:({\[⦃]|$)")
TAIL = re.compile(r"(?:where|termination_by|decreasing_by)\b.*|\|.*")


def attribute_hits(text: str) -> list[int]:
    """The offsets of the attributes `@[...]` with an entry outside `ATTRIBUTES`, brackets matched."""
    bad = []
    for m in re.finditer(r"@\[", text):
        depth, i = 1, m.end()
        while i < len(text) and depth:
            depth += {"[": 1, "]": -1}.get(text[i], 0)
            i += 1
        if depth:
            bad.append(m.start())
            continue
        body, parts, depth, start = text[m.end():i - 1], [], 0, 0
        for j, c in enumerate(body):
            depth += {"[": 1, "]": -1, "(": 1, ")": -1}.get(c, 0)
            if c == "," and depth == 0:
                parts.append(body[start:j])
                start = j + 1
        parts.append(body[start:])
        if not all(p.split()[0] in ATTRIBUTES if p.split() else False for p in parts):
            bad.append(m.start())
    return bad


def scan(path: str) -> list[str]:
    text, hits = escape_scan.read_lean(path)
    original = text.split("\n")
    seen = set()

    def hit(k: int, why: str = "") -> None:
        if k not in seen:
            seen.add(k)
            hits.append(f"{path}:{k + 1}: {original[k].strip()}" + (f" ({why})" if why else ""))

    for m in FORBIDDEN.finditer(text):
        hit(text.count("\n", 0, m.start()))
    for start in attribute_hits(text):
        hit(text.count("\n", 0, start), "an attribute outside " + ", ".join(sorted(ATTRIBUTES)))

    expected = "LeanVM.Fast." + os.path.splitext(os.path.basename(path))[0]
    scopes: list[tuple[str, str]] = []  # ("namespace" | "section", name)
    namespaced = False
    code = escape_scan.strip_comments(text).split("\n")
    for k, line in enumerate(code):
        if not line.strip():
            continue
        tokens = [m for m in TOKEN.finditer(line) if m.start() == 0 or line[m.start() - 1] != "."]
        indented = line[0].isspace()
        lead = 0 if indented else (m.end() if (m := LEAD.match(line)) else 0)
        # every command but the line's own leading one
        for t in tokens:
            word = t.group(0)
            if OTHER_COMMANDS.fullmatch(word):
                hit(k, f"the command `{word}`")
            elif word in LEADING and t.start() >= lead:
                hit(k, f"`{word}` not at the start of a line")
        if tokens and tokens[0].group(0) == "in" and not line[:tokens[0].start()].strip():
            hit(k, "a line that starts with `in`")
        if indented:
            continue
        s = line.strip()
        inside = bool(scopes) and scopes[0] == ("namespace", expected)
        if s == "module" or re.fullmatch(r"(?:public\s+)?import\s+" + NAME, s):
            if scopes or namespaced:
                hit(k, "a header line after the namespace")
        elif m := re.fullmatch(r"namespace\s+(" + NAME + ")", s):
            if namespaced or scopes or m.group(1) != expected:
                hit(k, f"the one namespace is `{expected}`")
            namespaced = True
            scopes.append(("namespace", m.group(1)))
        elif m := re.fullmatch(r"(?:@\[expose\]\s+public\s+section|section(?:\s+(" + NAME + "))?)", s):
            if not inside:
                hit(k, f"a section outside `{expected}`")
            scopes.append(("section", m.group(1) or ""))
        elif m := re.fullmatch(r"end(?:\s+(" + NAME + "))?", s):
            name = m.group(1) or ""
            if not scopes or scopes[-1][1] != name:
                hit(k, "an `end` that closes no scope of that name")
            else:
                scopes.pop()
        elif re.match(r"open\b", s):
            if not re.fullmatch(r"open(?:\s+" + NAME + ")+", s) or re.search(r"\b(?:in|hiding|renaming)\b", s):
                hit(k, "an `open` of more than names")
            elif not inside:
                hit(k, f"an `open` outside `{expected}`")
        elif re.match(r"variable\b", s):
            if re.search(r"(?<![.\w])in\b", s):
                hit(k, "`variable ... in`")
            elif not inside:
                hit(k, f"a `variable` outside `{expected}`")
        elif DECL.match(s):
            if not inside:
                hit(k, f"a declaration outside `{expected}`")
        elif re.fullmatch(r"(?:@\[[^\]\n]*\]\s*)+", s) or TAIL.fullmatch(s):
            pass
        else:
            hit(k, "not a fast form's command")
    if scopes:
        hits.append(f"{path}: `{scopes[-1][1] or 'section'}` is not closed")
    if not namespaced:
        hits.append(f"{path}: no `namespace {expected}`")
    return hits


def main(dirs: list[str]) -> int:
    if not dirs:
        print(__doc__, file=sys.stderr)
        return 2
    hits, files = [], 0
    for d in dirs:
        for root, subdirs, names in os.walk(d):
            subdirs[:] = sorted(s for s in subdirs if s != ".lake")
            for name in sorted(names):
                if name.endswith(".lean"):
                    files += 1
                    hits += scan(os.path.join(root, name))
    if not files:
        hits.append("no `.lean` file")
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} item(s) in `Statement/Fast/` that are not a proved fast form, or line(s) that "
              "Lean and the scans can read differently", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
