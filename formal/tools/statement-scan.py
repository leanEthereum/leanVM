#!/usr/bin/env python3
"""Check inter-project Lake layering, statement-only import boundaries, and CODEOWNERS coverage under `formal/`.

  python3 -I formal/tools/statement-scan.py [--codeowners PATH] [--list-closure] FORMAL_DIR

Four checks, using a real Lean header parser (skipping `--` and nested `/- ... -/` comments, with
string, raw string and character literals read as code, by `escape-scan.py`'s `strip_comments`):

1. Lake project layering: a project is a directory `FORMAL_DIR/P` or `FORMAL_DIR/G/P` (`G` in `GROUPS`)
   with a `lakefile.toml`, named by its path from `FORMAL_DIR`. A module belongs to the project that holds
   its file (the projects of `BASES` name theirs from `FORMAL_DIR`, `Bridge/Elf/Infix.lean` being
   `Bridge.Elf.Infix`, the others from their own directory), and a module with no file to the one project
   whose libraries or executables declare its root, if only one does. Fails if two projects hold a file of
   the same module, if a local `[[require]]` path names no project, or if a `.lean` file under `P` imports a
   module of a project that `P` does not transitively require.

2. Statement-only import fence: reads every file of `FORMAL_DIR/Spec/`, `FORMAL_DIR/Security/` and
   `FORMAL_DIR/Bridge/` (`BASES`), every `Statement/` directory at any depth of another project, and every
   `<project>/<Root>/Statement.lean` file, except the proof modules named so that `NOT_STATEMENTS` lists.
   Fails on an import of a module whose name holds `«»`, anywhere in the closure: a quoted name can spell
   a module that the fence allows by its prefix but whose file the closure walk does not find. The closure
   walk stops at the modules of `BASES`, each fenced on its own.
   - `Spec/` may import only `Std.Data.HashMap` and `Spec.*`, and `import all` only `Spec.Data.*`.
   - `Security/` may import only `Std.Data.HashMap`, `Spec.*` and `Security.*`, and no `import all`.
   - `Bridge/`, the machine code's statements and what they read, may import only `Init`, `Mathlib`, `Kraken`
     (`BRIDGE_ROOTS`), `Spec.*`, and of its own modules the statements
     (`Bridge.{Sphincs,Xmss,Vm,Prover}Asm.Statement.*`, `Bridge.ProverAsm.StatementX64.*`),
     the ELF host and layout, the signature's layout and the leanVM verifier's caller contract, prepared program,
     memory predicates and `.rodata` labels (`BRIDGE_MODS`, each named) and the ingested assembly
     (`BRIDGE_CODE`). Its ingested assembly and its assembly ingestion (`BRIDGE_INGEST`) may also import the
     ingestion, `Lean` and `Batteries`. Never `Std`, and no `import all`.
   - Any other per-project `<Root>/Statement/` may import only `Mathlib`, `VCVio`, `CompPoly`, `Spec`,
     and `<Root>.Statement.*`.
   The bodies of `Spec/`, `Security/` and the rest of `Bridge/` hold no `sorry`, `admit` or `axiom`; those
   of every `Statement/` directory and `<Root>/Statement.lean` no `theorem` or `lemma` either.

3. Soundness without the honest prover: the import closure of each module of `SOUNDNESS` holds no honest prover
   (`Spec.Prover.*`, `Spec.Guest.Prover`), and each has a file.

4. CODEOWNERS coverage (when `--codeowners PATH` is passed): checks that every file of the projects in
   `CODEOWNED` (`formal/Bridge/`: its modules, its lakefile and manifest, the pinned assembly, its hashes and
   its sources) and the root witnesses of their statements (each other project's `<Root>.lean` and
   `<Root>/*.lean` for a root `<Root>/Statement/`, and `<Root>/<Block>/*.lean` for each directory
   `<Root>/Statement/<Block>/`) is matched by a rule with at least one owner, each owner
   an `@user` or `@org/team` (using last-match-wins GitHub CODEOWNERS semantics). Files of other projects
   need no owner. The CODEOWNERS file is split into lines at `\n` only, and fails on any `\r`.

Every file is read through `escape-scan.py`'s `read_lean`, with no newline translation: each check also
fails on a line that holds a character that Lean (or GitHub, for CODEOWNERS) and the scans can read
differently, such as a lone carriage return, and on a byte that is not valid UTF-8.
"""

import importlib.util
import os
import re
import sys
import tomllib

_spec = importlib.util.spec_from_file_location(
    "escape_scan", os.path.join(os.path.dirname(os.path.abspath(__file__)), "escape-scan.py"))
_escape_scan = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_escape_scan)
strip_comments = _escape_scan.strip_comments
read_lean = _escape_scan.read_lean

# The folders whose subdirectories are projects; none is a project itself.
GROUPS = ("Proofs",)
# The statement's projects, each fenced as a whole, its modules named from `FORMAL_DIR` (`srcDir = ".."`): what
# an implementation computes, what is proved of it, and the machine code's statements with what they read.
BASES = ("Spec", "Security", "Bridge")
# The projects whose files, statements' root witnesses and pinned assembly hashes CODEOWNERS must cover
# (`--codeowners`): the machine code's statements.
CODEOWNED = ("Bridge",)
# The roots `Bridge/` may import beside `Spec`.
BRIDGE_ROOTS = {"Init", "Mathlib", "Kraken"}
# The modules of `Bridge/` that it may import, beside its statements (`BRIDGE_STATEMENTS`) and its ingested assembly
# (`BRIDGE_CODE`): the ELF host and layout, the signature's layout, the leanVM verifier's caller contract, prepared
# program and memory predicates, and the `.rodata` labels.
BRIDGE_MODS = {
    "Bridge.Elf.ReadRegions",
    "Bridge.Elf.ElfWitness",
    "Bridge.Elf.Binary.Elf64",
    "Bridge.Elf.Binary.DecodeArm",
    "Bridge.Elf.Binary.DecodeX64",
    "Bridge.Elf.X64.Host",
    "Bridge.Elf.X64.Basic",
    "Bridge.Elf.X64.Data",
    "Bridge.Elf.X64.Spec.Mem",
    "Bridge.Elf.X64.Spec.Got",
    "Bridge.Elf.X64.BinaryBridge",
    "Bridge.Elf.Arm.Host",
    "Bridge.Elf.Arm.Basic",
    "Bridge.Elf.Arm.Data",
    "Bridge.Elf.Arm.Spec.Mem",
    "Bridge.Elf.Arm.BinaryBridge",
    "Bridge.Elf.Infix",
    "Bridge.Native.Sphincs.Layout",
    "Bridge.NativeRustcX64.Rodata.Names",
    "Bridge.NativeRustcArm.Rodata.Names",
    "Bridge.NativeVm.Entry",
    "Bridge.NativeVm.Entry.Data",
    "Bridge.NativeVm.Model.Field.ScaledParams",
    "Bridge.NativeVm.Model.Program.Prepare",
    "Bridge.NativeVm.Transcript.Layout",
    "Bridge.NativeRustcVm.Mem.Basic",
    "Bridge.NativeRustcVmX64.Rodata.Names",
    "Bridge.NativeRustcVmArm.Rodata.Names",
}
# The statements, by prefix.
BRIDGE_STATEMENTS = (
    "Bridge.SphincsAsm.Statement.",
    "Bridge.XmssAsm.Statement.",
    "Bridge.VmAsm.Statement.",
    "Bridge.ProverAsm.Statement.",
    # The prover pin's inventory, apart from `Statement/` as it imports every ingested function.
    "Bridge.ProverAsm.StatementX64.",
)
# The ingested assembly, by prefix.
BRIDGE_CODE = (
    "Bridge.NativeRustcX64.Code.",
    "Bridge.NativeRustcArm.Code.",
    "Bridge.NativeRustcX64.Wrapper.Code.",
    "Bridge.NativeRustcArm.Wrapper.Code.",
    "Bridge.NativeRustcVmX64.Code.",
    "Bridge.NativeRustcVmArm.Code.",
    "Bridge.ProverX64V3Clmul.Code.",
    "Bridge.NativeRustcProverX64.Transcript.Code.",
    "Bridge.NativeRustcProverArm.Transcript.Code.",
)
# The assembly ingestion, and the roots it needs for its elaborators: imported only from the ingested assembly
# and from the ingestion. `Parts` is the prover pin's `wrappers.sh` script that asks the ingestion how it splits
# each function.
BRIDGE_INGEST = {
    "Bridge.RustcIngest.Core",
    "Bridge.RustcIngest.Command",
    "Bridge.RustcIngest.X64",
    "Bridge.RustcIngest.X64Cut",
    "Bridge.RustcIngest.Arm",
    "Bridge.rustc_prover.ingest.Parts",
}
BRIDGE_INGEST_ROOTS = {"Lean", "Batteries"}

# Proof modules named `Statement`, by path from `FORMAL_DIR`, which the fence does not read: the
# statements they state are in `FORMAL_DIR/Spec/` and `FORMAL_DIR/Security/`.
NOT_STATEMENTS = {
    "Proofs/lean_vm/tests/LeanVMTests/Statement",
}

# A dotted name, each component plain or in `«»` (`NativeRustcX64.Code.«Evil»`).
IDENT = re.compile(
    r"(?:«[^»]*»|[^\s.«»/()\[\]{},:;\-][^\s.«»/()\[\]{},:;]*)"
    r"(?:\.(?:«[^»]*»|[^\s.«»/()\[\]{},:;]+))*"
)
HEADER_WORDS = {"module", "prelude", "public", "private", "meta", "all"}

FORBIDDEN_STMT_BODY_BASE = re.compile(r"\b(?:sorry|sorryAx|admit|admitGoal)\b|(?<![.«`'])\baxiom\b(?!['?!])")
FORBIDDEN_STMT_BODY_PROJ = re.compile(
    r"\b(?:sorry|sorryAx|admit|admitGoal|theorem|lemma)\b|(?<![.«`'])\baxiom\b(?!['?!])"
)

BASE_STATEMENT_ROOTS = {"Mathlib", "VCVio", "CompPoly", "Spec", "Init"}
# The soundness statements, whose import closure holds no honest prover (`Spec.Prover.*`, `Spec.Guest.Prover`).
SOUNDNESS = ("Security.LeanVmSoundness", "Security.CostMachine", "Security.GuestSoundness")


def projects(formal: str) -> list[str]:
    """Each project's path from `FORMAL_DIR`: `P` not in `GROUPS`, or `G/P` for `G` in `GROUPS`, with a
    `lakefile.toml`."""
    found = []
    for d in sorted(os.listdir(formal)):
        if d in GROUPS and os.path.isdir(os.path.join(formal, d)):
            found += [f"{d}/{e}" for e in sorted(os.listdir(os.path.join(formal, d)))]
        else:
            found.append(d)
    return [p for p in found if os.path.isfile(os.path.join(formal, p, "lakefile.toml"))]


def first(name: str) -> str:
    name = name.strip()
    if name.startswith("«"):
        return name[1 : name.index("»")]
    return name.split(".")[0]


def read_lakefiles(formal: str) -> tuple[dict[str, set[str]], dict[str, set[str]], list[str]]:
    """The projects declaring each module root, each project's transitive requirements, and the requirements
    by path that name no project."""
    names = projects(formal)
    declared: dict[str, set[str]] = {}
    direct: dict[str, set[str]] = {}
    hits: list[str] = []
    for p in names:
        path = os.path.join(formal, p, "lakefile.toml")
        with open(path, "rb") as f:
            doc = tomllib.load(f)
        roots = set()
        for lib in doc.get("lean_lib", []):
            for r in lib.get("roots", [lib["name"]] if "globs" not in lib else []):
                roots.add(first(r))
            for g in lib.get("globs", []):
                roots.add(first(g))
        for exe in doc.get("lean_exe", []):
            roots.add(first(exe.get("root", exe["name"])))
        for r in roots:
            declared.setdefault(r, set()).add(p)
        direct[p] = set()
        for req in doc.get("require", []):
            if "path" not in req:
                continue
            q = os.path.relpath(os.path.normpath(os.path.join(formal, p, req["path"])), formal).replace(os.sep, "/")
            if q in names:
                direct[p].add(q)
            else:
                hits.append(f"{path}: `require` {req['name']!r} at {req['path']!r} names no project")
    closure: dict[str, set[str]] = {}

    def reach(p: str) -> set[str]:
        if p not in closure:
            closure[p] = {p}
            for q in direct[p]:
                closure[p] |= reach(q)
        return closure[p]

    for p in names:
        reach(p)
    return declared, closure, hits


def parse_header(code: str) -> tuple[list[tuple[int, str, bool]], int]:
    imports: list[tuple[int, str, bool]] = []
    pos, n, expect_name, saw_all = 0, len(code), False, False
    while True:
        while pos < n and code[pos].isspace():
            pos += 1
        if pos >= n:
            return imports, n
        m = IDENT.match(code, pos)
        if not m:
            return imports, pos
        word = m.group(0)
        if expect_name:
            if word == "all":
                saw_all = True
            else:
                imports.append((code.count("\n", 0, pos) + 1, word, saw_all))
                expect_name = False
                saw_all = False
        elif word == "import":
            expect_name = True
            saw_all = False
        elif word not in HEADER_WORDS:
            return imports, pos
        pos = m.end()
        if pos >= n:
            return imports, n


def header_imports_and_body(path: str) -> tuple[list[tuple[int, str, bool]], str, int, list[str]]:
    """The header's imports, the body after it and its first line, and the hits of `escape-scan.py`'s `read_lean`: the
    lines with a character that Lean and the scans read differently, and a byte that is not valid UTF-8."""
    text, unsafe = read_lean(path)
    stripped = strip_comments(text)
    imports, body_pos = parse_header(stripped)
    body_line = stripped.count("\n", 0, body_pos) + 1
    return imports, stripped[body_pos:], body_line, unsafe


def header_imports(path: str) -> tuple[list[tuple[int, str, bool]], list[str]]:
    imports, _, _, unsafe = header_imports_and_body(path)
    return imports, unsafe


def lean_files(top: str):
    for dirpath, dirnames, filenames in os.walk(top):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for name in sorted(filenames):
            if name.endswith(".lean") and name != "lakefile.lean":
                yield os.path.join(dirpath, name)


def allowed_in_bridge(src: str, module: str) -> bool:
    """Whether the module `src` of `Bridge/` may import `module`. The ingested assembly is the modules of
    `BRIDGE_CODE` and those that import them all (`Bridge.NativeRustcX64.Code`)."""
    if first(module) in BRIDGE_ROOTS or module.startswith(("Spec.",) + BRIDGE_STATEMENTS):
        return True
    if module in BRIDGE_MODS or module.startswith(BRIDGE_CODE):
        return True
    ingests = src in BRIDGE_INGEST or f"{src}.".startswith(BRIDGE_CODE)
    return ingests and (module in BRIDGE_INGEST or first(module) in BRIDGE_INGEST_ROOTS)


def allowed_in_statement(project: str, root: str, module: str, is_all: bool) -> bool:
    parts = module.split(".")
    mod_root = parts[0]
    if project == "Spec":
        if is_all:
            return module.startswith("Spec.Data.")
        return module == "Std.Data.HashMap" or module.startswith("Spec.")
    if is_all:
        return False
    if project == "Security":
        return module == "Std.Data.HashMap" or module.startswith(("Spec.", "Security."))
    if mod_root in BASE_STATEMENT_ROOTS:
        return True
    return len(parts) >= 3 and parts[0] == root and parts[1] == "Statement"


def module_name(formal: str, p: str, path: str) -> str:
    top = formal if p in BASES else os.path.join(formal, p)
    return os.path.splitext(os.path.relpath(path, top))[0].replace(os.sep, ".")


def build_module_index(formal: str) -> tuple[dict[str, tuple[str, str]], list[str]]:
    """Each module with a file, with its file and project; and a module whose file two projects hold."""
    index: dict[str, tuple[str, str]] = {}
    hits: list[str] = []
    for p in projects(formal):
        for path in lean_files(os.path.join(formal, p)):
            mod = module_name(formal, p, path)
            if mod in index and index[mod][1] != p:
                hits.append(f"{path}: module `{mod}` is also a file of `{index[mod][1]}`")
            index.setdefault(mod, (path, p))
    return index, hits


def _glob_to_regex(pat: str) -> re.Pattern[str]:
    """Translate a GitHub CODEOWNERS path pattern to a regex over repo-relative `/` paths."""
    trailing_slash = pat.endswith("/")
    body = pat.rstrip("/")
    anchored = body.startswith("/") or ("/" in body)
    if body.startswith("/"):
        body = body[1:]
    out: list[str] = []
    i, n = 0, len(body)
    while i < n:
        if body[i : i + 2] == "**":
            if i + 2 < n and body[i + 2] == "/":
                out.append("(?:.*/)?")
                i += 3
            else:
                out.append(".*")
                i += 2
        elif body[i] == "*":
            out.append("[^/]*")
            i += 1
        elif body[i] == "?":
            out.append("[^/]")
            i += 1
        else:
            out.append(re.escape(body[i]))
            i += 1
    expr = "".join(out)
    if anchored:
        full = f"^{expr}/.+$" if trailing_slash else f"^{expr}$"
    else:
        full = f"^(?:.*/)?{expr}/.+$" if trailing_slash else f"^(?:.*/)?{expr}$"
    return re.compile(full)


def parse_codeowners(path: str) -> tuple[list[tuple[re.Pattern[str], list[str]]], list[str]]:
    """The rules of the CODEOWNERS file `path`, and `read_lean`'s hits on it."""
    rules: list[tuple[re.Pattern[str], list[str]]] = []
    text, hits = read_lean(path, "GitHub")
    for raw in text.split("\n"):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        pat = parts[0]
        clean_owners: list[str] = []
        for tok in parts[1:]:
            if tok.startswith("#"):
                break
            clean_owners.append(tok)
        rules.append((_glob_to_regex(pat), clean_owners))
    return rules, hits


def codeowners_for(rel_path: str, rules: list[tuple[re.Pattern[str], list[str]]]) -> list[str]:
    """Last matching rule wins, matching GitHub CODEOWNERS semantics."""
    matched: list[str] = []
    for rx, owners in rules:
        if rx.match(rel_path):
            matched = owners
    return matched


def statement_files(formal: str, p: str, p_dir: str) -> list[tuple[str, str]]:
    """The statement files of project `p`, each with its root (the first component of its path in
    `p`): all of a project of `BASES`; elsewhere each file under a `Statement/` directory at any depth,
    and each `<Root>/Statement.lean`, except those under a path in `NOT_STATEMENTS`."""
    if p in BASES:
        return [(os.path.relpath(path, p_dir).split(os.sep)[0], path) for path in lean_files(p_dir)]
    found: list[tuple[str, str]] = []
    for dirpath, dirnames, filenames in os.walk(p_dir):
        dirnames[:] = sorted(
            d for d in dirnames
            if d != ".lake" and rel_to(formal, os.path.join(dirpath, d)) not in NOT_STATEMENTS
        )
        rel = os.path.relpath(dirpath, p_dir)
        parts = [] if rel == "." else rel.split(os.sep)
        if parts and parts[-1] == "Statement":
            found += [(parts[0], path) for path in lean_files(dirpath)]
            dirnames[:] = []
        elif len(parts) == 1 and "Statement.lean" in filenames:
            path = os.path.join(dirpath, "Statement.lean")
            if rel_to(formal, path) not in NOT_STATEMENTS:
                found.append((parts[0], path))
    return found


def in_statement_dir(path: str) -> bool:
    """Whether `path` is under a `Statement/` directory or is a `Statement.lean`."""
    return "Statement" in os.path.normpath(path).split(os.sep)[:-1] or os.path.basename(path) == "Statement.lean"


def statement_roots(formal: str, p: str) -> set[str]:
    """The roots `<Root>` of `p`'s `<Root>/Statement/` directories and `<Root>/Statement.lean` files."""
    p_dir = os.path.join(formal, p)
    return {root for root, path in statement_files(formal, p, p_dir) if in_statement_dir(os.path.relpath(path, p_dir))}


def statement_blocks(formal: str, p: str, root: str) -> list[str]:
    """The blocks `<Block>` of `p`'s statement root: the directories `<Root>/Statement/<Block>/`
    (`ProverAsm/Statement/Transcript/`)."""
    stmt_dir = os.path.join(formal, p, root, "Statement")
    if not os.path.isdir(stmt_dir):
        return []
    return [b for b in sorted(os.listdir(stmt_dir)) if os.path.isdir(os.path.join(stmt_dir, b))]


def witnesses(formal: str, p_dir: str, root: str, blocks: list[str]) -> list[str]:
    """The root witness files of a statement root in a project: `<Root>.lean` and `<Root>/*.lean`, and
    `<Root>/<Block>/*.lean` for each of the statement's blocks (`ProverAsm/Transcript/{X64,Arm}.lean`)."""
    found = [os.path.join(p_dir, f"{root}.lean")]
    for d in [os.path.join(p_dir, root)] + [os.path.join(p_dir, root, b) for b in blocks]:
        if os.path.isdir(d):
            found += [os.path.join(d, n) for n in sorted(os.listdir(d)) if n.endswith(".lean")]
    return [os.path.abspath(f) for f in found if os.path.isfile(f)]


def rel_to(formal: str, path: str) -> str:
    return os.path.relpath(path, formal).replace(os.sep, "/")


def scan_with_closure(formal: str) -> tuple[list[str], list[str], list[str]]:
    """The hits, the files the fence reads or guards, and those of them that CODEOWNERS must cover."""
    declared, closure, hits = read_lakefiles(formal)
    mod_index, dup_hits = build_module_index(formal)
    hits += dup_hits
    imports_cache: dict[str, list[tuple[int, str, bool]]] = {}
    guarded_paths: set[str] = set()
    owned_paths: set[str] = set()
    names = projects(formal)

    def get_imports(path: str) -> list[tuple[int, str, bool]]:
        if path not in imports_cache:
            imports_cache[path], unsafe = header_imports(path)
            hits.extend(unsafe)
        return imports_cache[path]

    def owner(module: str) -> str | None:
        if module in mod_index:
            return mod_index[module][1]
        found = declared.get(first(module), set())
        return next(iter(found)) if len(found) == 1 else None

    for p in names:
        p_dir = os.path.join(formal, p)
        # 1. Layering check across every .lean file in project `p`
        for path in lean_files(p_dir):
            for line, module, _is_all in get_imports(path):
                q = owner(module)
                if q is not None and q not in closure[p]:
                    hits.append(f"{path}:{line}: imports `{module}` from `{q}`, which `{p}` does not require")

        # 2. Statement import-fence, transitive-closure, and body check for the projects of `BASES`, any
        #    `Statement/` directory in project `p`, and any `<Root>/Statement.lean` of it.
        stmt_files = statement_files(formal, p, p_dir)
        if p in CODEOWNED:
            # Guard every file of `p` and the root witnesses of its statements in every other project
            # (`SphincsAsm/{X64,Arm}.lean`, `ProverAsm/Transcript/{X64,Arm}.lean`).
            for dirpath, dirnames, filenames in os.walk(p_dir):
                dirnames[:] = sorted(d for d in dirnames if d != ".lake")
                owned_paths.update(os.path.abspath(os.path.join(dirpath, n)) for n in filenames)
            for root in sorted(statement_roots(formal, p)):
                for q in names:
                    if q not in BASES:
                        owned_paths.update(
                            witnesses(formal, os.path.join(formal, q), root, statement_blocks(formal, p, root)))
        elif p not in BASES:
            for root in sorted({root for root, _ in stmt_files}):
                guarded_paths.update(witnesses(formal, p_dir, root, statement_blocks(formal, p, root)))

        for root, path in stmt_files:
            guarded_paths.add(os.path.abspath(path))
            # `read_lean`'s hits on the file are already in `hits`: the layering check read every file of `p`.
            imports, body, body_line, _ = header_imports_and_body(path)
            proj_body = p not in BASES or (p == "Bridge" and in_statement_dir(os.path.relpath(path, p_dir)))
            body_pat = FORBIDDEN_STMT_BODY_PROJ if proj_body else FORBIDDEN_STMT_BODY_BASE
            for off, line_text in enumerate(body.split("\n")):
                m = body_pat.search(line_text)
                if m:
                    hits.append(
                        f"{path}:{body_line + off}: statement module forbids `{m.group(0)}` in body"
                    )
            # BFS over direct and transitive local imports, stopping at the modules of `BASES`
            queue: list[tuple[str, int, str, bool, list[str]]] = [
                (path, line, module, is_all, []) for line, module, is_all in imports
            ]
            seen: set[str] = set()
            while queue:
                src_path, line, module, is_all, via = queue.pop(0)
                kind = "import all" if is_all else "import"
                chain = f" (transitively via {' -> '.join(via)})" if via else ""
                if "«" in module:
                    hits.append(
                        f"{src_path}:{line}: statement module forbids `{kind} {module}`, a name written with «»{chain}"
                    )
                    continue
                if p == "Bridge":
                    # The walk stops at the modules of `BASES`: `src_path` is the file itself.
                    allowed = not is_all and allowed_in_bridge(module_name(formal, p, src_path), module)
                else:
                    allowed = allowed_in_statement(p, root, module, is_all)
                if not allowed:
                    hits.append(
                        f"{src_path}:{line}: statement module forbids `{kind} {module}`{chain}"
                    )
                    continue
                if module in seen:
                    continue
                seen.add(module)
                target = mod_index.get(module)
                if target is not None and target[1] not in BASES:
                    guarded_paths.add(os.path.abspath(target[0]))
                    for tline, tmod, tall in get_imports(target[0]):
                        queue.append((target[0], tline, tmod, tall, via + [module]))

        # Guard pinned assembly hashes and LeanVM's root witness if present.
        sha_path = os.path.join(p_dir, "rustc", "SHA256SUMS")
        if os.path.isfile(sha_path):
            guarded_paths.add(os.path.abspath(sha_path))
        if p == "Proofs/lean_vm":
            root_vm = os.path.join(p_dir, "LeanVM.lean")
            if os.path.isfile(root_vm):
                guarded_paths.add(os.path.abspath(root_vm))

    # 3. The soundness statements import no honest prover, transitively.
    for root in SOUNDNESS:
        if root not in mod_index:
            hits.append(f"{formal}: soundness statement `{root}` has no file")
            continue
        queue = [(root, [root])]
        seen = {root}
        while queue:
            module, via = queue.pop(0)
            path = mod_index[module][0]
            for line, dep, _is_all in get_imports(path):
                if dep.startswith("Spec.Prover.") or dep == "Spec.Guest.Prover":
                    hits.append(f"{path}:{line}: soundness statement `{root}` imports `{dep}` (via {' -> '.join(via)})")
                elif dep in mod_index and dep not in seen:
                    seen.add(dep)
                    queue.append((dep, via + [dep]))

    for tool in ("statement-scan.py", "escape-scan.py", "lakefile-scan.py", "kernel-replay.sh", "KernelReplay.lean"):
        tool_path = os.path.join(formal, "tools", tool)
        if os.path.isfile(tool_path):
            guarded_paths.add(os.path.abspath(tool_path))

    owned_paths |= {g for g in guarded_paths if rel_to(formal, g).startswith(tuple(f"{c}/" for c in CODEOWNED))}
    return hits, sorted(guarded_paths | owned_paths), sorted(owned_paths)


def scan(formal: str) -> list[str]:
    hits, _, _ = scan_with_closure(formal)
    return hits


def check_codeowners(formal: str, codeowners_path: str, owned_paths: list[str]) -> list[str]:
    if not os.path.isfile(codeowners_path):
        return [f"{codeowners_path}: CODEOWNERS file not found"]
    rules, hits = parse_codeowners(codeowners_path)
    repo_root = os.path.dirname(os.path.abspath(formal))
    for abs_path in sorted(set(owned_paths)):
        rel = os.path.relpath(abs_path, repo_root).replace(os.sep, "/")
        if rel.startswith("../"):
            continue
        owners = codeowners_for(rel, rules)
        if not owners:
            hits.append(f"{codeowners_path}: statement/guard file `{rel}` has no CODEOWNERS rule with owners")
            continue
        bad = [o for o in owners if not (o.startswith("@") and len(o) > 1)]
        if bad:
            hits.append(
                f"{codeowners_path}: statement/guard file `{rel}` has owners that are not `@` handles: {' '.join(bad)}"
            )
    return hits


def main(args: list[str]) -> int:
    codeowners_path: str | None = None
    list_closure = False
    pos: list[str] = []
    i = 0
    while i < len(args):
        if args[i] == "--codeowners":
            if i + 1 >= len(args):
                print("usage: statement-scan.py [--codeowners PATH] [--list-closure] FORMAL_DIR", file=sys.stderr)
                return 2
            codeowners_path = args[i + 1]
            i += 2
        elif args[i] == "--list-closure":
            list_closure = True
            i += 1
        else:
            pos.append(args[i])
            i += 1
    if len(pos) != 1:
        print("usage: statement-scan.py [--codeowners PATH] [--list-closure] FORMAL_DIR", file=sys.stderr)
        return 2
    formal = pos[0]
    hits, guarded, owned = scan_with_closure(formal)
    if codeowners_path is not None:
        hits += check_codeowners(formal, codeowners_path, owned)
    if list_closure:
        repo_root = os.path.dirname(os.path.abspath(formal))
        for p in guarded:
            print(os.path.relpath(p, repo_root).replace(os.sep, "/"))
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} layering/statement boundary violation(s) or line(s) that Lean and the scans can "
              "read differently", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
