#!/usr/bin/env python3
"""Check inter-project Lake layering, statement-only import boundaries, and CODEOWNERS coverage under `formal/`.

  python3 -I formal/tools/statement-scan.py [--codeowners PATH] [--list-closure] FORMAL_DIR

Three checks, using a real Lean header parser (skipping `--` and nested `/- ... -/` comments, with
string, raw string and character literals read as code, by `escape-scan.py`'s `strip_comments`):

1. Lake project layering: each directory `FORMAL_DIR/P` with a `lakefile.toml` owns the module roots
   declared by its libraries and executables. Fails if two projects declare the same root, if a local
   `[[require]]` path names no project, or if a `.lean` file under `P` imports a root owned by a
   project that `P` does not transitively require.

2. Statement-only import fence: auto-discovers `FORMAL_DIR/Statement/`, every `Statement/` directory
   at any depth of a project `FORMAL_DIR/P`, and every `FORMAL_DIR/P/<Root>/Statement.lean` file,
   except the proof modules named so that `NOT_STATEMENTS` lists. Fails on an import of a module
   whose name holds `«»`, anywhere in the closure: a quoted name can spell a module that the fence
   allows by its prefix but whose file the closure walk does not find.
   - `FORMAL_DIR/Statement/` may import only `Std.Data.HashMap`, `Statement.*`, and
     `all Statement.Data.*` (never a library, `Kraken`, `Elf`, or proof projects).
   - `SphincsAsm/Statement/` (and `XmssAsm/Statement/`) may import only `Mathlib`, `VCVio`,
     `CompPoly`, `Statement`, `Kraken`, `*.Statement.*`, pure ELF host/layout
     definitions in `Elf` (never `Sym`), pure wire decoders (`Native.Bytes`, `Native.Codec`,
     `Native.Keccak.*`, `Native.{Sphincs,Xmss}.Layout`), and pure ingested assembly/label data
     (`NativeRustc{X64,Arm}.Rodata.Names`, `NativeRustc{X64,Arm}.{Code,Wrapper.Code}.*`).
   - `VmAsm/Statement/` may import the same pure ELF definitions, Kraken, and its own ingested
     code and label data. Its entry ABI and prepared-program dependencies are individually
     allowlisted and checked for proof declarations too.
   - Any other per-project `<Root>/Statement/` may import only `Mathlib`, `VCVio`, `CompPoly`,
     `Statement`, and `*.Statement.*`.

3. CODEOWNERS coverage (when `--codeowners PATH` is passed): every file in `CODEOWNED` projects
   (`formal/elf`, `formal/lean_sig_asm`, `formal/lean_vm_asm`) that belongs to a statement's
   transitive import closure, a root proof or witness, or the pinned assembly hashes
   (`formal/*/rustc/SHA256SUMS`) must match a rule with at least one `@user` or `@org/team` owner
   (using last-match-wins GitHub CODEOWNERS semantics).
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

# The projects whose statement closure, root witnesses and pinned assembly hashes CODEOWNERS must cover
# (`--codeowners`): the machine-code proof projects.
CODEOWNED = ("elf", "lean_sig_asm", "lean_vm_asm")

# Proof modules named `Statement`, by path from `FORMAL_DIR`, which the fence does not read: the
# statements they state are in `FORMAL_DIR/Statement/`.
NOT_STATEMENTS = {
    "lean_xmss/LeanXmss/Statement.lean",
    "lean_vm/tests/LeanVMTests/Statement",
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

PURE_ELF_STATEMENT_MODS = {
    "Elf.ReadRegions",
    "Elf.ElfWitness",
    "Elf.Binary.Elf64",
    "Elf.Binary.DecodeArm",
    "Elf.Binary.DecodeX64",
    "Elf.X64.Basic",
    "Elf.X64.Data",
    "Elf.X64.Restrict",
    "Elf.X64.Spec.Mem",
    "Elf.X64.Spec.Got",
    "Elf.X64.BinaryBridge",
    "Elf.Arm.Host",
    "Elf.Arm.Basic",
    "Elf.Arm.Data",
    "Elf.Arm.Restrict",
    "Elf.Arm.Spec.Mem",
    "Elf.Arm.BinaryBridge",
    "Elf.Infix",
}

PURE_SPHINCS_ASM_DATA_MODS = {
    "Native.Bytes",
    "Native.Codec",
    "Native.Keccak.Words",
    "Native.Keccak.Lanes",
    "Native.Keccak.LittleEndian",
    "Native.Xmss.Layout",
    "Native.Sphincs.Layout",
    "NativeRustcX64.Rodata.Names",
    "NativeRustcArm.Rodata.Names",
}

PURE_VM_ASM_MODEL_MODS = {
    "NativeVm.Entry",
    "NativeVm.Entry.Data",
    "NativeVm.Model.Field.ScaledParams",
    "NativeVm.Model.Program.Prepare",
    "NativeVm.Transcript.Layout",
    "NativeRustcVm.Mem.Basic",
}

PURE_VM_ASM_DATA_MODS = PURE_VM_ASM_MODEL_MODS | {
    "NativeRustcVmX64.Rodata.Names",
    "NativeRustcVmArm.Rodata.Names",
}

SIG_CODE_INGEST_PREFIXES = (
    "NativeRustcX64.Code.",
    "NativeRustcArm.Code.",
    "NativeRustcX64.Wrapper.Code.",
    "NativeRustcArm.Wrapper.Code.",
)
VM_CODE_INGEST_PREFIXES = ("NativeRustcVmX64.Code.", "NativeRustcVmArm.Code.")
CODE_INGEST_PREFIXES = SIG_CODE_INGEST_PREFIXES + VM_CODE_INGEST_PREFIXES

CODE_INGEST_MODS = {
    "RustcIngest.Core",
    "RustcIngest.Command",
    "RustcIngest.X64",
    "RustcIngest.Arm",
}

BASE_STATEMENT_ROOTS = {"Mathlib", "VCVio", "CompPoly", "Statement", "Init"}


def projects(formal: str) -> list[str]:
    return sorted(
        d for d in os.listdir(formal)
        if os.path.isfile(os.path.join(formal, d, "lakefile.toml"))
    )


def first(name: str) -> str:
    name = name.strip()
    if name.startswith("«"):
        return name[1 : name.index("»")]
    return name.split(".")[0]


def read_lakefiles(formal: str) -> tuple[dict[str, str], dict[str, set[str]], list[str]]:
    names = projects(formal)
    owner: dict[str, str] = {}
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
        for r in sorted(roots):
            if r in owner and owner[r] != p:
                hits.append(f"{path}: module root `{r}` is also declared by `{owner[r]}`")
            owner.setdefault(r, p)
        direct[p] = set()
        for req in doc.get("require", []):
            if "path" not in req:
                continue
            q = os.path.basename(os.path.normpath(os.path.join(formal, p, req["path"])))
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
    return owner, closure, hits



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


def header_imports_and_body(path: str) -> tuple[list[tuple[int, str, bool]], str, int]:
    with open(path, encoding="utf-8", errors="replace") as f:
        text = f.read()
    stripped = strip_comments(text)
    imports, body_pos = parse_header(stripped)
    body_line = stripped.count("\n", 0, body_pos) + 1
    return imports, stripped[body_pos:], body_line


def header_imports(path: str) -> list[tuple[int, str, bool]]:
    imports, _, _ = header_imports_and_body(path)
    return imports


def lean_files(top: str):
    for dirpath, dirnames, filenames in os.walk(top):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for name in sorted(filenames):
            if name.endswith(".lean") and name != "lakefile.lean":
                yield os.path.join(dirpath, name)


def is_code_ingest_module(module: str) -> bool:
    return module.startswith(CODE_INGEST_PREFIXES)


def allowed_in_statement(project: str, root: str, module: str, is_all: bool, from_code_ingest: bool = False) -> bool:
    parts = module.split(".")
    mod_root = parts[0]
    if project == "Statement":
        if is_all:
            return module.startswith("Statement.Data.")
        return module == "Std.Data.HashMap" or module.startswith("Statement.")
    if is_all:
        return False
    if mod_root in BASE_STATEMENT_ROOTS:
        return True
    if len(parts) >= 3 and parts[0] == root and parts[1] == "Statement":
        return True
    if project == "lean_sig_asm" and root in ("SphincsAsm", "XmssAsm"):
        data_mods, code_prefixes = PURE_SPHINCS_ASM_DATA_MODS, SIG_CODE_INGEST_PREFIXES
    elif project == "lean_vm_asm" and root == "VmAsm":
        data_mods, code_prefixes = PURE_VM_ASM_DATA_MODS, VM_CODE_INGEST_PREFIXES
    else:
        return False
    return (
        mod_root == "Kraken"
        or module in PURE_ELF_STATEMENT_MODS
        or module in data_mods
        or module.startswith(code_prefixes)
        or (from_code_ingest and (module in CODE_INGEST_MODS or mod_root in ("Lean", "Batteries")))
    )


def build_module_index(formal: str) -> dict[str, str]:
    index: dict[str, str] = {}
    for p in projects(formal):
        p_dir = os.path.join(formal, p)
        for path in lean_files(p_dir):
            rel = os.path.relpath(path, p_dir)
            mod = os.path.splitext(rel)[0].replace(os.sep, ".")
            index[mod] = path
    return index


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


def parse_codeowners(path: str) -> list[tuple[re.Pattern[str], list[str]]]:
    rules: list[tuple[re.Pattern[str], list[str]]] = []
    with open(path, encoding="utf-8") as f:
        for raw in f:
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
    return rules


def codeowners_for(rel_path: str, rules: list[tuple[re.Pattern[str], list[str]]]) -> list[str]:
    """Last matching rule wins, matching GitHub CODEOWNERS semantics."""
    matched: list[str] = []
    for rx, owners in rules:
        if rx.match(rel_path):
            matched = owners
    return matched


def statement_files(formal: str, p: str, p_dir: str) -> list[tuple[str, str]]:
    """The statement files of project `p`, each with its root (the first component of its path in
    `p`): all of `formal/Statement`; elsewhere each file under a `Statement/` directory at any depth,
    and each `<Root>/Statement.lean`, except those under a path in `NOT_STATEMENTS`."""
    if p == "Statement":
        return [("Statement", path) for path in lean_files(p_dir)]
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


def rel_to(formal: str, path: str) -> str:
    return os.path.relpath(path, formal).replace(os.sep, "/")


def check_statement_body(path: str, body: str, body_line: int, pattern: re.Pattern[str], hits: list[str]) -> None:
    for off, line_text in enumerate(body.split("\n")):
        m = pattern.search(line_text)
        if m:
            hits.append(f"{path}:{body_line + off}: statement module forbids `{m.group(0)}` in body")


def scan_with_closure(formal: str) -> tuple[list[str], list[str]]:
    owner, closure, hits = read_lakefiles(formal)
    mod_index = build_module_index(formal)
    imports_cache: dict[str, list[tuple[int, str, bool]]] = {}
    guarded_paths: set[str] = set()
    checked_model_paths: set[str] = set()

    def get_imports(path: str) -> list[tuple[int, str, bool]]:
        if path not in imports_cache:
            imports_cache[path] = header_imports(path)
        return imports_cache[path]

    for p in projects(formal):
        p_dir = os.path.join(formal, p)
        # 1. Layering check across every .lean file in project `p`
        for path in lean_files(p_dir):
            for line, module, _is_all in get_imports(path):
                q = owner.get(first(module))
                if q is not None and q not in closure[p]:
                    hits.append(f"{path}:{line}: imports `{module}` from `{q}`, which `{p}` does not require")

        # 2. Statement import-fence, transitive-closure, and body check for `formal/Statement`, any
        #    `Statement/` directory in project `p`, and any `formal/P/<Root>/Statement.lean`.
        stmt_files = statement_files(formal, p, p_dir)
        for entry in sorted({root for root, _ in stmt_files}) if p != "Statement" else []:
            # Guard adjacent root witness files (e.g. `SphincsAsm/{X64,Arm}.lean` or `<Root>.lean`).
            root_lean = os.path.join(p_dir, f"{entry}.lean")
            if os.path.isfile(root_lean):
                guarded_paths.add(os.path.abspath(root_lean))
            root_dir = os.path.join(p_dir, entry)
            for name in sorted(os.listdir(root_dir)):
                cand_witness = os.path.join(root_dir, name)
                if name.endswith(".lean") and os.path.isfile(cand_witness):
                    guarded_paths.add(os.path.abspath(cand_witness))
            if p == "lean_vm_asm" and entry == "VmAsm":
                guarded_paths.update(os.path.abspath(path) for path in lean_files(os.path.join(root_dir, "Witness")))

        for root, path in stmt_files:
            guarded_paths.add(os.path.abspath(path))
            imports, body, body_line = header_imports_and_body(path)
            body_pat = FORBIDDEN_STMT_BODY_BASE if p == "Statement" else FORBIDDEN_STMT_BODY_PROJ
            check_statement_body(path, body, body_line, body_pat, hits)
            # BFS over direct and transitive local imports
            queue: list[tuple[str, int, str, bool, bool, list[str]]] = [
                (path, line, module, is_all, False, []) for line, module, is_all in imports
            ]
            seen: set[tuple[str, bool]] = set()
            while queue:
                src_path, line, module, is_all, in_code, via = queue.pop(0)
                kind = "import all" if is_all else "import"
                chain = f" (transitively via {' -> '.join(via)})" if via else ""
                if "«" in module:
                    hits.append(
                        f"{src_path}:{line}: statement module forbids `{kind} {module}`, a name written with «»{chain}"
                    )
                    continue
                if not allowed_in_statement(p, root, module, is_all, from_code_ingest=in_code):
                    hits.append(
                        f"{src_path}:{line}: statement module forbids `{kind} {module}`{chain}"
                    )
                    continue
                next_in_code = in_code or is_code_ingest_module(module)
                key = (module, next_in_code)
                if key in seen:
                    continue
                seen.add(key)
                target_path = mod_index.get(module)
                if target_path is not None:
                    guarded_paths.add(os.path.abspath(target_path))
                    if module in PURE_VM_ASM_MODEL_MODS and target_path not in checked_model_paths:
                        _, body, body_line = header_imports_and_body(target_path)
                        check_statement_body(target_path, body, body_line, FORBIDDEN_STMT_BODY_PROJ, hits)
                        checked_model_paths.add(target_path)
                    for tline, tmod, tall in get_imports(target_path):
                        queue.append((target_path, tline, tmod, tall, next_in_code, via + [module]))

        # Guard pinned assembly hashes and LeanVM's root witness if present.
        sha_path = os.path.join(p_dir, "rustc", "SHA256SUMS")
        if os.path.isfile(sha_path):
            guarded_paths.add(os.path.abspath(sha_path))
        if p == "lean_vm":
            root_vm = os.path.join(p_dir, "LeanVM.lean")
            if os.path.isfile(root_vm):
                guarded_paths.add(os.path.abspath(root_vm))

    for tool in ("statement-scan.py", "escape-scan.py", "lakefile-scan.py", "kernel-replay.sh", "KernelReplay.lean"):
        tool_path = os.path.join(formal, "tools", tool)
        if os.path.isfile(tool_path):
            guarded_paths.add(os.path.abspath(tool_path))

    return hits, sorted(guarded_paths)


def scan(formal: str) -> list[str]:
    hits, _ = scan_with_closure(formal)
    return hits


def check_codeowners(formal: str, codeowners_path: str, guarded_paths: list[str]) -> list[str]:
    if not os.path.isfile(codeowners_path):
        return [f"{codeowners_path}: CODEOWNERS file not found"]
    rules = parse_codeowners(codeowners_path)
    repo_root = os.path.dirname(os.path.abspath(formal))
    hits: list[str] = []
    targets = [p for p in guarded_paths if rel_to(formal, p).split("/", 1)[0] in CODEOWNED]
    for abs_path in sorted(set(targets)):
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
    hits, guarded = scan_with_closure(formal)
    if codeowners_path is not None:
        hits += check_codeowners(formal, codeowners_path, guarded)
    if list_closure:
        repo_root = os.path.dirname(os.path.abspath(formal))
        for p in guarded:
            print(os.path.relpath(p, repo_root).replace(os.sep, "/"))
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} layering/statement boundary violation(s)", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
