#!/usr/bin/env python3
"""Prints the CI jobs that a pull request can affect, as `group=true` or `group=false` lines for `$GITHUB_OUTPUT`.

  python3 -I .github/scripts/affected.py             # in CI: the merge commit against its first parent
  python3 -I .github/scripts/affected.py BASE HEAD   # the files changed from BASE to HEAD

`changes.yml` runs it for `lean.yml`, `rust.yml` and `bench.yml`, which skip a job only when its group is `false`. It
selects every group on any event but a pull request, when the diff cannot be computed, for a file that no rule below
recognizes, and for a change to itself, its test or `changes.yml`. A workflow, a local action or a script of `.github`
selects the groups of the jobs that it holds or that use it, through reusable workflows, composite actions and scripts
(`github_groups`), and every group if no workflow reaches it. A push to `main` runs everything: a run cancelled by
hand may have held a change that the next push's diff does not show.

It also prints `prover_asm_targets=`, the libraries of `formal/Proofs/lean_prover_asm` that the `prover_asm` job builds
(`prover_asm_targets`), space-separated, or nothing for the job's full build.
"""

import os
import re
import subprocess
import sys
import tomllib

# One group per gated job: `lean.yml`'s Lean jobs (`sig_asm` is `lean-sig-asm-formalization`, `vm_asm`
# `lean-vm-asm-formalization`, `prover_asm` `lean-prover-asm-formalization`), every job of `rust.yml` but
# `Clippy (apple-m1)`, which no pull request runs, and `bench.yml`'s.
LEAN = frozenset({"statement", "common", "lean_vm", "sig_asm", "vm_asm", "prover_asm"})
GROUPS = ("statement", "common", "lean_vm", "sig_asm", "vm_asm", "prover_asm", "rust", "bench")
ALL = frozenset(GROUPS)
NONE = frozenset()

# The group of each Lean project, a directory of `formal/` or of `formal/Proofs/` with a `lakefile.toml`, by its
# path under `formal/`.
PROJECT_GROUP = {
    "Spec": "statement",
    "Security": "statement",
    "Proofs/fast": "common",
    "Proofs/common": "common",
    "Proofs/lean_vm": "lean_vm",
    "Bridge": "sig_asm",
    "Proofs/elf": "sig_asm",
    "Proofs/lean_sig_asm": "sig_asm",
    "Proofs/lean_vm_asm": "vm_asm",
    "Proofs/lean_prover_asm": "prover_asm",
    # Built by `lean-vm-formalization` (`check-all.sh lean_vm vectors prover_end`), on lean_vm's build.
    "Proofs/prover_end": "lean_vm",
}
# A project's path under `formal/`, in the rules below.
PROJECT = r"(?P<project>Proofs/[^/]+|(?!Proofs/)[^/]+)"

RUST = frozenset({"rust", "bench"})
# The jobs that read the Rust workspace: `statement` and `lean_vm` run `guest-export`, which writes `Spec/Data`
# from it (no other project imports that data), `lean_vm` checks its transcriptions against the Rust, and `vm_asm`
# runs the bindings and the reference verifier.
RUST_READERS = RUST | {"statement", "lean_vm", "vm_asm"}
# `lakefile-scan.py` and `statement-scan.py` read every project: the `statement`, `sig_asm`, `vm_asm` and `prover_asm`
# jobs run them.
SCANS = frozenset({"statement", "sig_asm", "vm_asm", "prover_asm"})

# First match wins: (path pattern, groups, the name of the pattern's group whose match the map of that name in
# `dependents` takes to the groups it adds).
RULES = [
    (r"\.github/scripts/(test_)?affected\.py|\.github/workflows/changes\.yml", ALL, None),
    (r"\.github/CODEOWNERS", SCANS, None),
    # Run by hand (`AGENTS.md`, "Benchmarking"). No workflow reaches it, so, as for every such file, every group.
    (r"\.github/scripts/ci_report\.py", ALL, None),
    # The groups of the jobs that hold or use it: none for the other workflows, which have their own triggers, and for
    # `pr_comment.py`, which `bench-comment.yml` runs from the default branch.
    (r"\.github/(?P<github>(workflows|actions|scripts)/[^/]+)(/.*)?", NONE, "github"),
    (r"\.github/.*", NONE, None),
    # Read by `crates/verifier`'s test `whir_table`.
    (r"formal/(?P<project>Spec)/Verifier/Parameters\.lean", RUST, "project"),
    # Read by `fiat_shamir_prover`'s test `grind_tries_is_the_specifications`.
    (r"formal/(?P<project>Spec)/Prover/Run\.lean", RUST, "project"),
    # `sig_asm` checks the stack budget's copy in it (`formal/Proofs/lean_sig_asm/run/check-stack-budget.py`).
    (r"formal/Proofs/lean_sig_asm/TCB\.md", {"sig_asm"}, None),
    (r"formal/Proofs/lean_vm_asm/TCB\.md", {"vm_asm"}, None),
    (r"formal/.*\.md", NONE, None),
    (r"formal/(tools/.*|check-all\.sh|lake-build\.py|lakefile\.lean|lake-manifest\.json|lean-toolchain)",
     LEAN, None),
    # `guest-export`, which the `statement` job runs.
    (r"formal/(?P<project>Proofs/lean_vm)/scripts/(Cargo\.(toml|lock)|guest-export/.*)", {"statement"}, "project"),
    # A `lakefile.lean` too, which Lake can read instead of a `lakefile.toml`.
    (rf"formal/{PROJECT}/(lakefile\.(toml|lean)|lake-manifest\.json|lean-toolchain)", SCANS, "project"),
    (rf"formal/{PROJECT}/(.+/)?Statement(/.*|\.lean)", SCANS, "project"),
    (rf"formal/{PROJECT}/.*", NONE, "project"),
    # `formal/Bridge/rustc/build.sh` compiles them into the assembly that `lean_sig_asm` proves, and
    # `formal/Bridge/rustc_prover/build.sh` `keccak256` into the prover pin's, whose hash and ingestion `prover_asm`
    # checks. No job runs `build-transcript.sh` or `transcript-kat.sh` (`formal/check-all.sh`, `lean_prover_asm`, says
    # why).
    (r"crates/keccak256/src/.*", RUST_READERS | {"sig_asm", "prover_asm"}, None),
    (r"crates/(lean_xmss|lean_sphincs)/src/.*", RUST_READERS | {"sig_asm"}, None),
    # `lean_sig_asm`'s empirical check and `check-xmss-bytes-kat` run the proved verifiers and the byte model on them
    # (`lean_vm`'s `scheme-vectors` runs the statement's schemes on the known answers, as any crate file selects it).
    (r"crates/(?P<s>lean_sphincs|lean_xmss)/tests/(?P=s)/known_answer(_rejects)?\.hex", RUST_READERS | {"sig_asm"}, None),
    # What `formal/Bridge/rustc_prover/build.sh` compiles the prover pin from: the crates of `rustc_prover/Cargo.lock`
    # (the `x86v3clmul` tier's copies and the sources they compile), the workspace's manifest, the lockfile whose
    # crates `prover_asm` fetches, and the tier's compiler wrapper.
    (r"crates/(isa|verifier|keccak256|prover/(primitives|fiat_shamir_prover|pcs|keccak_gkr|lean_vm_core|parallel)"
     r"|tiers/x86v3clmul)/.*|Cargo\.(toml|lock)", RUST_READERS | {"prover_asm"}, None),
    (r"(crates|guests)/.*|\.cargo/config\.toml", RUST_READERS, None),
    (r"scripts/tier-rustc", RUST | {"prover_asm"}, None),
    (r"bench/.*|scripts/.*|rustfmt\.toml", RUST, None),
    # `rust.yml` and the Lean jobs check that their generators wrote only ignored files.
    (r"\.gitignore", RUST | LEAN, None),
    # Both jobs build `lean-pq-native`, which links both proved crates, assembled by `proved_build`. The signature job
    # also runs the Go bindings and checks the published headers (`formal/Proofs/lean_sig_asm/run/empirical-check.sh`).
    (r"bindings/(Cargo\.(toml|lock)|\.cargo/config\.toml|README\.md|(native|rust|proved_build|proved_sphincs|proved_vm)/.*)",
     {"sig_asm", "vm_asm"}, None),
    (r"bindings/go/.*|bindings/(nim|zig)/include/.*", {"sig_asm"}, None),
    (r"bindings/.*|docs?/.*|\.agents/.*|\.claude/.*|.*\.md|LICENSE-[A-Z]+|\.release-please-manifest\.json"
     r"|release-please-config\.json|pyrightconfig\.json", NONE, None),
]
RULES = [(re.compile(pattern), frozenset(groups), name) for pattern, groups, name in RULES]

# `lean_prover_asm`, and a source file of one of its model libraries (`ProverAsm/Model/<component>/`), as its module.
PROVER_ASM = "formal/Proofs/lean_prover_asm"
MODEL_FILE = re.compile(rf"{PROVER_ASM}/(?P<module>ProverAsm/Model/[^/]+/.+)\.lean")
# The model libraries, the only ones a narrowed build holds.
MODEL_LIBRARY = "ProverAsmModel"
IMPORT = re.compile(r"^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»']+)", re.M)

# A job of a workflow, its `jobs:` key indented by two spaces; the group of `changes.yml` that its `if:` reads; a file
# of `.github` that it calls, runs or names.
JOB = re.compile(r"^  [A-Za-z_][\w-]*:", re.M)
OUTPUT = re.compile(r"needs\.changes\.outputs\.(\w+)")
# The outputs of `changes.yml` that are not groups.
NOT_GROUPS = frozenset({"prover_asm_targets"})
GITHUB_FILE = re.compile(r"\.github/((?:workflows|actions|scripts)/[\w.-]+)")


def lean_groups(formal):
    """Maps each Lean project to the groups of the projects that require it (`[[require]] path`), directly or not,
    itself included, or to `None` if one of them has no group."""
    requires = {}
    proofs = os.path.join(formal, "Proofs")
    names = [n for n in os.listdir(formal) if n != "Proofs"]
    names += [f"Proofs/{n}" for n in (os.listdir(proofs) if os.path.isdir(proofs) else ())]
    for name in names:
        lakefile = os.path.join(formal, name, "lakefile.toml")
        if os.path.isfile(lakefile):
            with open(lakefile, "rb") as f:
                requires[name] = {os.path.normpath(os.path.join(name, r["path"]))
                                  for r in tomllib.load(f).get("require", []) if "path" in r}

    def closure(project):
        seen, todo = set(), [project]
        while todo:
            for dependency in requires.get(todo.pop(), ()):
                if dependency not in seen:
                    seen.add(dependency)
                    todo.append(dependency)
        return seen

    groups = {}
    for project in requires:
        users = {user for user in requires if project in closure(user)} | {project}
        selected = {PROJECT_GROUP.get(user) for user in users}
        groups[project] = None if None in selected else frozenset(selected)
    return groups


def uncommented(text):
    return "\n".join(line for line in text.splitlines() if not line.lstrip().startswith("#"))


def jobs(workflow):
    """Each job of `workflow`, as its groups and the files of `.github` that it names, comments left out.

    A job without an explicit group can depend on a gated job. Use the workflow's groups for its inputs.
    """
    body = uncommented(workflow.partition("\njobs:\n")[2])
    groups = frozenset(OUTPUT.findall(body)) - NOT_GROUPS
    for job in JOB.split(body)[1:]:
        yield frozenset(OUTPUT.findall(job)) - NOT_GROUPS or groups, frozenset(GITHUB_FILE.findall(job))


def github_groups(github):
    """Maps each workflow, local action and script of `github` (`workflows/lean.yml`) to the groups of the jobs that it
    holds or that call, run or name it, or to `None` if no workflow reaches it. A file reaches what it names: a workflow
    through its jobs, a reusable workflow, a composite action (its `action.yml`) or a script through its text, each
    passing on the groups of the jobs that reach it."""
    files = [f"{kind}/{name}" for kind in ("workflows", "actions", "scripts")
             for name in os.listdir(os.path.join(github, kind)) if not name.startswith("__")]
    # What each file names: each job's groups and files for a workflow, its files for an action or a script.
    uses = {}
    for name in files:
        path = os.path.join(github, name)
        if name.startswith("actions/"):
            path = next((os.path.join(path, f) for f in ("action.yml", "action.yaml")
                         if os.path.isfile(os.path.join(path, f))), None)
        text = ""
        if path is not None:
            with open(path, encoding="utf-8", errors="replace") as f:
                text = f.read()
        if name.startswith("workflows/"):
            uses[name] = list(jobs(text))
        else:
            uses[name] = [(NONE, frozenset(GITHUB_FILE.findall(uncommented(text))))]
    # Every workflow is reached; the groups of the jobs that reach each file, through any chain of files.
    reached = {name for name in files if name.startswith("workflows/")}
    callers = {name: set() for name in files}
    grew = True
    while grew:
        grew = False
        for name in sorted(reached):
            for read, named in uses.get(name, ()):
                for used in named - {name}:
                    added = (read | callers[name]) - callers.setdefault(used, set())
                    callers[used] |= added
                    grew = grew or bool(added) or used not in reached
                    reached.add(used)
    return {name: frozenset(callers[name].union(*(read for read, _ in uses[name])))
            if name in reached else None for name in files}


def dependents(root):
    """The maps that `RULES` name: `project` is `lean_groups`', `github` is `github_groups`'."""
    return {"project": lean_groups(os.path.join(root, "formal")),
            "github": github_groups(os.path.join(root, ".github"))}


def classify(path, maps):
    """The groups that a change to `path` can affect, or `None` if no rule recognizes it. `maps` is `dependents`'."""
    for pattern, groups, name in RULES:
        match = pattern.fullmatch(path)
        if match:
            if name is None:
                return groups
            added = maps[name].get(match[name])
            return None if added is None else groups | added
    return None


def select(paths, maps):
    """The groups that a change to `paths` can affect, every one if `paths` is `None` or holds a path that no rule
    recognizes."""
    if paths is None:
        return ALL
    selected = set()
    for path in paths:
        groups = classify(path, maps)
        print(f"{path}: {' '.join(sorted(groups)) if groups is not None else 'no rule, so every group'}",
              file=sys.stderr)
        if groups is None:
            return ALL
        selected |= groups
    return frozenset(selected)


def package_imports(package):
    """Each module of the Lake package at `package` (named from the package's directory, or from `cli/` for the
    executables), and the modules its file imports."""
    imports = {}
    for top, dirs, names in os.walk(package):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for name in names:
            if name.endswith(".lean"):
                path = os.path.join(top, name)
                rel = os.path.relpath(path, package)[:-len(".lean")]
                rel = rel[len("cli/"):] if rel.startswith("cli/") else rel
                with open(path, encoding="utf-8", errors="replace") as f:
                    found = IMPORT.findall(f.read())
                imports[rel.replace("/", ".")] = {m.replace("«", "").replace("»", "") for m in found}
    return imports


def matches(module, patterns):
    """Whether a library's `roots` or `globs` entry names `module`, as Lake reads them: `X.+` its strict submodules,
    `X.*` `X` and its submodules, else `X` alone."""
    for pattern in patterns:
        if pattern.endswith(".+") and module.startswith(pattern[:-1]):
            return True
        if pattern.endswith(".*") and (module == pattern[:-2] or module.startswith(pattern[:-1])):
            return True
        if module == pattern:
            return True
    return False


def prover_asm_targets(paths, maps, package):
    """The libraries of the `lean_prover_asm` package at `package` that a change to `paths` needs built, or `None` for
    every target. Narrowed only when every path that selects `prover_asm` is a source file of a model library
    (`ProverAsm/Model/<component>/`): then the libraries holding a module that imports one of them, directly or not,
    each a model library. Anything else, the lakefile, `ProverAsm/Heavy.lean`, a project it requires (`Spec`,
    `Bridge`, ...), a script, a workflow, a module that no library holds or an executable that imports a changed
    module, builds everything. The import graph is the files' text, every import counted, so the set is never smaller
    than what Lake rebuilds."""
    if paths is None:
        return None
    changed_modules = set()
    for path in paths:
        groups = classify(path, maps)
        if groups is None:
            return None
        if "prover_asm" in groups:
            match = MODEL_FILE.fullmatch(path)
            if match is None:
                return None
            changed_modules.add(match["module"].replace("/", "."))
    if not changed_modules:
        return None
    with open(os.path.join(package, "lakefile.toml"), "rb") as f:
        lakefile = tomllib.load(f)
    # Each library's modules as Lake selects them: `roots` (default: its name) with their imports, and `globs`.
    libraries = {lib["name"]: lib.get("globs", []) + lib.get("roots", [lib["name"]])
                 for lib in lakefile.get("lean_lib", [])}
    executables = [exe.get("root", exe["name"]) for exe in lakefile.get("lean_exe", [])]
    if not all(any(matches(m, patterns) for patterns in libraries.values()) for m in changed_modules):
        return None
    imports = package_imports(package)
    reached, grew = set(changed_modules), True
    while grew:
        added = {m for m, imported in imports.items() if m not in reached and imported & reached}
        reached |= added
        grew = bool(added)
    if reached & set(executables):
        return None
    targets = sorted(name for name, patterns in libraries.items() if any(matches(m, patterns) for m in reached))
    return targets if all(name.startswith(MODEL_LIBRARY) for name in targets) else None


def git(*args):
    result = subprocess.run(["git", *args], capture_output=True)
    return result.stdout.decode() if result.returncode == 0 else None


def changed(argv):
    """The files changed, both names of a renamed one, or `None` if the diff cannot be computed or the event is not a
    pull request."""
    if len(argv) == 2:
        base, head = argv
    elif os.environ.get("GITHUB_EVENT_NAME") != "pull_request":
        print("not a pull request: every group", file=sys.stderr)
        return None
    elif git("rev-parse", "--verify", "--quiet", "HEAD^2") is None:
        print("HEAD is not a merge commit: every group", file=sys.stderr)
        return None
    else:
        base, head = "HEAD^1", "HEAD"
    diff = git("diff", "--name-only", "--no-renames", "-z", base, head)
    if diff is None:
        print(f"no diff from {base} to {head}: every group", file=sys.stderr)
        return None
    return [path for path in diff.split("\0") if path]


def main(argv):
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    paths, maps = changed(argv), dependents(root)
    selected = select(paths, maps)
    for group in GROUPS:
        print(f"{group}={'true' if group in selected else 'false'}")
    targets = prover_asm_targets(paths, maps, os.path.join(root, PROVER_ASM)) if "prover_asm" in selected else None
    print(f"prover_asm_targets={' '.join(targets or ())}")


if __name__ == "__main__":
    main(sys.argv[1:])
