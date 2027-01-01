#!/usr/bin/env python3
"""Prints the CI jobs that a pull request can affect, as `group=true` or `group=false` lines for `$GITHUB_OUTPUT`.

  python3 -I .github/scripts/affected.py             # in CI: the merge commit against its first parent
  python3 -I .github/scripts/affected.py BASE HEAD   # the files changed from BASE to HEAD

`changes.yml` runs it for `lean.yml` and `rust.yml`, which skip a job only when its group is `false`. It selects every
group on any event but a pull request, when the diff cannot be computed, for a file that no rule below recognizes, and
for a change to itself, its test or `changes.yml`. A workflow, a local action or a script of `.github` selects the
groups of the jobs that it holds or that use it, through reusable workflows, composite actions and scripts
(`github_groups`), and every group if no workflow reaches it. A push to `main` runs everything: a run cancelled by hand
may have held a change that the next push's diff does not show.
"""

import os
import re
import subprocess
import sys
import tomllib

# One group per gated job: `lean.yml`'s Lean jobs (`sig_asm` is `lean-sig-asm-formalization`, `vm_asm`
# `lean-vm-asm-formalization`), and every job of `rust.yml` but `Clippy (apple-m1)`, which no pull request runs.
LEAN = frozenset({"statement", "common", "lean_vm", "sig_asm", "vm_asm"})
GROUPS = ("statement", "common", "lean_vm", "sig_asm", "vm_asm", "rust")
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
}
# A project's path under `formal/`, in the rules below.
PROJECT = r"(?P<project>Proofs/[^/]+|(?!Proofs/)[^/]+)"

RUST = frozenset({"rust"})
# The jobs that read the Rust workspace: `statement` and `lean_vm` run `guest-export`, which writes `Spec/Data`
# from it (no other project imports that data), `lean_vm` checks its transcriptions against the Rust, and `vm_asm`
# runs the bindings and the reference verifier.
RUST_READERS = RUST | {"statement", "lean_vm", "vm_asm"}
# `lakefile-scan.py` and `statement-scan.py` read every project: the `statement`, `sig_asm` and `vm_asm` jobs run them.
SCANS = frozenset({"statement", "sig_asm", "vm_asm"})

# First match wins: (path pattern, groups, the name of the pattern's group whose match the map of that name in
# `dependents` takes to the groups it adds).
RULES = [
    (r"\.github/scripts/(test_)?affected\.py|\.github/workflows/changes\.yml", ALL, None),
    (r"\.github/CODEOWNERS", SCANS, None),
    # Run by hand (`AGENTS.md`, "Benchmarking"). No workflow reaches it, so, as for every such file, every group.
    (r"\.github/scripts/ci_report\.py", ALL, None),
    # The groups of the jobs that hold or use it: none for the other workflows, which have their own triggers.
    (r"\.github/(?P<github>(workflows|actions|scripts)/[^/]+)(/.*)?", NONE, "github"),
    (r"\.github/.*", NONE, None),
    # `sig_asm` checks the stack budget's copy in it (`formal/Proofs/lean_sig_asm/run/check-stack-budget.py`).
    (r"formal/Proofs/lean_sig_asm/TCB\.md", {"sig_asm"}, None),
    (r"formal/Proofs/lean_vm_asm/TCB\.md", {"vm_asm"}, None),
    (r"formal/.*\.md", NONE, None),
    # What the compiled guest the Rust loads is compiled from (`crates/aggregation/guest_sources.rs`): the Lean
    # guest, its language, the Lean back end, `cli/CompileGuest.lean` and what they import, and `compile-guest`. The
    # statement's bytecode is exported from it, and `crates/verifier`'s test `whir_table` reads
    # `Protocol/Whir/Params/Deployed.lean` too.
    (r"formal/(?P<project>Proofs/lean_vm)/(cli/CompileGuest\.lean|scripts/compile-guest"
     r"|LeanVM/(Guest/Program|Dsl|Compiler|Core|Parameters)(/.*|\.lean)|LeanVM/Semantics/Lemmas\.lean"
     r"|LeanVM/Facts/KeccakWords\.lean"
     r"|LeanVM/(Cli/(Generate|Names)|Generated|GetElemDecide|Protocol/Whir/Params/Deployed)\.lean)",
     RUST_READERS, "project"),
    (r"formal/(?P<project>Proofs/common)/Common/(FieldBridgeK|FieldLaws|FieldModulus|KBits)\.lean", RUST_READERS,
     "project"),
    (r"formal/(?P<project>Proofs/lean_vm)/(lakefile\.(toml|lean)|lake-manifest\.json|lean-toolchain)",
     RUST_READERS | SCANS, "project"),
    # `Prover/Run.lean` is read by `fiat_shamir_prover`'s test `grind_tries_is_the_specifications`, and
    # `Schemes/LeanPcsVerifier.lean` by `crates/lean_pcs`'s test `whir_table`.
    (r"formal/(?P<project>Spec)/((Field|Keccak|LeanIsa)\.lean|Verifier/.*|Prover/Run\.lean|Schemes/LeanPcsVerifier\.lean)",
     RUST_READERS, "project"),
    (r"formal/(?P<project>Proofs/fast)/Fast/.*", RUST_READERS, "project"),
    (r"formal/(tools/.*|check-all\.sh|lake-build\.py|lakefile\.lean|lake-manifest\.json|lean-toolchain)",
     LEAN, None),
    # `guest-export`, which the `statement` job runs, and whose `--placeholders` the compiled guest is compiled from.
    (r"formal/(?P<project>Proofs/lean_vm)/scripts/(Cargo\.(toml|lock)|guest-export/.*)", RUST_READERS, "project"),
    # A `lakefile.lean` too, which Lake can read instead of a `lakefile.toml`.
    (rf"formal/{PROJECT}/(lakefile\.(toml|lean)|lake-manifest\.json|lean-toolchain)", SCANS, "project"),
    (rf"formal/{PROJECT}/(.+/)?Statement(/.*|\.lean)", SCANS, "project"),
    (rf"formal/{PROJECT}/.*", NONE, "project"),
    # `formal/Bridge/rustc/build.sh` compiles them into the assembly that `lean_sig_asm` proves.
    (r"crates/(keccak256|lean_xmss|lean_sphincs)/src/.*", RUST_READERS | {"sig_asm"}, None),
    # `lean_sig_asm`'s empirical check and `check-xmss-bytes-kat` run the proved verifiers and the byte model on them
    # (`lean_vm`'s `scheme-vectors` runs the statement's schemes on the known answers, as any crate file selects it).
    (r"crates/(?P<s>lean_sphincs|lean_xmss)/tests/(?P=s)/known_answer(_rejects)?\.hex", RUST_READERS | {"sig_asm"}, None),
    # The fuzzer, its own workspace: nothing outside it reads it.
    (r"crates/fuzz/.*", RUST, None),
    (r"(crates|guest)/.*|Cargo\.(toml|lock)|\.cargo/config\.toml", RUST_READERS, None),
    (r"bench/.*|scripts/.*|fuzz/.*|rustfmt\.toml", RUST, None),
    # `rust.yml` and the Lean jobs check that their generators wrote only ignored files.
    (r"\.gitignore", RUST | LEAN, None),
    # Both jobs build `lean-pq-native`, which links both proved crates, assembled by `proved_build`. The signature job
    # also runs the Go bindings and checks the published headers (`formal/Proofs/lean_sig_asm/run/empirical-check.sh`).
    (r"bindings/(Cargo\.(toml|lock)|\.cargo/config\.toml|README\.md|(native|rust|proved_build|proved_sphincs|proved_vm)/.*)",
     {"sig_asm", "vm_asm"}, None),
    (r"bindings/go/.*|bindings/(nim|zig)/include/.*", {"sig_asm"}, None),
    (r"bindings/.*|docs?/.*|\.agents/.*|\.claude/.*|.*\.md|LICENSE-[A-Z]+|\.release-please-manifest\.json"
     r"|release-please-config\.json", NONE, None),
]
RULES = [(re.compile(pattern), frozenset(groups), name) for pattern, groups, name in RULES]

# A job of a workflow, its `jobs:` key indented by two spaces; the group of `changes.yml` that its `if:` reads; a file
# of `.github` that it calls, runs or names.
JOB = re.compile(r"^  [A-Za-z_][\w-]*:", re.M)
OUTPUT = re.compile(r"needs\.changes\.outputs\.(\w+)")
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
    groups = frozenset(OUTPUT.findall(body))
    for job in JOB.split(body)[1:]:
        yield frozenset(OUTPUT.findall(job)) or groups, frozenset(GITHUB_FILE.findall(job))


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
    selected = select(changed(argv), dependents(root))
    for group in GROUPS:
        print(f"{group}={'true' if group in selected else 'false'}")


if __name__ == "__main__":
    main(sys.argv[1:])
