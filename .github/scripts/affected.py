#!/usr/bin/env python3
"""Prints the CI jobs that a pull request can affect, as `group=true` or `group=false` lines for `$GITHUB_OUTPUT`.

  python3 -I .github/scripts/affected.py             # in CI: the merge commit against its first parent
  python3 -I .github/scripts/affected.py BASE HEAD   # the files changed from BASE to HEAD

`changes.yml` runs it for `lean.yml`, `rust.yml` and `bench.yml`, which skip a job only when its group is `false`. It
selects every group on any event but a pull request, when the diff cannot be computed, for a file that no rule below
recognizes, and for a change to itself, its test or a workflow it gates. A push to `main` runs everything: a run
replaced in the queue (`concurrency`) may have held a change that the next push's diff does not show.
"""

import os
import re
import subprocess
import sys
import tomllib

# One group per gated job: `lean.yml`'s Lean jobs (`sig_asm` is `lean-sig-asm-formalization`, `stack_offsets_x64`
# `lean-stack-offsets-x64-formalization`), every job of `rust.yml`, and `bench.yml`'s.
LEAN = frozenset({"statement", "common", "lean_xmss", "lean_sphincs", "lean_da", "lean_vm", "sig_asm",
                  "stack_offsets_x64"})
GROUPS = ("statement", "common", "lean_xmss", "lean_sphincs", "lean_da", "lean_vm", "sig_asm", "stack_offsets_x64",
          "rust", "bench")
ALL = frozenset(GROUPS)
NONE = frozenset()

# The group of each Lean project, a directory of `formal/` with a `lakefile.toml`.
PROJECT_GROUP = {
    "Statement": "statement",
    "common": "common",
    "lean_xmss": "lean_xmss",
    "lean_sphincs": "lean_sphincs",
    "lean_da": "lean_da",
    "lean_vm": "lean_vm",
    "elf": "sig_asm",
    "lean_sig_asm": "sig_asm",
    "stack_offsets_x64": "stack_offsets_x64",
}

RUST = frozenset({"rust", "bench"})
# The jobs that read the Rust workspace: `statement` and `lean_vm` run `guest-export`, which writes `Statement/Data`
# from it (no other project imports that data), and `lean_vm` checks its transcriptions against the Rust.
RUST_READERS = RUST | {"statement", "lean_vm"}
# `lakefile-scan.py` reads every project's lakefile and manifest: the `statement`, `sig_asm` and `stack_offsets_x64`
# jobs run it. `statement-scan.py` reads every project's statement files and CODEOWNERS: the `statement` and `sig_asm`
# jobs run it, and the `stack_offsets_x64` job does not.
SCANS = frozenset({"statement", "sig_asm", "stack_offsets_x64"})
STATEMENT_SCANS = frozenset({"statement", "sig_asm"})

# First match wins: (path pattern, groups, the pattern's group naming the Lean project whose dependents it adds).
RULES = [
    (r"\.github/scripts/(test_)?affected\.py"
     r"|\.github/workflows/(changes|lean|rust|bench|sig-asm-proofs|stack-offsets-x64-proofs)\.yml", ALL, None),
    (r"\.github/CODEOWNERS", STATEMENT_SCANS, None),
    (r"\.github/actions/proved-assembly/.*", {"sig_asm"}, None),
    # The other workflows have their own triggers; `bench-comment.yml` runs the default branch's `pr_comment.py`.
    (r"\.github/.*", NONE, None),
    # Read by `crates/verifier`'s test `whir_table`.
    (r"formal/(?P<p>Statement)/LeanVmVerifier\.lean", RUST, "p"),
    (r"formal/(?P<p>lean_vm)/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerDeployedTable\.lean", RUST, "p"),
    (r"formal/.*\.md", NONE, None),
    (r"formal/(tools/.*|check-all\.sh|lake-build\.py|lakefile\.lean|lake-manifest\.json|lean-toolchain|\.gitignore)",
     LEAN, None),
    # `guest-export`, which the `statement` job runs.
    (r"formal/(?P<p>lean_vm)/scripts/(Cargo\.(toml|lock)|guest-export/.*)", {"statement"}, "p"),
    # A `lakefile.lean` too, which Lake can read instead of a `lakefile.toml`.
    (r"formal/(?P<p>[^/]+)/(lakefile\.(toml|lean)|lake-manifest\.json|lean-toolchain)", SCANS, "p"),
    (r"formal/(?P<p>[^/]+)/(.+/)?Statement(/.*|\.lean)", STATEMENT_SCANS, "p"),
    (r"formal/(?P<p>[^/]+)/.*", NONE, "p"),
    # `formal/lean_sig_asm/rustc/build.sh` compiles them into the assembly that `lean_sig_asm` proves.
    (r"crates/(keccak256|lean_xmss|lean_sphincs)/src/.*", RUST_READERS | {"sig_asm"}, None),
    (r"(crates|guests)/.*|Cargo\.(toml|lock)|\.cargo/config\.toml", RUST_READERS, None),
    (r"bench/.*|scripts/.*|rustfmt\.toml", RUST, None),
    # `rust.yml` and `lean_vm` check that their generators wrote only ignored files.
    (r"\.gitignore", RUST | {"lean_vm"}, None),
    (r"bindings/.*|docs?/.*|\.agents/.*|\.claude/.*|.*\.md|LICENSE-[A-Z]+|\.release-please-manifest\.json"
     r"|release-please-config\.json|pyrightconfig\.json", NONE, None),
]
RULES = [(re.compile(pattern), frozenset(groups), project) for pattern, groups, project in RULES]


def lean_groups(formal):
    """Maps each Lean project to the groups of the projects that require it (`[[require]] path`), directly or not,
    itself included, or to `None` if one of them has no group."""
    requires = {}
    for name in os.listdir(formal):
        lakefile = os.path.join(formal, name, "lakefile.toml")
        if os.path.isfile(lakefile):
            with open(lakefile, "rb") as f:
                requires[name] = {os.path.basename(os.path.normpath(r["path"]))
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


def classify(path, projects):
    """The groups that a change to `path` can affect, or `None` if no rule recognizes it. `projects` is
    `lean_groups`'s map."""
    for pattern, groups, project in RULES:
        match = pattern.fullmatch(path)
        if match:
            if project is None:
                return groups
            dependents = projects.get(match[project])
            return None if dependents is None else groups | dependents
    return None


def select(paths, projects):
    """The groups that a change to `paths` can affect, every one if `paths` is `None` or holds a path that no rule
    recognizes."""
    if paths is None:
        return ALL
    selected = set()
    for path in paths:
        groups = classify(path, projects)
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
    selected = select(changed(argv), lean_groups(os.path.join(root, "formal")))
    for group in GROUPS:
        print(f"{group}={'true' if group in selected else 'false'}")


if __name__ == "__main__":
    main(sys.argv[1:])
