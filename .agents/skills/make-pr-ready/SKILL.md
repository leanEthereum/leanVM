---
name: make-pr-ready
description: Make a leanVM branch ready for review, in any part of the repository, formal/ included. Checks the scope, what must change together, formal/'s statement and axioms, the gates, the versions, stale references, the writing, the title and the description, then reviews the diff. Use when finishing work, before opening a pull request or marking one ready, or when asked to write or check a pull request's title or description.
---

# Make a branch ready for review

A green CI run does not find a missing companion change, a stale reference, a changed statement or a claim that the description cannot back. This pass finds them before a reviewer spends time on the branch. The rules are [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) and [`AGENTS.md`](../../../AGENTS.md), and for `formal/` also [`formal/CONTRIBUTING.md`](../../../formal/CONTRIBUTING.md) and [`formal/AGENTS.md`](../../../formal/AGENTS.md).

**Done means:** every file belongs to the change; every companion change is in; the gates for what changed pass and the description quotes them; the title, the version and the description follow `CONTRIBUTING.md`; the review leaves no important finding, or the description says why one stands; nothing was pushed, opened or posted without the person's go-ahead.

## 1. Scope

Compare with the branch that the pull request targets: `origin/main`, or the parent branch of a stacked branch (`gh pr view --json baseRefName`).

```sh
target=${TARGET:-origin/main}
base=$(git merge-base "$target" HEAD)
git diff --stat "$base"
git status --short
```

Every file belongs to the change. Remove plans, notes, logs and probes, and do not add untracked scratch files. A refactor or a fix found on the way is its own pull request.

Then make the change minimal: remove the code, abstractions, options and tests it does not need, and prefer the simplest solution that works.

## 2. What must change together

Read `AGENTS.md`, "What must change together", and match each item against `git diff --name-only "$base"`. Also look for a new public item or `cfg(target_feature)`:

```sh
git diff "$base" -- '*.rs' | grep -nE '^\+.*(pub (use|fn|unsafe fn|struct|enum|trait|const|static|type|mod)|cfg\(target_feature)'
```

## 3. formal/: the statement, budgets and leftovers

Skip this step if the diff does not touch `formal/`, `guests/` or `crates/zkdsl_compiler`.

```sh
git diff --stat "$base" -- formal/leanvm/Security formal/leanvm/Spec formal/leanvm/Theory ':(glob)formal/apps/*/*/Statement/**' formal/LIMITATIONS.md guests crates/zkdsl_compiler
git diff "$base" -- formal | grep -nE '^\+.*(set_option (maxHeartbeats|maxRecDepth|synthInstance|linter)|@\[nolint|#(eval|print|check|reduce)\b|TODO|FIXME|no longer|used to|previously)'
```

- If the statement under `formal/` changed (`formal/leanvm/Security`, `formal/leanvm/Spec`, `formal/leanvm/Theory`, an application's `Statement/`), or a guest or compiler change reaches it through the generated `Guest/Statement/Data/`, check that what is proved changed only as intended, and that the description says so clearly, with the reason (`formal-statements`, section 4).
- Justify or remove each new budget or suppression. Remove debug commands outside `tests/`, commented-out code, `TODO`s and history words.
- For each theorem the title or the description names, run `#print axioms Name` in a temporary file outside the projects, or rely on the root file that pins it and say so. Quote the result.
- For a change to proofs or generators, compare the changed modules' instructions in `.lake/lake-build.tsv` before and after, on one machine.

## 4. The gates for what changed

Give each gate its own log, and print its exit status. A pipe into `tail` hides the status:

```sh
log=$(mktemp -d)
cargo clippyall > "$log/clippy.log" 2>&1; echo "clippy exit $?"
```

| What changed | Gates |
| --- | --- |
| any Rust | `cargo fmt --all --check`, `cargo clippyall`, `cargo docall`, `cargo machete --with-metadata` |
| a crate's behaviour | `cargo test --release -p <package>`, then `cargo testall` before review |
| proving, aggregation or the guest | `cargo test --release -p aggregation aggregate_two_to_one` |
| the experimental tree, a CPU tier, an x86-only `cfg` arm | the checks in `AGENTS.md`, "Building and testing" |
| `bindings/` | the commands in `bindings/README.md`, run from `bindings/` |
| `doc/leanvm` | `(cd doc/leanvm && latexmk -pdf main.tex)`, and `make-drafts.sh` after a section is added, renamed or renumbered |
| a few Lean modules | `lake build <Module>`, or for a heavy one `python3 -I ../../lake-build.py . <Module>` from an application's project (`../../../lake-build.py` from a project of `formal/leanvm/Proofs/`) |
| the guest | `scripts/regen-guest.sh --check` and `python3 -I scripts/check-fresh`, from `formal/apps/aggregation` |
| `formal/`, or Rust that `formal/` specifies | `./check-all.sh lean vectors` from `formal/` (`formal/AGENTS.md`, "Commands"), or the projects you touched, and say which |
| performance | the benchmark commands in `AGENTS.md`, "Benchmarking", on the base and on the branch |

Record each command, its exit status and the commit it ran on. A gate you did not run goes in the description as not run. Never quote a `--dev` build as a check.

## 5. Versions

- Take the version bump and the title from `CONTRIBUTING.md`, "Versions" and "The pull request". Do not edit the bindings' version.
- `protocol_version_pins_the_guest` fails when the guest's bytecode changed, which is a break.
- A `known_answer` failure in `lean_xmss` or `lean_sphincs` shows that pinned bytes changed, not that old signatures stop verifying: to check that, sign on the base commit and verify on the branch.
- No test pins the proof's bytes across commits (`identical_proofs` compares the two trees on one commit): judge a change to the proof format from the diff.

## 6. Stale references

For every item, file, label, declaration or path that the diff deletes or renames:

```sh
git grep -n 'old_name' -- ':!*.lock'
(cd formal && python3 -I tools/docnames.py)   # names the formal/ READMEs cite that no Lean file has
```

Update `AGENTS.md`, the READMEs, the skills, the specification and `formal/` where they name it.

## 7. Writing

Check every comment, doc comment and document that the diff adds against `CONTRIBUTING.md`, "Writing". The rules most often missed: a measurement in code (C5), history in reference text (C3), an em-dash or en-dash (P1), hard-wrapped prose (P3).

## 8. Title and description

**Keep the description as short as possible.** A few lines: what changes and why, then the checks. No restating the diff, no background the reviewer knows, no headings for a small change. Cut every sentence that does not help the reviewer decide.

- The title is a conventional commit, with a scope where one area is touched (`formal` for `formal/`). A proof-only change is `feat` or `refactor`.
- The description gives, each in a line or two, what `CONTRIBUTING.md` and, for `formal/`, `formal/CONTRIBUTING.md` ask for: what changes and why; each check with its command, result and commit; the known gaps; the agents used and what they did. For a change to the statement under `formal/`, the items of `formal/CONTRIBUTING.md`, "Change the statement". For proofs or generators, the instructions before and after.
- Claim only what a check or a source shows. Draft it in a file outside the repository.

## 9. Review the diff

Run `review-pr` on the branch, as a fresh agent if you can, given only the diff and the description. Fix each important finding, or say in the description why it stands.

## 10. Hand back

Give the person the title, the description and the gates with their results. Push, open the pull request or mark it ready only when the person asks.
