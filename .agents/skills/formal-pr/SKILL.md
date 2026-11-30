---
name: formal-pr
description: Make a leanVM branch that touches formal/ ready for review. Runs the report tool and the right gates, checks the axioms of every theorem the description names, sweeps stale references, writes the description and title, and reviews the diff. Use when finishing formal/ work, before opening or marking ready a pull request, or when asked to write or check a formal/ PR description.
---

# Make a formal/ branch ready for review

A green build does not find a wrong statement or a false claim in the description. This is the pass that does, before a reviewer spends time on it. The rules are `CONTRIBUTING.md` ("Pull requests") and `formal/CONTRIBUTING.md`.

**Done means:** the gates for what changed pass and their results are in the description; every theorem the description names has the axioms it claims; no stale reference remains; the description gives what `CONTRIBUTING.md` asks for and claims only what a check shows; the title is a conventional commit; `formal-review` on your own diff leaves no important finding; no scratch file is in the branch.

## 1. Scope

`git diff --stat $(git merge-base origin/main HEAD)`. Every file belongs to the change. Plans, notes, logs, probes and scratch files come out (`git status` shows untracked ones; do not add them). A refactor or fix found on the way is its own pull request.

## 2. The report

From the repository root: `python3 -I formal/tools/pr-report.py`. Read each section. Remove leftovers it lists (debug commands, commented-out code, history words), justify or remove each new budget, and if it lists a change to the statement's files, or a guest or compiler change that can reach it, make sure what is proved changed only as intended and agreed (`formal-statements`, section 5).

## 3. The gates for what changed

Commands are in `formal/AGENTS.md` ("Commands"). Build the changed modules first, then the gate:

- a few modules: `lake build <Module>` (or `python3 -I ../lake-build.py . <Module>` for heavy ones) in their project;
- a guest change: `scripts/regen-guest.sh --check` and `python3 -I scripts/check-fresh` from `formal/lean_vm`;
- before review: `./check-all.sh lean vectors` from `formal/`, or the projects you touched (`./check-all.sh lean_vm`, ...) and say which.

Run each as `cmd > log 2>&1; echo "exit $?"`: a pipe into `tail` hides a failure. Never quote `--dev` results as a check.

## 4. Axioms of what you claim

For each theorem the title or description names, run `#print axioms Name` in a temporary file outside the projects (or rely on the root file that pins it, and say so). A file without `sorry` can still depend on an admission in an import. Quote the result.

## 5. Stale references

For every declaration, file, module or path you deleted or renamed, search for it in `formal/` (Lean, `LIMITATIONS.md`, `AGENTS.md`, `README.md`, notes), the skills and the root docs:

```sh
git grep -n 'OldName' -- formal .agents AGENTS.md CONTRIBUTING.md README.md
python3 -I tools/docnames.py          # from formal/: names the READMEs cite that no Lean file has
```

Also search the diff for status words (skeleton, still open, not yet proven), planning codes and history text, and rewrite them to describe what is there now.

## 6. The description

Give what `CONTRIBUTING.md` ("Pull requests", "AI agents") asks for, under the headings that suit the change: what changes and why; each check with its command, result and the commit it ran on; the known gaps; for a change to a definition or statement in `formal/Statement/`, the items of `formal/CONTRIBUTING.md`, "The trusted statement"; the agents used and how. Claim only what a check or source shows; leave out what the diff shows. Draft it in a file outside the repository.

## 7. The title

As `CONTRIBUTING.md` ("Pull requests") says, with scope `formal`. `pr-title.yml` accepts the standard types (`feat`, `fix`, `refactor`, `perf`, `test`, `docs`, `ci`, `chore`, ...), so a proof-only change is `feat` or `refactor`, not `proof`.

## 8. Review your own diff

Run `formal-review` on the branch, as a fresh agent if you can, given only the diff and the description. Fix each important finding, or say in the description why it stands. Then request review.
