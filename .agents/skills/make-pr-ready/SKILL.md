---
name: make-pr-ready
description: Make a leanVM branch ready for review, in any part of the repository (the Rust crates, the prover trees, the verifier, the guest, the bindings, the specification, formal/). Checks the scope, what must change together, the gates for what changed, the versions, the writing, the title and the description, then reviews the diff. Use when finishing work, before opening a pull request or marking one ready, or when asked to write or check a pull request's title or description.
---

# Make a branch ready for review

A green CI run does not find a missing companion change, a stale reference or a claim that the description cannot back. This pass finds them before a reviewer spends time on the branch. The rules are [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) and [`AGENTS.md`](../../../AGENTS.md). The writing rules are [`WRITING.md`](../../../WRITING.md).

**Done means:**

- every file in the diff belongs to the change, and no scratch file is in the branch
- every companion change that `AGENTS.md` lists for the diff is in the branch
- the gates for what changed pass, and the description quotes their commands and results
- `PROTOCOL_VERSION` and the title follow `AGENTS.md`, "Versions"
- the title is a conventional commit, and the description gives what `CONTRIBUTING.md` asks for and claims only what a check shows
- `review-pr` on the diff leaves no important finding, or the description says why one stands
- nothing was pushed, opened or posted without the person's go-ahead

## 1. Scope

Compare with the branch that the pull request targets. That is `origin/main` for an ordinary branch. For a stacked branch, it is the parent branch, which `gh pr view --json baseRefName` names once the pull request is open. Comparing a stacked branch with `origin/main` counts the parent's changes as this branch's.

```sh
target=${TARGET:-origin/main}
base=$(git merge-base "$target" HEAD)
git diff --stat "$base"
git status --short
```

Every file belongs to the change. Remove plans, notes, logs and probes, and do not add untracked scratch files. A refactor or a fix found on the way is its own pull request.

## 2. What must change together

Read `AGENTS.md`, "What must change together", then match the diff against it. Each trigger below names the `AGENTS.md` item to read. That item, not this table, says what the change needs.

| The diff touches | Read in `AGENTS.md` |
| --- | --- |
| anything that changes proof bytes, signatures, keys or the guest's bytecode | "Anything that breaks old proofs or signatures", and "A protocol change" if the protocol itself changes |
| `crates/verifier`, the guest, the hash inputs of `lean_xmss` or `lean_sphincs`, either tree's `cpu/execute.rs`, `isa::export_hints`, `aggregation`'s `node.rs`, `hints.rs`, `child.rs` or `deferred.rs`, the wire encoding | "Rust that `formal/` transcribes" |
| `crates/zkdsl_compiler`'s accepted language or output | "The zkDSL compiler's accepted language or output" |
| a new file in `crates/zkdsl_compiler/tests/programs/` | "A new program in `crates/zkdsl_compiler/tests/programs/`" |
| `placements_of`, the schema, `crates/verifier/src/layout.rs` | "The layout" |
| a renamed term or label in `doc/leanvm` | "A rename in the leanVM document" |
| a manifest under `crates/experimental_prover/`, or `keccak256`'s or `fiat_shamir_prover`'s | "An experimental crate's manifest" |
| a new `cfg(target_feature)` | "A new `cfg(target_feature)` gate" |
| a public item or a dependency of a shared crate | "The shared crates' public API or their dependencies" |
| `tests/<crate>/ethlib/` in `lean_xmss` or `lean_sphincs` | "EthLib's test vectors" |
| a new user-facing item | the rule on re-exports in `crates/lean_vm/src/lib.rs` |

These commands list the triggers in a diff:

```sh
git diff --name-only "$base" | sort
git diff "$base" -- '*.rs' | grep -nE '^\+.*(pub (use|fn|unsafe fn|struct|enum|trait|const|static|type|mod)|cfg\(target_feature)'
```

## 3. The gates for what changed

Give each gate its own log, and print its exit status. A pipe into `tail` hides the status:

```sh
log=$(mktemp -d)
cargo clippyall > "$log/clippy.log" 2>&1; echo "clippy exit $?"
(cd formal && ./check-all.sh lean) > "$log/formal.log" 2>&1; echo "formal exit $?"
```

| What changed | Gates |
| --- | --- |
| any Rust | `cargo fmt --all --check`, `cargo clippyall`, `cargo docall`, `cargo machete --with-metadata` |
| a crate's behaviour | `cargo test --release -p <package>` (the `name` in the crate's `Cargo.toml`, such as `aggregation` or `leanvm-bench`), then `cargo testall` before review |
| proving, aggregation or the guest | `cargo test --release -p aggregation aggregate_two_to_one`, the fast end-to-end check |
| the experimental tree or a CPU tier | the tier check in `AGENTS.md`, "Building and testing" (`identical_proofs` under `scripts/tier-rustc`) |
| an x86-only `cfg` arm | the `x86_64-unknown-linux-gnu` type-check in `AGENTS.md` |
| `bindings/` | the commands in `bindings/README.md`, run from `bindings/` |
| `doc/leanvm` | `(cd doc/leanvm && latexmk -pdf main.tex)`, and `make-drafts.sh` after a section is added, renamed or renumbered |
| `formal/`, or Rust that `formal/` transcribes | the gate in `formal/AGENTS.md`, "Commands": `./check-all.sh lean` for the Lean projects, and `./check-all.sh vectors` when the verifier, the guest or other transcribed Rust changed |
| performance | the benchmark commands in `AGENTS.md`, "Benchmarking", on the base and on the branch |

Record each command, its exit status and the commit it ran on. A gate you did not run goes in the description as not run.

## 4. Versions

- Take the version bump and the title from `AGENTS.md`: "Versions", and the title rule in "Building and testing". Do not decide them here.
- `protocol_version_pins_the_guest` fails when the guest's compiled bytecode changed, which is a break.
- The `known_answer` tests of `lean_xmss` and `lean_sphincs` fail when the bytes of their pinned key or signature changed. That is evidence of a break, not proof of one. Whether a signature made before the change still verifies is a separate interoperability check. To make it, sign on the base commit and verify on the branch.
- If the protocol itself changes (the proof system, the transcript, the layout, a check of the verifier), follow `protocol-change`.
- Do not edit the bindings' version. release-please sets it from the titles.

## 5. Stale references

For every item, file, label or path that the diff deletes or renames, search the repository:

```sh
git grep -n 'old_name' -- ':!*.lock'
```

Update `AGENTS.md`, the READMEs, the skills, the specification and `formal/` where they name it.

## 6. Writing

Apply [`WRITING.md`](../../../WRITING.md) to every comment, doc comment and document that the diff adds, with the `write-technical-prose` skill. Then run the checker on the branch:

```sh
python3 -I scripts/check-writing.py --base "$target"
```

Read each suggestion in context and leave clear, correct text as it is. Check by hand what the checker does not cover: Rust comments, LaTeX, measurements in code (C6) and history in reference text (C3).

## 7. Title and description

- The title is a conventional commit, with a scope where one area is touched (`CONTRIBUTING.md`, "Pull requests", and `WRITING.md`, G1).
- The description gives what `CONTRIBUTING.md` asks for. First, what changes and why. Then each check with its command, result and commit, and the known gaps. For a change to `formal/Statement/`, it gives the statement before and after.
- Name the agents used and what they did.
- Draft the description in a file outside the repository, and run the checker on it:

```sh
python3 -I scripts/check-writing.py --stdin description < "${TMPDIR:-/tmp}/description.md"
```

## 8. Review the diff

Run `review-pr` on the branch, as a fresh agent if you can, given only the diff and the description. Fix each important finding, or say in the description why it stands.

## 9. Hand back

Give the person the title, the description and the list of gates with their results. Push, open the pull request or mark it ready only when the person asks.
