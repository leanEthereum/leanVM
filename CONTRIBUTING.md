# Contributing to leanVM

leanVM is a minimal VM and recursive SNARK. Lean 4 proofs, in the random-permutation model, show its knowledge soundness and the security of the schemes it aggregates. These rules are for every contributor, human or agent, and for every part of the repository. Three other documents hold the rest:

- [`AGENTS.md`](AGENTS.md): the working rules (the layout, the commands, what must change together, the versions).
- [`WRITING.md`](WRITING.md): how to write prose, from a doc comment to a review comment.
- [`formal/AGENTS.md`](formal/AGENTS.md): the build and the gate of the Lean proofs.

## The bar

- Read the source before you write. Every definition, value and rule you add has a source you read: a section of `doc/leanvm`, a paper, a Rust item, an upstream specification.
- If two sources disagree, or one is ambiguous, stop and say so. Do not pick one silently.
- Never claim a check passed unless you ran it and saw it pass. Quote the command and its result.
- Never invent a citation, a section number, a test vector or a known answer. A value that the code under test computed is not a known answer for it.
- Keep a change small and on topic. A refactor, a rename or a fix found on the way is its own pull request.

A question costs minutes. A plausible guess that gets merged costs far more.

## AI agents

- The person who opens a pull request is responsible for every line of it, however it was written. Agent-written code meets the same bar as any other.
- That person can explain each line and justify each design decision without the agent. "The agent wrote it" does not answer "why is this line here".
- The description says which agents were used, and for what.
- Before requesting review, read the whole description and check it against the diff.
- Keep plans, handoff notes, session logs and scratch files out of the contribution. The code and its documents describe what is there now. How it got there goes in the commit message.
- An agent's draft does not authorize posting a comment, opening or merging a pull request, or approving one. A person decides each.
- Agents read [`AGENTS.md`](AGENTS.md), whose "Skills" section lists the repository's skills. The skills are plain Markdown in [`.agents/skills/`](.agents/skills/), for any agent. `.claude/skills/` holds stubs that point Claude Code to them.

## Pull requests

- The title is a conventional commit (`feat:`, `fix:`, `docs:`, `ci:`, `perf:`, `refactor:`, `test:`, `chore:`), which `.github/workflows/pr-title.yml` checks. A breaking change of a public API or a stored format takes `!`. A protocol break takes `feat(protocol):` ([`AGENTS.md`](AGENTS.md), "Versions"). A scope names the crate or the area: `fix(verifier):`, `docs(formal):`.
- [`AGENTS.md`](AGENTS.md), "What must change together", lists what moves with what: both prover trees, the three verifiers, `formal/`, the bindings. A pull request that misses one fails CI or breaks a verifier.
- The description gives a reviewer what they need, under any headings:
  - what changes and why, in two or three sentences first
  - each check you ran: its command, its result and the commit it ran on
  - the known gaps: what is not done, not checked or still open
  - for a change to what `formal/Statement/` states, the statement before and after in a `text` block, and how the two relate (equivalent, stronger, weaker)

  One shape that works: The problem, The idea, Example (one small case with real values), For reviewers (the decisions to question), Checks. A bug fix can say the same under The bug and Evidence.
- Claim only what a check or a source shows. Leave out what the diff already shows.
- A measurement (a time, a size, a speedup) goes in the commit message or the description, never in code or comments ([`WRITING.md`](WRITING.md), C6).
- A pull request adds no file over 1 MiB and commits no file that `.gitignore` ignores (`.github/workflows/size.yml`). What a script writes is generated before use, not committed.

## Rust changes

- [`AGENTS.md`](AGENTS.md), "Building and testing", lists the gates (`cargo testall`, `cargo clippyall`, `cargo docall`, `cargo fmt --all`, `cargo machete --with-metadata`). Run the ones that cover your change, in `--release` for anything that touches the VM, and give their results.
- An optimization lands in the experimental prover alone. A protocol change lands in both prover trees, which must give the same proof bytes (`bench/tests/identical_proofs.rs`).
- A new user-facing item is a re-export in `crates/lean_vm/src/lib.rs`, used in `crates/lean_vm/tests/api.rs`.
- A change to the shared crates' public API or dependencies also changes `bindings/` (`bindings/README.md`).
- Commit a test only if it guards against a future regression.

## Performance changes

- Measure the base and the branch on the same machine, with the same command, and give both in the description, with the machine and the command.
- Compare schemes and changes by the VM cycle counts that the benchmarks report. Timings come from the `tracing` span tree (`--tracing`, `BENCH_TRACING=1`).
- CI (`.github/workflows/bench.yml`) compares every pull request with its base on an x86-64 and an arm64 runner and posts the result. A claim in the description agrees with that comment, or says why it differs.
- An x86-only `cfg` arm does not compile on an Apple machine. Type-check it for `x86_64-unknown-linux-gnu` before pushing ([`AGENTS.md`](AGENTS.md), "Building and testing").

## Protocol changes

A change that makes old proofs or signatures stop verifying or aggregating bumps `PROTOCOL_VERSION` in `crates/aggregation/src/lib.rs` and takes a `feat(protocol):` title. A change to the protocol itself also changes both prover trees, the three verifiers and `formal/`, in the same pull request ([`AGENTS.md`](AGENTS.md), "What must change together"). The `protocol-change` skill lists every step.

## The specification

`doc/leanvm/` is the leanVM specification, in LaTeX. Crates cite its labels, so a renamed label changes every crate that cites it. A renamed term changes both provers, `crates/verifier`, the Lean verifier and the guest ([`AGENTS.md`](AGENTS.md), "What must change together"). [`WRITING.md`](WRITING.md), "Mathematics and the specifications", covers symbols and labels.

## Writing

Prose follows [`WRITING.md`](WRITING.md). `.github/workflows/writing.yml` runs `scripts/check-writing.py` on the Markdown and the Lean comments that a pull request changes, and on its description. The check reports suggestions and never fails on one. To run it before you push (for a stacked branch, replace `origin/main` with the branch that the pull request targets):

```sh
python3 -I scripts/check-writing.py --base origin/main
python3 -I scripts/check-writing.py --stdin description < description.md
```

## Reviews

- A review comment gives one finding: where it is, what goes wrong and in which case, and the change it suggests. It says whether the finding blocks the merge ([`WRITING.md`](WRITING.md), G5).
- A review that an agent drafted is posted by a person who read it and agrees with it, and it says which agents helped.
- People approve and merge. An agent does neither.

## Defects found upstream

Report a defect in an upstream specification or library (Mathlib, ArkLib, CompPoly, PolyFun, VCVio, Clean, EthLib, a paper) to its owner, instead of working around it silently. Give the file and line, or the section, on both sides. Check that it is still there at the upstream's head and that no issue already reports it. Record any divergence that leanVM keeps until it is fixed.

## Security

A security issue, in leanVM or upstream, is never reported in a public issue or pull request. Report it privately to the maintainers, through GitHub's private vulnerability reporting if the repository enables it.

## Formal verification

`formal/` holds the Lean 4 proofs. Its trusted statement, `formal/Statement/`, and [`formal/LIMITATIONS.md`](formal/LIMITATIONS.md), what that statement does not prove, are what a reviewer reads. A change to the statement changes what is proved. Read [`formal/AGENTS.md`](formal/AGENTS.md) before contributing there.
