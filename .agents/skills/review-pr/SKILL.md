---
name: review-pr
description: Review a leanVM pull request or branch, your own or someone else's, in any part of the repository, formal/ included. Passes for correctness, what must change together, the repository's rules, performance, the statement, the Lean against the Rust, trust, the description's claims, and simplicity. Findings with a severity, a file and line, and a failure scenario. Use when asked to review, audit or check a leanVM pull request, diff or branch.
---

# Review a change

Review the diff, not the repository. Look elsewhere only to check a specific claim. Run the passes independently: a finding in one does not end another. The rules are [`AGENTS.md`](../../../AGENTS.md) and [`CONTRIBUTING.md`](../../../CONTRIBUTING.md), and for `formal/` also [`formal/AGENTS.md`](../../../formal/AGENTS.md) and [`formal/CONTRIBUTING.md`](../../../formal/CONTRIBUTING.md).

**Done means:** every pass ran on every changed file it concerns; each finding has a severity, a `file:line`, the defect and a failure scenario; the claims you could not check are listed; nothing was approved, merged or posted without the person's go-ahead.

## Get the diff

Locally, against the branch that the pull request targets (`origin/main`, or the parent of a stacked branch):

```sh
base=$(git merge-base "${TARGET:-origin/main}" HEAD)
git diff --stat "$base" && git diff "$base"
```

For a pull request `N` into `BASE`:

```sh
gh pr view N --json title,body,baseRefName,headRefOid
git fetch origin BASE "pull/N/head:pr-N"
git diff --stat "origin/BASE...pr-N" && git diff "origin/BASE...pr-N"
git show "pr-N:path/to/file"
```

## Pass A: correctness

Read each changed function whole, at the head. Look for:

- an off-by-one in a size, a bound, a padding rule or a power of two
- an unchecked length, index or count read from a proof or from a user
- a panic, `unwrap` or `expect` on input that a caller or a proof controls
- characteristic two: in `K` and `E`, `x + x = 0` and `-x = x`, so a prime-field identity may not hold
- a behaviour change that no test covers, or a test weakened, deleted or made unable to fail
- an expected value regenerated from the code under test

## Pass B: what must change together

Match the diff against `AGENTS.md`, "What must change together". A missing companion change is a finding. Check `CONTRIBUTING.md`, "Versions": does the change need `PROTOCOL_VERSION`, a `feat(protocol):` title or a `!`?

## Pass C: the repository's rules

Check the diff against `AGENTS.md`, "Layout" (its rules), "Three verifiers, one protocol" (security, Fiat-Shamir, the Rust verifier, the guest), "Allocator and thread pool" and "Building and testing" (timing). Read the sections: these lists drift. The rules most often broken:

- a grind, a Fiat-Shamir label, or data from the proof stream observed again
- a check in `crates/verifier` outside `Transcript::checked`
- a hinted value in the guest that no constraint pins
- `unsafe`, `core::arch`, uninitialized memory or per-machine tuning in the stable tree or the verifier
- a second thread pool, rayon or nested dispatch
- a crate that lost its `no_std` build

## Pass D: performance

For a performance change: the optimization is in the experimental tree alone and both trees give the same bytes; the description gives the base and the branch on one machine, with the command, and agrees with the CI benchmark comment; no measurement is in code, a comment or `AGENTS.md`.

## Pass E: the statement (formal/)

Did the statement under `formal/` change (`formal/leanvm/Security`, `formal/leanvm/Spec`, `formal/leanvm/Theory`, or an application's `formal/apps/<app>/<Root>/Statement/`)? (`Spec/Common/Fast/` holds proved `@[csimp]` fast forms of the statement's definitions; the gate checks it holds nothing else, so a reviewer may skip it.) Did the guest or the zkDSL compiler change, which reaches it through the generated `Guest/Statement/Data/`? Then what is proved may have changed. A change to `Security` changes what one reads to be convinced leanVM is secure; a change to `Spec`'s verifier changes what the main theorem is about, and is read as closely. The prover folders (`Spec/*/Prover/`) are reviewed only as a genuine prover: check that it still computes an honest proof, not how. Check against `formal/CONTRIBUTING.md`, "Keep the trusted base small" and "Change the statement":

- Compare old and new for each changed definition and theorem, quantifiers and their order included. Look for each move that "Change the statement" rules out.
- Is there one witness for all the new hypotheses together? Does the substitution test fail? Any degenerate form? (`formal-statements`, `references/vacuity.md`.)
- Does the description say clearly that the statement changed, give the old and the new statement, matching the diff, and say why? Is `LIMITATIONS.md` in step?
- Does the trusted base grow, and does the description say why?

## Pass F: the Lean and the Rust (formal/)

Where the change touches an object both carry (verifier, ISA, executor, hash inputs, encodings, parameters), read the Lean, then the Rust or the guest at the pull request's commit, and check that they agree: names, order of operations, every check, every transcript observation and its order, sizes and padding, byte and limb order, defaults where the Rust fails (`!`, `panic!`, junk values). `formal-statements`, `references/lean-and-rust.md`, lists the pitfalls. A disagreement is a finding: the Rust has a bug, or the statement must change. A citation by line number, or a Rust citation in the statement's comments, is a finding.

## Pass G: trust and maintainability (formal/)

- No proof escape, new axiom or kernel-skipping option. Each new `set_option maxHeartbeats`, `maxRecDepth` or `synthInstance` profiled first and on one declaration (`formal/AGENTS.md`).
- No generated file edited by hand. A changed generated file comes with its generator's change.
- A check, test or CI step weakened or made unable to fail; a new check without a planted violation it catches.
- `formal/CONTRIBUTING.md`, "Write proofs that can be repaired" and "Comments and names": positions instead of stable names, a proof copied per instance, unfolding instead of the contract, long proofs without named steps, non-terminal bare `simp`, proof helpers made public, docstrings that narrate, history or planning codes.

## Pass H: claims and writing

- Check every claim in the title and the description against the diff and the evidence: "proves", "no new axioms", "unchanged", "equivalent", "faster", each check listed as passing. A claim without evidence, or one the diff contradicts, is a finding. So is a change the description does not mention, and a change to proofs or generators without its build cost (instructions before and after).
- Check new prose against `CONTRIBUTING.md`, "Writing": history in reference text (`C3`), a measurement in code (`C5`), a claim stronger than its evidence (`C2`), a symbol or label that changes meaning (`M1`, `D3`).

## Pass I: minimality and simplicity

Is there a smaller or simpler change that solves the problem? Code, generality, options or tests the change does not need, a helper used once, or a duplicate of an existing item is a finding, with the simpler change.

## Findings

- **important**: a defect the change adds or makes worse: a wrong result, a soundness or security gap, a weakened or vacuous statement, a Rust that departs from the statement, a missing companion change, a false claim
- **pre-existing**: a defect the change did not add but touches
- **nit**: a minor issue, or a finding you could not make concrete

Each finding gives its severity, `file:line`, the defect in one sentence, and a failure scenario: the input, edit or reading under which it goes wrong. A finding without a scenario is a nit at most. Rank by severity.

```text
## review: <N findings: I important, P pre-existing, K nits>

1. [important] crates/verifier/src/whir.rs:120: <the defect>.
   Scenario: <what goes wrong, concretely>.
   Suggested change: <the change>.

Not checked: <claims or files you could not check, and why>.
```

A review comment posted on GitHub gives one finding (`CONTRIBUTING.md`, "Writing", G1). A person posts it.
