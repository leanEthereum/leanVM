---
name: formal-statements
description: Write or change a Lean definition or theorem statement in leanVM's formal/, above all in the trusted statement formal/Statement/, or transcribe Rust, the guest or doc/leanvm into Lean. Use when asked to state, specify, define, transcribe, formalize or change what is proved, to add or drop a hypothesis, to change an end theorem in Statement/Theorems.lean, or when a proof seems to need a statement change. Covers source authority, hypothesis discipline, vacuity and tautology checks, and the statement-change protocol.
---

# Write a statement

The statement is the deliverable; the proof is replaceable. A wrong statement makes every proof of it worthless, and no build finds it. So the order is fixed: write the statement, convince yourself it means what it should, then prove it. If the proof is hard, the statement does not move.

Work as the specialist the statement needs: a cryptographer or proof-system engineer for security statements and the verifier, a zkVM and compiler engineer for the ISA, the executor and the guest. The rules are `formal/CONTRIBUTING.md`, "The trusted statement"; this skill is the procedure that applies them. Proof mechanics are elsewhere (`formal-proofs`, `lean4:prove`).

**Done means:** every new or changed declaration has a source you cite by name; each hypothesis is justified; one witness satisfies all the hypotheses together; the substitution test fails; and, for a change to `formal/Statement/`, the pull request carries the four items `formal/CONTRIBUTING.md` lists.

## 1. Classify before you read a source

The order in which you read sources decides what you can still notice. Decide first which kind of content you are writing (`formal/CONTRIBUTING.md`, "Definitions", says which source is authoritative for each):

- **Transcribed**: the verifier (`Statement/Verifier/` follows `crates/verifier/src`'s modules), the ISA, the executor, hash inputs and domain separators, the wire encoding, the guest's bytecode, protocol parameters. Read the Rust (or the guest, `guests/lean_ethereum.py`) first, and copy it, do not paraphrase. Read [`references/transcription.md`](references/transcription.md) before you start.
- **Specified**: models, games, security properties, error bounds, the end statements. Form your expectation from `doc/leanvm`, the papers and your own reasoning, write the Lean, then read the Rust and compare. If you read the Rust first, say so in the description: the statement's independence is compromised.

A rough test: the hypotheses of a soundness theorem are usually transcribed, its conclusion specified.

If two sources disagree, stop and report it. A suspected Rust bug is a finding for the description and the maintainers, never an edit to either side.

## 2. Definitions

Apply `formal/CONTRIBUTING.md`, "Definitions". In practice: state the semantic form (what is computed, what holds) and prove the operational form (constraints, a loop, a table) equal to it as a lemma; prefer the shortest form a domain expert recognises, since a definition that needs a paragraph to justify its shape is usually two definitions.

## 3. Hypotheses

For each hypothesis, write down, for the description, the instance that breaks without it or the obligation the caller owes. If you cannot, it goes. When a proof seems to need a new hypothesis or a weaker conclusion, check the move against the list in `formal/CONTRIBUTING.md`, "Hypotheses": if it is there, prove the statement, refute it (a counterexample is a result), or leave it out and say so.

## 4. Check it means something

Both vacuity and tautology compile. Run the checks in [`references/vacuity.md`](references/vacuity.md) on every statement with a hypothesis:

1. Build one witness for all the hypotheses together, at the deployed parameters, and keep it as a guard theorem in the project's `tests/`.
2. Probe: state the theorem as an `example` and try `trivial`, `simp`, `decide`, `aesop`, `exact?`. A proof found without the main hypotheses means the statement is weaker than it looks.
3. Find unused hypotheses (`lean_minimal_hypotheses` if the lean-lsp tools are available, else delete each and rebuild).
4. The substitution test: replace the object by another of the same shape. If the same proof still works, the statement restates rather than specifies.
5. An error bound is below one at the deployed parameters; a predicate that must reject something has a rejected case in the tests.
6. None of the degenerate forms `formal/CONTRIBUTING.md` bans.

Before you start a proof, freeze the statement: save `#check @Name` and, for a definition, `#print Name`. After the proof, compare. Only proof bodies may differ.

## 5. Changing formal/Statement/

Ask the maintainers first. Then produce the four items of `formal/CONTRIBUTING.md`, "The trusted statement":

- the relation between old and new goes in a proof project's tests, beside `lean_vm/tests/LeanVMTests/Statement/`'s;
- the joint witness from step 4 is the second item;
- read `formal/LIMITATIONS.md` against the new statement and change what it says the statement does not prove;
- draft the before and after for the description from the frozen `#check` output.

`Statement/` holds definitions and end statements only, with restricted imports and no Rust in its comments (`formal/AGENTS.md`, "Statement").

## 6. Readable headline theorems

Read each docstring of a `Theorems` field you touched as someone who does not read Lean daily, against `formal/CONTRIBUTING.md`'s rule for them: does it say in words what the field means and what it assumes?

## Checklist

- [ ] Classified as transcribed or specified, and read in that order; the description says if not.
- [ ] Every source cited by name, none by line number; an external one pinned.
- [ ] Every hypothesis justified in writing; none added and no conclusion weakened for a proof's sake.
- [ ] One witness for all the hypotheses, kept in tests; the probe and the substitution test run.
- [ ] Disagreements with a source reported as findings, not absorbed.
- [ ] For `Statement/`: the four items, and the frozen `#check`/`#print` unchanged by proof work.
