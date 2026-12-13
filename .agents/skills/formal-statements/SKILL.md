---
name: formal-statements
description: Write or change a Lean definition or theorem statement in leanVM's formal/, above all in the trusted statement (formal/leanvm/Security, formal/leanvm/Spec, formal/leanvm/Theory and each application's formal/apps/<app>/<Root>/Statement/), the specification the Rust follows. Use when asked to state, specify, define, formalize or change what is proved, to add or drop a hypothesis, to change an end theorem (a Theorems structure, in formal/leanvm/Security/LeanVm.lean, formal/leanvm/Theory/<Component>/Theorems.lean or an application's Statement/Theorems.lean), or when a proof seems to need a statement change. Covers sources, hypotheses, vacuity and tautology checks, and the statement-change protocol.
---

# Write a statement

The statement is the deliverable, and the proof is replaceable. A wrong statement makes every proof of it worthless, and no build finds it. So write the statement, check that it means what it should, then prove it. If the proof is hard, the statement does not move.

The rules are `formal/CONTRIBUTING.md`, "Keep the trusted base small", "Change the statement" and "The Lean and the Rust". This skill is the procedure. Proof mechanics are `formal-proofs`'s.

**Done means:** every new or changed declaration cites its source (a `doc/leanvm` label, a paper) by name; each hypothesis has a reason; one witness satisfies all the hypotheses together; the substitution test fails; a change to the statement is stated clearly in the pull request, with the reason.

## 1. The Lean is the specification

The statement is the source of truth: leanVM's `formal/leanvm/Security`, `formal/leanvm/Spec` and `formal/leanvm/Theory`, and each application's `Statement/` (`formal/README.md`, "The trees"). Write it first, from `doc/leanvm`, the papers and your own reasoning, never by translating the Rust. Then make the Rust and the guest comply, in the same pull request (`formal/AGENTS.md`, "Changing the spec"). The differential tests are evidence that they do, not proof.

Keep the Lean easy to compare with the Rust: for the verifier, the ISA, the executor, hash inputs, the proof's bytes and protocol parameters, use the same structure, names and order of operations, so a disagreement shows. [`references/lean-and-rust.md`](references/lean-and-rust.md) lists the pitfalls.

If the Lean and the Rust disagree, the Rust has a bug, or the statement must change by "Change the statement". Report it: never edit either side silently to make them agree.

## 2. Definitions and hypotheses

- State the meaning (what is computed, what holds), and prove the operational form (constraints, a loop, a table) equal to it as a lemma.
- Prefer the shortest form a domain expert recognises. A definition that needs a paragraph to justify its shape is usually two definitions.
- For each hypothesis, write down the instance that breaks without it, or the obligation the caller owes. If you cannot, drop it.
- When a proof seems to need a new hypothesis or a weaker conclusion, check the move against "Change the statement". If it is ruled out, prove the statement, refute it (a counterexample is a result), or leave it out and say so.
- `Statement/` has no library: write `Nat`, `List` and `List.ofFn ... |>.sum`, no `∑`, `Finset` or Mathlib idiom. Write a game in `Rpm`, add its `Vcv` copy in the proofs' `Vcv` module and prove `_iff_vcv`. Pin the end theorem in the project root's `#guard_msgs`, `check-all.sh`, `lean.yml` and `axiom-pins.txt`. A redefinition of a library object gets a bridge lemma, listed in `formal/AGENTS.md` (`formal/CONTRIBUTING.md`, "Write a statement in the statement's own terms").

## 3. Check it means something

Vacuity and tautology both compile. Run the checks of [`references/vacuity.md`](references/vacuity.md) on every statement with a hypothesis:

1. Build one witness for all the hypotheses together, at the deployed parameters, and keep it as a guard theorem in the project's `tests/`.
2. Try `trivial`, `simp`, `decide`, `aesop` and `exact?` on the statement. A proof that ignores the main hypotheses means the statement is weaker than it looks.
3. Find unused hypotheses: delete each and rebuild.
4. The substitution test: replace the object by another of the same shape. If the same proof still works, the statement restates rather than specifies.
5. An error bound is below one at the deployed parameters. A predicate that must reject something has a rejected case in the tests.

## 4. Changing the statement

If you change the statement, say so clearly in the pull request: the old and the new statement, and why. Give the witness from section 3 and update `formal/LIMITATIONS.md` if a limitation changes. A change only to docstrings or comments needs none of this. Keep each file in its tree (`formal/AGENTS.md`, "Statement"): `Security` holds only leanISA, the permutation model, the cost machine, the SNARK notion for leanISA and the main theorem; what an implementer needs goes in `Spec`, a component statement the proofs go through in `Theory`; and follow the import rule there.

Read each docstring of a `Theorems` field you touched as someone who does not read Lean daily: does it say in words what the field means and what it assumes?
