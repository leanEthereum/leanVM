---
name: formal-statements
description: Write or change a Lean definition or theorem statement in leanVM's formal/, above all in the trusted statement, formal/Spec/ (what an implementation computes, the specification the Rust follows) and formal/Security/ (what is proved of it). Use when asked to state, specify, define, formalize or change what is proved, to add or drop a hypothesis, to change an end theorem in Security/Theorems.lean, or when a proof seems to need a statement change. Covers sources, hypotheses, vacuity and tautology checks, and the statement-change protocol.
---

# Write a statement

The statement is the deliverable, and the proof is replaceable. A wrong statement makes every proof of it worthless, and no build finds it. So write the statement, check that it means what it should, then prove it. If the proof is hard, the statement does not move.

The rules are `formal/CONTRIBUTING.md`, "Keep the trusted base small", "Change the statement" and "The Lean and the Rust". This skill is the procedure. Proof mechanics are `formal-proofs`'s.

**Done means:** every new or changed declaration cites its source (a `doc/leanvm` label, a paper) by name; each hypothesis has a reason; one witness satisfies all the hypotheses together; the substitution test fails; a change to `formal/Spec/` or `formal/Security/` is stated clearly in the pull request, with the reason.

## 1. The Lean is the specification

The statement (`Spec/`, `Security/`) is the source of truth. Write it first, from `doc/leanvm`, the papers and your own reasoning, never by translating the Rust. Then make the Rust and the guest comply, in the same pull request (`formal/AGENTS.md`, "Changing the spec"). The differential tests are evidence that they do, not proof.

Keep the Lean easy to compare with the Rust: for the verifier, the ISA, the executor, hash inputs, the proof's bytes and protocol parameters, use the same structure, names and order of operations, so a disagreement shows. [`references/lean-and-rust.md`](references/lean-and-rust.md) lists the pitfalls.

If the Lean and the Rust disagree, the Rust has a bug, or the statement must change by "Change the statement". Report it: never edit either side silently to make them agree.

## 2. Definitions and hypotheses

- State the meaning (what is computed, what holds), and prove the operational form (constraints, a loop, a table) equal to it as a lemma.
- Prefer the shortest form a domain expert recognises. A definition that needs a paragraph to justify its shape is usually two definitions.
- For each hypothesis, write down the instance that breaks without it, or the obligation the caller owes. If you cannot, drop it.
- When a proof seems to need a new hypothesis or a weaker conclusion, check the move against "Change the statement". If it is ruled out, prove the statement, refute it (a counterexample is a result), or leave it out and say so.
- Write a definition to be read, not to run fast: speed comes from `formal/Proofs/fast`'s `@[csimp]` forms and the copies of the statement's definitions (`formal/AGENTS.md`, "Compiled code"). A new definition that an executable or a test runs and that reaches a slow one is copied by `fast_copy_modules` where the executable's root or the chain copies its module, and `tools/fast-check.sh` fails until then.
- `Spec/` and `Security/` have no library: write `Nat`, `List` and `List.ofFn ... |>.sum`, no `∑`, `Finset` or Mathlib idiom. Write a game in `Rpm`, add its `Vcv` copy in the proofs' `Vcv` module and prove `_iff_vcv`. Pin the end theorem in the project root's `#guard_msgs`, `check-all.sh`, `lean.yml` and `axiom-pins.txt`. A redefinition of a library object gets a bridge lemma, listed in `formal/AGENTS.md` (`formal/CONTRIBUTING.md`, "Write a statement in the statement's own terms").

## 3. Check it means something

Vacuity and tautology both compile. Run the checks of [`references/vacuity.md`](references/vacuity.md) on every statement with a hypothesis:

1. Build one witness for all the hypotheses together, at the deployed parameters, and keep it as a guard theorem in the project's `tests/`.
2. Try `trivial`, `simp`, `decide`, `aesop` and `exact?` on the statement. A proof that ignores the main hypotheses means the statement is weaker than it looks.
3. Find unused hypotheses: delete each and rebuild.
4. The substitution test: replace the object by another of the same shape. If the same proof still works, the statement restates rather than specifies.
5. An error bound is below one at the deployed parameters. A predicate that must reject something has a rejected case in the tests.

## 4. Changing the statement

If you change `Spec/` or `Security/`, say so clearly in the pull request: the old and the new statement, and why. Give the witness from section 3 and update `formal/LIMITATIONS.md` if a limitation changes. A change only to docstrings or comments needs none of this.

Read each docstring of a `Theorems` field you touched as someone who does not read Lean daily: does it say in words what the field means and what it assumes?
