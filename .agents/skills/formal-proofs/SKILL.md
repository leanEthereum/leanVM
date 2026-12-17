---
name: formal-proofs
description: Write, refactor or golf Lean proofs in leanVM's formal/ so the next agent can read and repair them. Use when proving a lemma or theorem in formal/, splitting or cleaning up a long proof, golfing, fixing a slow proof, or deciding where a helper lemma belongs. Proof mechanics (search, tactics, error triage) are the lean4 plugin's.
---

# Write a proof the next agent can repair

Proofs in `formal/` break whenever the Rust, the guest or a dependency changes, and the next agent repairs them without your context. Write for that agent: the argument visible, each step stated, nothing that depends on a position or an accident of elaboration. The rules are `formal/CONTRIBUTING.md`, "Write proofs that can be repaired" and "Keep the build fast". For search, tactics and error triage, use the `lean4` plugin's skills or their equivalents.

A proof never changes the statement it proves. If it seems to need to, use `formal-statements`.

**Done means:** the module builds without `--dev` and without a new warning; every theorem the change names has the expected axioms; the statement is unchanged; the proof reads as its argument.

## Procedure

1. **Use the contract.** Before proving anything about a definition, find the lemmas its module exports and use them: do not unfold the definition. If the lemma you need is missing, add it to the module that owns the definition.
2. **Sketch top-down.** Write the proof as named steps (`have h : stmt := by sorry`), check that the only errors are the `sorry` warnings, then fill the steps. `sorry` never lands.
3. **Extract along the ladder** when a step grows or repeats:
   1. an inline `have` with its statement written out;
   2. a `private` lemma in the same file;
   3. a public lemma with a docstring in the module that owns the definition, when a second file needs it;
   4. a generic lemma in the project's `To<Library>/` directory (as `Proofs/lean_vm/LeanVM/ToMathlib/`), stated as the upstream library would state it.

   Do not create helpers with many parameters to save a few lines.
4. **Prove once.** A proof you are about to copy for the next function, instance or row is a lemma or a generator rule: one theorem with generated instances, or `decide +kernel` on a checker proved sound (`formal/AGENTS.md`).
5. **Name, never point.** Use the stable names of `formal/AGENTS.md`, "Changing the spec". If none exists for what you need, add one.
6. **Shape the automation.** After a `simp` that does not close the goal, write the next goal down (`simp only [...]`, `have`, `suffices`). A closer that needs hand-fed terms, an `erw`, or an `rfl` after `simp`, shows a missing lemma: add it.
7. **Keep the cost down.** Profile a slow declaration (`python3 -I tools/profile.py FILE` from `formal/`) and fix the cause. Compare the changed modules' instructions in `.lake/lake-build.tsv` before and after, on one machine. A test module whose `#guard` or `#eval` runs the statement imports its copies (`formal/AGENTS.md`, "Compiled code"), or the interpreter runs the statement's slow code.
8. **Document.** In a long proof, `have`s whose statements show the argument, and a `--` comment only where a step is not obvious, saying what it establishes, never narrating.

Golf for readability first, length second, and never at the cost of elaboration time. Stop when the suggestions stop being clear wins.

## Rationalizations to reject

| thought | answer |
| --- | --- |
| "It compiles, so it is fine." | The next agent has to repair it. Can they find the argument? |
| "A bigger heartbeat budget is quicker." | Every override is a slow proof that will get slower. Profile it. |
| "I will copy this proof for the next function." | Then there will be N copies to repair. Write the lemma or the generator rule. |
| "Unfolding is easier than finding the lemma." | The unfolding breaks when the definition changes shape. Use or add the contract lemma. |
| "The index is stable enough." | Positions shift with every guest edit. Use the stable name. |
| "I will restructure it into lemmas after it works." | You will not. Sketch the steps first. |

[`references/patterns.md`](references/patterns.md) shows each pattern before and after.
