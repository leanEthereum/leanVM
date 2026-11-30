---
name: formal-proofs
description: Write, refactor or golf Lean proofs in leanVM's formal/ so the next agent can read and repair them. Use when proving a lemma or theorem in formal/, splitting or cleaning up a long proof, golfing, fixing a slow or heartbeat-hungry proof, or deciding where a helper lemma belongs. Covers proof structure, the extraction ladder, automation discipline, stable names instead of positions, budgets, docstrings and golfing policy. Proof mechanics (search, tactics, error triage) are the lean4 plugin's.
---

# Write a proof the next agent can repair

Proofs in `formal/` break whenever the Rust, the guest or a dependency changes, and the next agent repairs them without your context. Write for that agent: the argument visible, each step stated, nothing that depends on a position or an accident of elaboration. The rules are `formal/CONTRIBUTING.md`, "Proofs the next agent can repair"; budgets and build cost are `formal/AGENTS.md`'s. For search, tactics and error triage use the `lean4` plugin's skills (`lean4:prove`, `lean4:golf`, `lean4:refactor`) or their equivalents.

A proof never changes the statement it proves. If it seems to need to, stop and use `formal-statements`.

**Done means:** the module builds with the real build (`lake build <Module>`, or `python3 -I ../lake-build.py . <Module>` from the project for a heavy one), with no new warning; every theorem the change names has the expected axioms (`#print axioms` in a temporary file, or the project's root file); the frozen statement is unchanged; and the proof reads as its argument: named steps, no unexplained heavy closer, no positional reference, no copied proof.

## Procedure

1. **Read the contract.** Before proving anything about a definition, find the lemmas its module exports (spec lemmas, normal forms, `@[simp]` sets). Use them; do not unfold the definition. If the lemma you need is missing, add it to the module that owns the definition.
2. **Sketch top-down.** Write the proof as named steps (`have h : stmt := by sorry`, or lemmas stated with `sorry`) on a branch, check that the skeleton's only errors are its `sorry` warnings (every warning is an error here), then fill the steps bottom-up. `sorry` never lands (the escape scan fails it).
3. **Extract along the ladder** when a step grows or repeats:
   1. an inline `have` with its statement written out;
   2. a lemma in the same file, `private` if no other file needs it;
   3. a lemma in the module that owns the definition it is about, public with a docstring, when a second file needs it;
   4. a generic lemma in the project's `To<Library>/` directory (as `lean_vm/LeanVM/ToMathlib/`), stated as the upstream library would state it, when it is about Mathlib, ArkLib, CompPoly, PolyFun, VCVio or Clean objects alone.

   Do not create helpers with many parameters to save a few lines.
4. **Prove once.** A proof you are about to copy for the next function, instance or table row is a lemma or a generator rule waiting to be written: one theorem plus generated instances, or a decision procedure by reflection (`decide +kernel` on a checker proved sound). `formal/AGENTS.md` describes the generators.
5. **Name, never point.** Use the stable names `formal/AGENTS.md` lists ("Changing the spec"). If none exists for what you need, add one through the mechanism rather than writing the number.
6. **Shape the automation.** After a `simp` that does not close the goal, write the next goal down (`simp only [...]`, `have`, `suffices`) as `formal/CONTRIBUTING.md` asks. When a closer needs hand-fed terms, or you reach for `erw` or an `rfl` after `simp`, find or add the missing lemma instead.
7. **Keep the cost down.** If a declaration is slow, profile it before anything else (`python3 -I tools/profile.py FILE` from `formal/`) and fix the cause; `formal/AGENTS.md` ("The repository", "Build time") lists the usual ones and when a budget may be raised.
8. **Document.** A docstring on each load-bearing lemma; in a proof over about 50 lines, a `--` comment above each non-obvious step saying what it establishes (`formal/CONTRIBUTING.md`, "Proofs the next agent can repair" and "Comments and documentation").

## Golfing

Golf for readability first, length second, within `formal/CONTRIBUTING.md`'s rule. Keep `have` names that say what they hold and statements that show the argument, and do not make the proof slower to elaborate. Stop when the suggestions stop being clear wins.

## Rationalizations to reject

| thought | answer |
| --- | --- |
| "It compiles, so it is fine." | The next agent has to repair it. Can they find the argument? |
| "A bigger heartbeat budget is quicker." | Every override is a slow proof that will get slower. Profile it. |
| "I will copy this proof for the next function." | Then there will be N copies to repair. Write the lemma or the generator rule. |
| "Unfolding is easier than finding the lemma." | The unfolding breaks when the definition changes shape. Use or add the contract lemma. |
| "The index is stable enough." | Positions shift with every guest edit. Use the stable name. |
| "I will restructure it into lemmas after it works." | You will not. Sketch the steps first. |
| "Shorter is better." | Clearer is better. |

## References

- [`references/patterns.md`](references/patterns.md): before and after, for the patterns above.
- `formal/AGENTS.md`: the build, `--dev`, the elaboration traps, the generators.
