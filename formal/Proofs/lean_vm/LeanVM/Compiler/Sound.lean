/-
  LeanVM.Compiler.Sound

  What is proved of the Lean back end: the end theorems, checked against their statements, and their
  axioms.
-/

module

public import LeanVM.Compiler.Sound.Consts
public import LeanVM.Compiler.Sound.Hints
public import LeanVM.Compiler.Sound.OfCheck

/-!
# What is proved of the back end

Emission and assembly (`Compiler.Emit`, `Assemble`) are proved correct, control flow included. Placement
(`Compiler.Place`) is not: each placed function is checked instead. The end statements (`fnSound`, `programSound`)
hold for a program whose placed functions pass (`World.Compiled`), whatever wrote them.

By pass:

* **assembly** (`Sound/Asm.lean`): `assemble_fetch`, the program holds at `entry + i` the
  resolved instruction `i` of each function; `layout_consecutive`; `gpowTable_spec`;
* **hints** (`Sound/Hints.lean`): `assemble_dropHints`, `layoutOf_dropHints`, the program and the
  layout read no hint, so every theorem here holds whatever advice the provers' executors follow;
* **emission** (`Sound/Ops.lean`, `Fills.lean`, `Sem.lean`, `Run.lean`): `emitFn_ops`,
  `emitFn_fills`, `emitBlockSize`; `PStmt.sem_of_run`, a halting run through a placed statement's
  instructions has its meaning, calls by the callees' contracts at fewer steps; `lowered_sound`
  composes it with assembly;
* **placement** (`Sound/Means.lean`, `Nodes.lean`, `Branches.lean`, `Check/Sound/Fn.lean`): placed statements that pass
  the check mean their core statements, chains of `match`es included.

And composed (`Sound/Program.lean`, `Main.lean`, `Consts.lean`):

* `fn_sound`: a function's contract, `FunSpecLtReached` of `World.Pre` and `World.Post`, for runs
  shorter than `n + 1` from every contract for runs shorter than `n`, the callers' preconditions
  carrying the loop helpers' constant parameters (`World.ConstsIn`);
* `program_sound`: a halting run of the compiled program from `(g^0, 1)` makes `main`'s core body
  hold under the valuation by places (`program_sound_of` at the world whose preconditions carry
  the constant parameters); `program_rel`: hence `Core.Program.Rel` of `main`;
* `World.params_vf`: at every frame, a function's parameters are its argument words under the
  valuation by places.

And a program from its placed functions as data (`Sound/Assembled.lean`, `Placed.lean`, `OfCheck.lean`): the program
assembled from placed functions that pass the checks is `World.Compiled` (`PlacedProgram.compiled`).

The hypotheses are that the placed functions are sound and their code the program's
(`World.Compiled`), the memory is within the address space, and the functions'
obligations (`World.Obligations`: selectors in range and callees' preconditions, each given what
precedes it).
-/

open LeanVM.Compiler

example : EmitBlockSize := emitBlockSize

example {κ : ℕ} (W : World κ) (hW : W.Compiled) (hκ : κ < 64) (hUc : W.ConstsIn) (tf : TracedFn)
    (htf : tf ∈ W.p) (hne : tf.core.id ≠ 1) (hobl : W.Obligations tf) : W.FnSound tf :=
  fn_sound hW hκ hUc htf hne hobl

example : FnSoundStmt := fnSound

example : ProgramSoundStmt := programSound

/-- info: 'LeanVM.Compiler.assemble_fetch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.assemble_fetch

/-- info: 'LeanVM.Compiler.layout_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.layout_consecutive

/-- info: 'LeanVM.Compiler.gpowTable_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.gpowTable_spec

/-- info: 'LeanVM.Compiler.assemble_dropHints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.assemble_dropHints

/-- info: 'LeanVM.Compiler.layoutOf_dropHints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.layoutOf_dropHints

/-- info: 'LeanVM.Compiler.emitBlockSize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.emitBlockSize

/-- info: 'LeanVM.Compiler.emitFn_ops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.emitFn_ops

/-- info: 'LeanVM.Compiler.emitFn_fills' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.emitFn_fills

/-- info: 'LeanVM.Compiler.PStmt.sem_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.PStmt.sem_of_run

/-- info: 'LeanVM.Compiler.lowered_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.lowered_sound

/-- info: 'LeanVM.Compiler.fn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.fn_sound

/-- info: 'LeanVM.Compiler.fn_sound_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.fn_sound_plain

/-- info: 'LeanVM.Compiler.program_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.program_sound

/-- info: 'LeanVM.Compiler.program_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.program_rel

/-- info: 'LeanVM.Compiler.program_sound_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.program_sound_valid

/-- info: 'LeanVM.Compiler.fnSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.fnSound

/-- info: 'LeanVM.Compiler.programSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.programSound


/-- info: 'LeanVM.Compiler.World.params_vf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.World.params_vf
