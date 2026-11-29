/-
  LeanVM.Compiler.Complete.ProgramDone

  Whole-program completeness of the back end, for every compiled program.
-/

module

public import LeanVM.Compiler.Complete.ProgRun

/-!
# Whole-program completeness

`program_complete_covers`: the composition `main_runW` at the back end's data, each function's
run `cplRun_B`, the frames `frame_covers`, the jump tables `jt_covers`, and no path calling `main`
(`no_main_call`), on any memory covering the honest writes. `program_complete :
ProgramCompleteStmt` is it on the honest memory.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- **Whole-program completeness of the back end on any memory covering the honest writes**, for
every compiled program passing the per-function conditions. -/
theorem program_complete_covers {κ₀ : ℕ} (W : World κ₀) (hW : W.Compiled)
    (hC : ∀ tf ∈ W.p, FnConds W tf) (keyed : String → Bool) (hdr : E × E) (rd : Reader) (T : Tree)
    (hT : T.name = "main") (hH : HonestAt W.core W.fsB W.hdrB W.cellsB hdr T W.cellB rd [] [])
    {κ : ℕ} (L : MemoryImage κ) (hL : LeanVM.Guest.Memory.Covers W.core W.fsB W.hdrB W.cellsB hdr T L) :
    ∃ c : Opcode → ℕ, Core.RunC W.prog L ⟨addressOfIndex (W.ent "main"), 1⟩ (Registers.final W.prog) c ∧
      ∀ op, c op ≤ W.progCost keyed T op :=
  main_runW (W := W) (FH := FHB W) (ω := fun f σ op => W.fnCost keyed f σ op)
    ⟨cplRun_B hW hC keyed, frame_covers hW hC, fun _ _ _ hT' hH' _ _ hL' => jt_covers hW hT' hH' hL',
      fun _ htf _ _ _ hw => no_main_call hW htf hw⟩ hdr rd T hT hH L hL

/-- **Whole-program completeness of the back end**, for every compiled program passing the
per-function conditions. -/
theorem program_complete : ProgramCompleteStmt := by
  intro κ₀ W hW hC keyed hdr rd T hT hH
  exact program_complete_covers W hW hC keyed hdr rd T hT hH _ hH.toHonest.covers

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.program_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_complete

/-- info: 'LeanVM.Compiler.Complete.program_complete_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_complete_covers
