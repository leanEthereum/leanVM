/-
  LeanVM.Compiler.Complete.ExecSeg

  Tracked segments of a reference run: `n` steps from registers and a track to registers and a
  track, each step finding what it needs; they compose, and a segment before a tracked run is a
  tracked run.
-/

module

public import LeanVM.Compiler.Complete.ExecSpec

/-!
# Tracked segments

`TRun` (`Prover/ExecuteTrack.lean`) tracks the rest of a reference run. A compiler's proof goes
piecewise, a function's code from its entry to its return: `TSeg n pc fp a pc' fp' a'` is `n`
steps of the reference from `(pc, fp)` to `(pc', fp')`, each step's hints and instruction finding
what they need on the track (`HintsAt`, `OpAt`), the track going from `a` to `a'`. Segments
compose (`TSeg.trans`) and a segment followed by a tracked run is one (`TSeg.trun`), the
reference's step being a function of the registers.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

section Seg

variable {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ) (C : LeanVM.Prover.Exec.Ctx)

/-- **A tracked segment** of `n` steps of the reference `img` from `(pc, fp)` with the track `a`
to `(pc', fp')` with the track `a'`. -/
inductive TSeg : ℕ → ℕ → ℕ → Track → ℕ → ℕ → Track → Prop
  | refl {pc fp : ℕ} {a : Track} : TSeg 0 pc fp a pc fp a
  | step {n pc fp pc1 fp1 pc' fp' : ℕ} {a a1 a2 a' : Track} {op : LeanVM.Prover.Exec.Op} : C.ops[pc]? = some op →
      LeanVM.Prover.Exec.HintsAt C (refMem img) (2 ^ κ) fp a ((C.hints[pc]?).getD []) a1 →
      LeanVM.Prover.Exec.OpAt (refMem img) fp a1 op a2 →
      LeanVM.Semantics.step prog img ⟨g ^ pc, g ^ fp⟩ = some ⟨g ^ pc1, g ^ fp1⟩ →
      pc1 < C.ops.size → fp1 < maxCells →
      TSeg n pc1 fp1 a2 pc' fp' a' → TSeg (n + 1) pc fp a pc' fp' a'

variable {prog img C}

/-- Segments compose. -/
theorem TSeg.trans {n m pc fp pc1 fp1 pc' fp' : ℕ} {a a1 a' : Track}
    (h : TSeg prog img C n pc fp a pc1 fp1 a1) (h' : TSeg prog img C m pc1 fp1 a1 pc' fp' a') :
    TSeg prog img C (n + m) pc fp a pc' fp' a' := by
  induction h with
  | refl => simpa using h'
  | step hop hh ho hs hpc hfp _ ih =>
      rw [show ∀ k, k + 1 + m = (k + m) + 1 from fun k => by omega]
      exact .step hop hh ho hs hpc hfp (ih h')

/-- One step is a segment. -/
theorem TSeg.single {pc fp pc1 fp1 : ℕ} {a a1 a2 : Track} {op : LeanVM.Prover.Exec.Op} (hop : C.ops[pc]? = some op)
    (hh : LeanVM.Prover.Exec.HintsAt C (refMem img) (2 ^ κ) fp a ((C.hints[pc]?).getD []) a1)
    (ho : LeanVM.Prover.Exec.OpAt (refMem img) fp a1 op a2)
    (hs : LeanVM.Semantics.step prog img ⟨g ^ pc, g ^ fp⟩ = some ⟨g ^ pc1, g ^ fp1⟩)
    (hpc : pc1 < C.ops.size) (hfp : fp1 < maxCells) : TSeg prog img C 1 pc fp a pc1 fp1 a2 :=
  .step hop hh ho hs hpc hfp .refl

/-- **A segment before a tracked run is a tracked run**, the program's instructions below
`2^63`. -/
theorem TSeg.trun (hsz : C.ops.size ≤ 2 ^ 63) {n j pc fp pc' fp' : ℕ} {a a' : Track}
    (h : TSeg prog img C n pc fp a pc' fp' a') (ht : LeanVM.Prover.Exec.TRun prog img C j pc' fp' a') :
    LeanVM.Prover.Exec.TRun prog img C (n + j) pc fp a := by
  induction h with
  | refl => simpa using ht
  | @step n pc fp pc1 fp1 pc' fp' a a1 a2 a' op hop hh ho hs hpc hfp _ ih =>
      rw [show n + 1 + j = (n + j) + 1 by omega]
      refine .step hop hh ho fun pc'' fp'' hs' hpc'' hfp'' => ?_
      rw [hs] at hs'
      have e := Option.some.inj hs'
      have e1 : g ^ pc1 = g ^ pc'' := congrArg Registers.pc e
      have e2 : g ^ fp1 = g ^ fp'' := congrArg Registers.fp e
      have hm : maxCells ≤ 2 ^ 63 := by unfold maxCells; norm_num
      obtain rfl : pc1 = pc'' := gpow_injOn (by simp; omega) (by simp; omega) e1
      obtain rfl : fp1 = fp'' := gpow_injOn (by simp; omega) (by simp; omega) e2
      exact ih ht

end Seg

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.TSeg.trun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.TSeg.trun
