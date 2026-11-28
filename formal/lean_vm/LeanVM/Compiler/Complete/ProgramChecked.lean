/-
  LeanVM.Compiler.Complete.ProgramChecked
  Whole-program completeness of the checked back end from a core run: no per-function
  hypothesis, the checks being inside the back end; and of the back end's pipeline
  `compileTraced`, whose hints the hoist moves.
-/

module

public import LeanVM.Compiler.Complete.ProgramCoreDone
public import LeanVM.Compiler.CompileChecked
public import LeanVM.Compiler.Sound.Hints

/-!
# Whole-program completeness of the checked back end

`ProgramCompleteCheckedStmt` is `ProgramCompleteCoreStmt` with `W.Compiled` and the per-function
conditions `FnConds` replaced by: the checked back end accepts the program and gives the world's
code (`compileChecked W.p = .ok (W.fns, W.slots)`), padded to the world's size. Its other
hypotheses are the core run's, unchanged: validity, `BufsOk`, the size bound and the equations in
the memory, the public input, and the two placement conditions `Tree.Placed` and `Tree.LoadsIn`
from `main`'s frame at word `0` and its cursor after its block, which no per-function check
replaces. `program_complete_checked` is `program_complete_core` through `compileChecked_ok`.

`ProgramCompleteTracedStmt` is the same for the pipeline the provers run, `compileTraced p`: its
world is `withConstTable p`, which the checked back end accepts, and its assembled program `a` is
the world's with its hints moved (`hoistFns`), so the same program (`compileTraced_program`: the
statement's program reads no hint). `program_complete_traced`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- **Whole-program completeness of the checked back end from a core run.** -/
def ProgramCompleteCheckedStmt : Prop :=
  ∀ {κ₀ : ℕ} (W : World κ₀), compileChecked W.p = .ok (W.fns, W.slots) →
    (assemble W.fns W.slots).size = 2 ^ W.logSize →
    ∀ (keyed : String → Bool) (hdr : E × E) (T : Tree)
      (M : MemoryImage (logMem (T.total W.fsB))), T.name = "main" →
      T.Valid W.core M.read [] [] → T.BufsOk W.core →
      T.Placed W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) →
      T.LoadsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop) →
      M.read (addressOfIndex 0) = some hdr.1 → M.read (addressOfIndex 1) = some hdr.2 →
      T.total W.fsB ≤ 2 ^ 30 →
      (∀ q ∈ T.eqns W.core, ∃ i : Fin (2 ^ logMem (T.total W.fsB)), q.1 = addressOfIndex i) →
      ∃ ν : ℕ → String → Val → V → E, ∃ c : Opcode → ℕ,
        Core.RunC W.prog (W.honestB hdr (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)))
          ⟨addressOfIndex (W.ent "main"), 1⟩ (Registers.final W.prog) c ∧
        ∀ op, c op ≤ W.progCost keyed (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)) op

/-- **Whole-program completeness of the checked back end from a core run**: every program the
checked back end accepts. -/
theorem program_complete_checked : ProgramCompleteCheckedStmt := by
  intro κ₀ W hW hs
  exact program_complete_core W (compiled_of_checked hW hs) ((compileChecked_ok hW).2 W rfl)

/-! ## The pipeline `compileTraced` -/

/-- A function with its hints dropped is a function of its code without hints. -/
theorem dropHints_eq_of_opsKey {l l' : Lowered} (h : opsKey l = opsKey l') :
    l.dropHints = l'.dropHints := by
  obtain ⟨n, c, s⟩ := l
  obtain ⟨n', c', s'⟩ := l'
  simp only [opsKey, Prod.mk.injEq] at h
  obtain ⟨rfl, hc, rfl⟩ := h
  have key : ∀ d : Array LInstr, d.map (fun i => { i with hints := [] }) =
      (d.map (·.op)).map fun o => (⟨o, []⟩ : LInstr) := by
    intro d
    rw [Array.map_map]
    rfl
  simp only [Lowered.dropHints, key c, key c', hc]

theorem map_dropHints_of_opsKey : ∀ {as bs : List Lowered}, as.map opsKey = bs.map opsKey →
    as.map Lowered.dropHints = bs.map Lowered.dropHints
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨dropHints_eq_of_opsKey h.1, map_dropHints_of_opsKey h.2⟩

/-- **The program `compileTraced` assembles is its world's**: the world of `withConstTable p`
compiled by `lowerProgram`, its size and its program, the hints aside. -/
theorem compileTraced_program {p : List TracedFn} {a : Assembled} (h : compileTraced p = .ok a)
    {κ₀ : ℕ} {W : World κ₀} (hp : W.p = withConstTable p)
    (hl : lowerProgram W.p = .ok (W.fns, W.slots)) :
    a.size = (assemble W.fns W.slots).size ∧
      ∀ (logSize : ℕ) (hl' : logSize ≤ maxLogBytecode),
        a.program logSize hl' = (assemble W.fns W.slots).program logSize hl' := by
  obtain ⟨fns, slots, fns', hlo, hk, rfl⟩ := compileTraced_code h
  rw [← hp, hl] at hlo
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hlo)
  have hd := map_dropHints_of_opsKey hk
  have A := assemble_dropHints fns' W.slots
  have B := assemble_dropHints W.fns W.slots
  rw [hd] at A
  exact ⟨A.1.symm.trans B.1, fun logSize hl' => (A.2 logSize hl').symm.trans (B.2 logSize hl')⟩

/-- **Whole-program completeness of the pipeline `compileTraced`** from a core run: for an
assembled program `compileTraced p` gives, whose world `withConstTable p` the checked back end
accepts. -/
def ProgramCompleteTracedStmt : Prop :=
  ∀ (p : List TracedFn) (a : Assembled), compileTraced p = .ok a →
    ∀ {κ₀ : ℕ} (W : World κ₀), W.p = withConstTable p →
    compileChecked W.p = .ok (W.fns, W.slots) → a.size = 2 ^ W.logSize →
    ∀ (keyed : String → Bool) (hdr : E × E) (T : Tree)
      (M : MemoryImage (logMem (T.total W.fsB))), T.name = "main" →
      T.Valid W.core M.read [] [] → T.BufsOk W.core →
      T.Placed W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) →
      T.LoadsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop) →
      M.read (addressOfIndex 0) = some hdr.1 → M.read (addressOfIndex 1) = some hdr.2 →
      T.total W.fsB ≤ 2 ^ 30 →
      (∀ q ∈ T.eqns W.core, ∃ i : Fin (2 ^ logMem (T.total W.fsB)), q.1 = addressOfIndex i) →
      ∃ ν : ℕ → String → Val → V → E, ∃ c : Opcode → ℕ,
        Core.RunC (a.program W.logSize W.hl)
          (W.honestB hdr (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)))
          ⟨addressOfIndex (W.ent "main"), 1⟩ (Registers.final (a.program W.logSize W.hl)) c ∧
        ∀ op, c op ≤ W.progCost keyed (T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)) op

/-- **Whole-program completeness of the pipeline `compileTraced`**. -/
theorem program_complete_traced : ProgramCompleteTracedStmt := by
  intro p a h κ₀ W hp hW hs
  obtain ⟨hsz, hprog⟩ := compileTraced_program h hp (compileChecked_ok hW).1
  have hP : a.program W.logSize W.hl = W.prog := hprog W.logSize W.hl
  rw [hP]
  exact program_complete_checked W hW (hsz.symm.trans hs)

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.program_complete_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_complete_checked

/-- info: 'LeanVM.Compiler.Complete.program_complete_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_complete_traced
