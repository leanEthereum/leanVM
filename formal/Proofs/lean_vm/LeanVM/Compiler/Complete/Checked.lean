/-
  LeanVM.Compiler.Complete.Checked

  A compiled program with every completeness condition, and its code with hints.
-/

module

public import LeanVM.Compiler.Compile
public import LeanVM.Compiler.LoopCheck
public import LeanVM.Compiler.Complete.Program
public import LeanVM.Compiler.Sound.Hints

/-!
# A checked program and its code with hints

`World.Checked`: a compiled program whose every function satisfies `FnConds` and passes the decidable checks the
executor's completeness reads: of the loop shape (`loopFnB`, `loopB`), its jump tables read within the slots it
finds written (`tablesB`).

`World.Hoists a`: the assembled program `a` is the world's functions with hints the modedness check accepts
(`World.Hinted`), every frame offset below `2^28`. The hints are the back end's to choose, and it hoists some of them:
nothing is asked of where they come from. The program is the world's (`World.Hoists.program`), which reads no hint.
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler.Complete

@[expose] public section

namespace World

variable {κ₀ : ℕ} (W : World κ₀)

/-- **A compiled program every function of which passes the completeness conditions.** -/
structure Checked : Prop where
  compiled : W.Compiled
  conds : ∀ tf ∈ W.p, FnConds W tf
  loopFn : ∀ tf ∈ W.p, loopFnB (loopTable W.p) tf = true
  loop : ∀ tf ∈ W.p, ∀ pf, W.PlacedAs tf pf → loopB (loopTable W.p) tf pf = true
  tables : ∀ tf ∈ W.p, ∀ pf, W.PlacedAs tf pf → tablesB W.slots tf.core.id pf.fn.body = true

/-- **`l` is the emitted code of `pf` with hints the modedness check accepts**: `pf`'s name, operations and frame
size, any hints with which the program's function placed as `pf` is moded. -/
structure Hinted (pf : Placed) (l : Lowered) : Prop where
  ops : opsKey l = opsKey (emitFn pf.fn).1
  moded : ∀ tf ∈ W.p, pf.fn.id = tf.core.id → modedB tf pf l.hintsAt = true

/-- **The assembled program `a` is the world's, with hints**: its placed functions hinted (`Hinted`), assembled with
its slots, every frame offset below `2^28`. -/
structure Hoists (a : Assembled) : Prop where
  code : ∃ fns, List.Forall₂ W.Hinted W.placed fns ∧ a = assemble fns W.slots
  offsets : a.code.all offsetsOkB = true

end World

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

namespace World

variable {κ₀ : ℕ} {W : World κ₀}

/-- Hinted functions have the names, code and frame sizes of the world's. -/
theorem map_opsKey_of_hinted : ∀ {pfs : List Placed} {fns : List Lowered}, List.Forall₂ W.Hinted pfs fns →
    fns.map opsKey = (pfs.map fun pf => (emitFn pf.fn).1).map opsKey
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.map_cons, h.ops, map_opsKey_of_hinted hs]

/-- The assembled functions, hinted, with the names, code and frame sizes of the world's. -/
theorem Hoists.parts {a : Assembled} (h : W.Hoists a) :
    ∃ fns, List.Forall₂ W.Hinted W.placed fns ∧ a = assemble fns W.slots ∧ fns.map opsKey = W.fns.map opsKey := by
  obtain ⟨fns, hh, ha⟩ := h.code
  exact ⟨fns, hh, ha, map_opsKey_of_hinted hh⟩

/-- **The assembled program is the world's**, its size and its program, the hints aside. -/
theorem Hoists.program {a : Assembled} (h : W.Hoists a) :
    a.size = (assemble W.fns W.slots).size ∧
      ∀ (logSize : ℕ) (hl' : logSize ≤ maxLogBytecode),
        a.program logSize hl' = (assemble W.fns W.slots).program logSize hl' := by
  obtain ⟨fns, -, rfl, hk⟩ := h.parts
  have hd := map_dropHints_of_opsKey hk
  have A := assemble_dropHints fns W.slots
  have B := assemble_dropHints W.fns W.slots
  rw [hd] at A
  exact ⟨A.1.symm.trans B.1, fun logSize hl' => (A.2 logSize hl').symm.trans (B.2 logSize hl')⟩

/-- The assembled program of a compiled one has the world's size. -/
theorem Hoists.size_eq {a : Assembled} (h : W.Hoists a) (hW : W.Compiled) :
    a.size = 2 ^ W.logSize :=
  h.program.1.trans hW.size

end World

end
end LeanVM.Compiler
