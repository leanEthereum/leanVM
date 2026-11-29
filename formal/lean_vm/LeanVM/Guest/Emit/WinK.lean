/-
  LeanVM.Guest.Emit.WinK

  The windows' kernel forms: a window's run by `emitFK` and its code by `lockstepK`, equal to
  `emitF` and `lockstep`, which `Emit/Win.lean` reads.
-/

module

public import LeanVM.Guest.Emit.Win
public import LeanVM.Guest.Emit.EmitK

/-!
# The windows' kernel forms

A window module (`Pack/*/EmitW*`, `scripts/emit/packs.py`) computes the state after its window by
`emitFK` (track F's walk, the state forced at each statement) and checks its code by `lockstepK`
over `revK`; `emitFK_eq` and `lockstep_of_K` give `WinsS`'s premises in `emitF` and `lockstep`.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- A window's run by the kernel's walk is `emitF`. -/
theorem emitFK_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), emitFK X (cellOf loc) fs np ss st = emitF X loc fs np ss st
  | [], st => by rw [emitFK_nil]; rfl
  | s :: ss, st => by rw [emitFK_cons, emitFK_eq X loc fs np ss]; rfl

/-- **A window's step** from its kernel literal: the state the kernel's walk reaches, forced. -/
theorem winStep {X : Ctx} {loc : Trie ℕ} {fs np : ℕ} {ss : List Core.Stmt} {st r : St}
    (h : forceS (emitFK X (cellOf loc) fs np ss st) = r) : emitF X loc fs np ss st = r := by
  rw [forceS_eq, emitFK_eq] at h
  exact h

/-- A window's code by the kernel's lockstep. -/
theorem lockstep_of_K {X : Ctx} {c : List OffsetInstruction} {o : List EInstr}
    (h : lockstepK X c (revK o []) = true) : lockstep X c o.reverse = true := by
  rw [lockstepK_eq, revK_eq, List.append_nil] at h
  exact h

end
end LeanVM.Guest.Emit
