/-
  LeanVM.Guest.PowTree

  The check of a search tree of powers of `g` by digits (`Core/Pow.lean`).
-/

module

public import LeanVM.Guest.ExecCore
public import LeanVM.Core.Pow

/-!
# A search tree of powers, checked by digits

`PowTree.OkW` checks every pair of a search tree by `gpowW`, at a fraction of the cost of `PowTree.Ok`, which it
implies (`PowTree.ok_of_okW`); `PowTree.okMB` decides it by one product a pair.
-/

namespace LeanVM.Guest.Exec

open LeanVM.Core

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Pow

@[expose] public section

/-- Every pair of the tree is a power of `g` below `2^20`, by digits. -/
def PowTree.OkW : PowTree → Prop
  | .leaf => True
  | .node k e l r => e < 2 ^ 20 ∧ K.ofBits k = gpowW e ∧ l.OkW ∧ r.OkW

/-- `PowTree.OkW` is decided pair by pair. -/
def PowTree.decOkW : (t : PowTree) → Decidable t.OkW
  | .leaf => isTrue trivial
  | .node k e l r =>
    haveI := PowTree.decOkW l
    haveI := PowTree.decOkW r
    inferInstanceAs (Decidable (e < 2 ^ 20 ∧ K.ofBits k = gpowW e ∧ l.OkW ∧ r.OkW))

instance (t : PowTree) : Decidable t.OkW := PowTree.decOkW t

/-- A pair checked on words is a power of `g` by digits. -/
theorem gpowW_of_beq {k e : ℕ} (h : Nat.beq k (gpowM e) = true) (he : e < 2 ^ 20 := by decide) :
    K.ofBits k = gpowW e := by
  rw [Nat.eq_of_beq_eq_true h, ofBits_gpowM he, gpowW_eq he]

/-- `PowTree.OkW` as a `Bool`, one product a pair (`gpowM`), walked by the recursor. -/
noncomputable def PowTree.okMB (t : PowTree) : Bool :=
  PowTree.rec (motive := fun _ ↦ Bool) true
    (fun k e _ _ rl rr ↦ Nat.blt e 1048576 && Nat.beq k (gpowM e) && rl && rr) t

/-- **`PowTree.OkW`, decided by one product a pair.** -/
theorem PowTree.okW_of_okMB : ∀ {t : PowTree}, t.okMB = true → t.OkW
  | .leaf, _ => trivial
  | .node k e l r, h => by
    have h' : (Nat.blt e 1048576 && Nat.beq k (gpowM e) && l.okMB && r.okMB) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨⟨⟨he, hk⟩, hl⟩, hr⟩ := h'
    exact ⟨he, gpowW_of_beq hk he, okW_of_okMB hl, okW_of_okMB hr⟩

theorem PowTree.ok_of_okW : ∀ {t : PowTree}, t.OkW → t.Ok
  | .leaf, _ => trivial
  | .node _ _ _ _, ⟨he, hk, hl, hr⟩ => ⟨hk.trans (gpowW_eq he), ok_of_okW hl, ok_of_okW hr⟩

end
end LeanVM.Guest.Exec
