/-
  Guest.Functions.Place.NoWitBits

  A block with no witness hint whose callees' subtrees have none, each function of the subtrees
  checked once: the callees read in a bit set collected over their post-order.
-/

module

public import Guest.Functions.Place.ArmMuteDef

/-!
# Blocks with no witness hint, by a bit set

`noWitBlock j l` checks each callee `g` of the block `l` by `noWitJ` over `g`'s subtree, again at every call
site and at every depth a shared function is reached. `nwBits L` is the pass of `nwLocR` over the post-order of
the roots `L` (`Arm.postOrder`, `Arm.goodStep`): every function under `L` is checked once, and each collected
one passes `noWitJ` (`nwBits_sound`, by `Arm.goodFold`). `noWitBlockG j G l` reads the callees in the bit set
`G`; `noWitBlockG_mute`: with `G = nwBits L`, the block is mute in `noWitS`, as `noWitBlock_mute` gives.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- The functions under the roots `L` with no witness hint in their subtrees, a bit set. -/
noncomputable def nwBits (L : List ℕ) : ℕ := (postOrder L).foldl (goodStep nwLocR) 0

theorem nwBits_sound {L : List ℕ} {k : ℕ} (h : (nwBits L).testBit k = true) : ∃ d, noWitJ d k = true :=
  ⟨_, goodFold (J := noWitJ) (fun _ ↦ rfl) (fun d j ↦ by rw [noWitJ_succ, nwLocR_eq]) _ (d := 0)
    (by simp) k h⟩

/-- `noWitBlock j l`, the callees read in the bit set `G`. -/
noncomputable def noWitBlockG (j G : ℕ) (l : List Stmt) : Bool :=
  noWitLR l && calleeOkLR (fun g ↦ match calleeIdx j g with | some k => G.testBit k | none => false) l

/-- **A block passing `noWitBlockG` on `nwBits L` is mute.** -/
theorem noWitBlockG_mute {j : ℕ} {L : List ℕ} {l : List Stmt} (h : noWitBlockG j (nwBits L) l = true) :
    Stmt.muteList noWitS l = true := by
  simp only [noWitBlockG, noWitLR_eq, calleeOkLR_eq, Bool.and_eq_true, List.all_eq_true] at h
  refine Stmt.muteList_of_noWit l h.1 fun g hg ↦ ?_
  have hk := h.2 g hg
  split at hk
  · rename_i k hk'
    obtain ⟨d, hd⟩ := nwBits_sound hk
    exact noWitS_iff.mpr ⟨d, k, calleeIdx_spec hk', hd⟩
  · cases hk

end
end LeanVM.Guest.Functions.Arm
