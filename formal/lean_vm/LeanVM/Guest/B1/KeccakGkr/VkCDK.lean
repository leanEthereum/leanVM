/-
  LeanVM.Guest.B1.KeccakGkr.VkCDK

  What the kernel checks of `verify_keccak`'s inputs and final section.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCSpec
public import LeanVM.Guest.B1.KeccakGkr.LoadsC
public import LeanVM.Guest.B1.KeccakGkr.EqTreeC
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend

/-!
# The inputs' and the final section's blocks

`vk_ker`: of each block of the inputs (`vkInT`) and the final section (`vkFinT`), the loads that
are not stores and the residual loads' pointers: the last claim's value, the low point's tree, the
pairs of its weights and the last claim's `μ` (`vkInPD`), the slices (`slRes`), the slot's lane
weights (`vkFinEF`), the last claim's local point and lanes, the shifts (`vkFinFT`) and
`keccak_form` (`vkFinFA`). `vk_ker2`: no store goes through the caller's words that are read, and
no statement past the head is a pin. One kernel evaluation, so the stores (`vkSt`) are evaluated
once.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The capacity the slices start from, copied (`fs_cap`). -/
abbrev vkSlCap : ℕ := val% «verify_keccak» "s43.i0:fs_cap.s0#0"

/-- The slices' first value. -/
abbrev vkSlB : ℕ := vkSlCap + 5

/-- The inputs' pairs: the low point's weights and the last claim's `μ`. -/
abbrev vkInPD : List Stmt :=
  pairsDotT (.n (val% «verify_keccak» "low_tree")) (.n (val% «verify_keccak» "claims")) (consecOffs 14 534 16)
    (eqtreeS (val% «verify_keccak» "low_tree" + 1) 4)

/-- The slices. -/
abbrev vkSlT : List Stmt := slicesT (.n (val% «verify_keccak» "cursor@27")) vkSlCap vkSlB

/-- A residual atom of the slices: a read at the cursor, not a store, or a load of a read into the slices. -/
def slRes (a : Atom) : Bool := match a with
  | .load d p off => (p == .n (val% «verify_keccak» "cursor@27") && decide (off < 64) && noneIn [a] vkSt) ||
      (p == .n (val% «verify_keccak» "slices") && decide (off < 64) && d == .n (slB vkSlB off))
  | _ => false

/-- The slot's lane weights. -/
abbrev vkFinEF : List Stmt := eqfT (.n (val% «verify_keccak» "in_slot")) 0 5 25 (val% «verify_keccak» "eqtree_frame.r0")

/-- The final section's loads of the last claim's record and of the slices. -/
def vkFinLoads : List Atom :=
  [.load (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "claims")) 530,
    .load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 532,
    .load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 531] ++
  (List.range 64).map fun z ↦ .load (.n (vkLevel z)) (.n (val% «verify_keccak» "slices")) z

/-- The shifts of the slices. -/
abbrev vkFinFT : List Stmt := foldT vkLevel vkFoldB (.n (val% «verify_keccak» "last_local"))

/-- `keccak_form`. -/
abbrev vkFinFA : List Stmt := vkForm.1

/-- **The inputs' and the final section's blocks, and the global facts, by one kernel evaluation**
(their stores, `vkSt`, evaluated once): the inputs (`.1`), the slices (`.2.1`), the final section
(`.2.2.1`), no store through the caller's words read and no pin past the head (`.2.2.2`). -/
theorem vk_stores :
    (noneIn [.load (.n (val% «verify_keccak» "s36#7")) (.n (val% «verify_keccak» "claims")) 528] vkSt = true ∧
      noneIn (eqtreeReads (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "low_tree")) 0
        (val% «verify_keccak» "low_tree" + 1) 4) vkSt = true ∧
      vkInPD.all isAtom = true ∧
      (resid (atomsL vkInPD)).all (ldR [(.n (val% «verify_keccak» "low_tree"), 14, 30),
        (.n (val% «verify_keccak» "claims"), 534, 550)]) = true ∧
      noneIn (resid (atomsL vkInPD)) vkSt = true) ∧
    (vkSlT.all isAtom = true ∧ (resid (atomsL vkSlT)).all slRes = true) ∧
    (noneIn vkFinLoads vkSt = true ∧
      vkFinEF.all isAtom = true ∧
      (resid (atomsL vkFinEF)).all (ldR [(.n (val% «verify_keccak» "in_slot"), 0, 5)]) = true ∧
      noneIn (resid (atomsL vkFinEF)) vkSt = true ∧
      vkFinFT.all isAtom = true ∧
      (resid (atomsL vkFinFT)).all (ldR [(.n (val% «verify_keccak» "last_local"), 0, 6)]) = true ∧
      noneIn (resid (atomsL vkFinFT)) vkSt = true ∧
      vkFinFA.all isAtom = true ∧
      (resid (atomsL vkFinFA)).all (ldR [(.n (val% «verify_keccak» "last_lanes"), 0, 25)]) = true ∧
      noneIn (resid (atomsL vkFinFA)) vkSt = true ∧
      vkForm.2.2 = val% «verify_keccak» "total@30") ∧
    (noStoreVia [.n (val% «verify_keccak» "chi"), .n (val% «verify_keccak» "output_words")] vkSt = true ∧
      (vkWordT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkInT ⧺ vkFinT).all (fun s ↦ !pinB s) = true) := by
  decide +kernel

/-- **The inputs' blocks.** -/
theorem vk_kerIn :
    noneIn [.load (.n (val% «verify_keccak» "s36#7")) (.n (val% «verify_keccak» "claims")) 528] vkSt = true ∧
      noneIn (eqtreeReads (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "low_tree")) 0
        (val% «verify_keccak» "low_tree" + 1) 4) vkSt = true ∧
      vkInPD.all isAtom = true ∧
      (resid (atomsL vkInPD)).all (ldR [(.n (val% «verify_keccak» "low_tree"), 14, 30),
        (.n (val% «verify_keccak» "claims"), 534, 550)]) = true ∧
      noneIn (resid (atomsL vkInPD)) vkSt = true :=
  vk_stores.1

/-- **The slices' block.** -/
theorem vk_kerSl : vkSlT.all isAtom = true ∧ (resid (atomsL vkSlT)).all slRes = true :=
  vk_stores.2.1

/-- **The final section's blocks.** -/
theorem vk_kerFin :
    noneIn vkFinLoads vkSt = true ∧
      vkFinEF.all isAtom = true ∧
      (resid (atomsL vkFinEF)).all (ldR [(.n (val% «verify_keccak» "in_slot"), 0, 5)]) = true ∧
      noneIn (resid (atomsL vkFinEF)) vkSt = true ∧
      vkFinFT.all isAtom = true ∧
      (resid (atomsL vkFinFT)).all (ldR [(.n (val% «verify_keccak» "last_local"), 0, 6)]) = true ∧
      noneIn (resid (atomsL vkFinFT)) vkSt = true ∧
      vkFinFA.all isAtom = true ∧
      (resid (atomsL vkFinFA)).all (ldR [(.n (val% «verify_keccak» "last_lanes"), 0, 25)]) = true ∧
      noneIn (resid (atomsL vkFinFA)) vkSt = true ∧
      vkForm.2.2 = val% «verify_keccak» "total@30" :=
  vk_stores.2.2.1

/-- **No store through the caller's words read, no pin past the head.** -/
theorem vk_ker2 :
    noStoreVia [.n (val% «verify_keccak» "chi"), .n (val% «verify_keccak» "output_words")] vkSt = true ∧
      (vkWordT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkInT ⧺ vkFinT).all (fun s ↦ !pinB s) = true :=
  vk_stores.2.2.2

end
end LeanVM.Guest.B1.VerifySub
