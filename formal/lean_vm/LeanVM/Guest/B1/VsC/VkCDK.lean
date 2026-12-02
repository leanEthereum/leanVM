/-
  LeanVM.Guest.B1.VsC.VkCDK

  What the kernel checks of `verify_keccak`'s openings.
-/

module

public import LeanVM.Guest.B1.VsC.VkCCK
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The openings' blocks

`vkOutKer`: of the committed outputs' opening, the loads that are not stores and the residual
loads' pointers of its lane weights (`vkOutSL`) and their dot product (`vkOutDL`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.VerifySub.KL

@[expose] public section

/-- The committed outputs' lane weights. -/
abbrev vkOutSL : List Stmt := slotLanesT 983 996 997 1 1

/-- The committed outputs' dot product. -/
abbrev vkOutDL : List Stmt := dotLoadsT ((List.range 25).map (slotLaneV 997 1)) (.n (val% «verify_keccak» "lane_tree")) 30 1180

theorem vkOut_ker :
    vkNoneIn [.load (.n (val% «verify_keccak» "x@2")) (.n (val% «verify_keccak» "cursor@14")) 0] vkSt = true ∧
    vkOutSL.all isAtom = true ∧
    (resid (atomsL vkOutSL)).all (ldR [(.n (val% «verify_keccak» "out_slot"), 0, 6), (.n (val% «verify_keccak» "s52#0"), 0, 1)]) = true ∧
    vkNoneIn (resid (atomsL vkOutSL)) vkSt = true ∧
    vkOutDL.all isAtom = true ∧
    (resid (atomsL vkOutDL)).all (ldR [(.n (val% «verify_keccak» "lane_tree"), 30, 55)]) = true ∧
    vkNoneIn (resid (atomsL vkOutDL)) vkSt = true := by
  decide +kernel

/-- The inputs' pairs: the low point's weights and the last claim's `μ`. -/
abbrev vkInPD : List Stmt := pairsDotT (.n (val% «verify_keccak» "low_tree")) (.n (val% «verify_keccak» "claims")) (consecOffs 14 270 16) 1327

theorem vkIn_ker :
    vkNoneIn [.load (.n (val% «verify_keccak» "fs0@15~9")) (.n (val% «verify_keccak» "claims")) 264] vkSt = true ∧
    vkNoneIn (eqtreeReads (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "low_tree")) 39 1273 4) vkSt = true ∧
    vkInPD.all isAtom = true ∧
    (resid (atomsL vkInPD)).all (ldR [(.n (val% «verify_keccak» "low_tree"), 14, 30), (.n (val% «verify_keccak» "claims"), 270, 286)]) = true ∧
    vkNoneIn (resid (atomsL vkInPD)) vkSt = true := by
  decide +kernel

/-- A residual atom of the slices: a read at the cursor, or the store of a read. -/
def slRes (a : Atom) : Bool := match a with
  | .load d p off => (p == .n (val% «verify_keccak» "cursor@16") && decide (off < 64) && !vkSt.contains a) ||
      (p == .n (val% «verify_keccak» "slices") && decide (off < 64) && d == .n (slB 1407 off) && vkSt.contains a)
  | _ => false

theorem vkSlices_ker :
    (slicesT (.n (val% «verify_keccak» "cursor@16")) 1402 1407).all isAtom = true ∧
    (resid (atomsL (slicesT (.n (val% «verify_keccak» "cursor@16")) 1402 1407))).all slRes = true := by
  decide +kernel

/-- The inputs' lane weights. -/
abbrev vkFinSL : List Stmt := slotLanesT 1392 1808 1809 0 2

/-- The shifts of the slices. -/
abbrev vkFinFT : List Stmt := foldT (fun j ↦ 2043 + j) 2107 (.n (val% «verify_keccak» "last_local"))

/-- `keccak_form`. -/
abbrev vkFinFA : List Stmt := (formAll (.n (val% «verify_keccak» "last_lanes")) vkSh (slotLaneV 1809 2) 3206).1

theorem vkFin_ker :
    vkNoneIn ([.load (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "claims")) 266, .load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 268,
      .load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 267] ++ (List.range 64).map fun z ↦ .load (.n ((val% «verify_keccak» "level[0]") + z)) (.n (val% «verify_keccak» "slices")) z)
      vkSt = true ∧
    vkFinSL.all isAtom = true ∧
    (resid (atomsL vkFinSL)).all (ldR [(.n (val% «verify_keccak» "in_slot"), 0, 6), (.n (val% «verify_keccak» "s72#0"), 0, 1)]) = true ∧
    vkNoneIn (resid (atomsL vkFinSL)) vkSt = true ∧
    vkFinFT.all isAtom = true ∧
    (resid (atomsL vkFinFT)).all (ldR [(.n (val% «verify_keccak» "last_local"), 0, 6)]) = true ∧
    vkNoneIn (resid (atomsL vkFinFT)) vkSt = true ∧
    vkFinFA.all isAtom = true ∧
    (resid (atomsL vkFinFA)).all (ldR [(.n (val% «verify_keccak» "last_lanes"), 0, 25)]) = true ∧
    vkNoneIn (resid (atomsL vkFinFA)) vkSt = true ∧
    (formAll (.n (val% «verify_keccak» "last_lanes")) vkSh (slotLaneV 1809 2) 3206).2.2 = 3419 := by
  decide +kernel

end
end LeanVM.Guest.B1.VerifySub
