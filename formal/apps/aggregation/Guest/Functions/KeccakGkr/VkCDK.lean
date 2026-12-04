/-
  Guest.Functions.KeccakGkr.VkCDK

  What the kernel checks of `verify_keccak`'s openings.
-/

module

public import Guest.Functions.KeccakGkr.VkCCK
import Guest.ValRef
import Guest.Data.ValNames.«verify_keccak»

/-!
# The openings' blocks

`vk_ker`: of each opening's blocks, the loads that are not stores and the residual loads' pointers: the committed
outputs' lane weights (`vkOutSL`) and their dot product (`vkOutDL`), the inputs' pairs (`vkInPD`), the slices
(`slRes`), the inputs' lane weights (`vkFinSL`), the shifts (`vkFinFT`) and `keccak_form` (`vkFinFA`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-- The committed outputs' lane weights. -/
abbrev vkOutSL : List Stmt := slotLanesT 916 929 930 1 1

/-- The committed outputs' dot product. -/
abbrev vkOutDL : List Stmt := dotLoadsT ((List.range 25).map (slotLaneV 930 1)) (.n (val% «verify_keccak» "lane_tree")) 30 1113

/-- The inputs' pairs: the low point's weights and the last claim's `μ`. -/
abbrev vkInPD : List Stmt := pairsDotT (.n (val% «verify_keccak» "low_tree")) (.n (val% «verify_keccak» "claims")) (consecOffs 14 270 16) 1260

/-- A residual atom of the slices: a read at the cursor, not a store, or a load of a read into the slices. -/
def slRes (a : Atom) : Bool := match a with
  | .load d p off => (p == .n (val% «verify_keccak» "cursor@16") && decide (off < 64) && noneIn [a] vkSt) ||
      (p == .n (val% «verify_keccak» "slices") && decide (off < 64) && d == .n (slB 1340 off))
  | _ => false

/-- The inputs' lane weights. -/
abbrev vkFinSL : List Stmt := slotLanesT 1325 1741 1742 0 2

/-- The shifts of the slices. -/
abbrev vkFinFT : List Stmt := foldT (fun j ↦ 1976 + j) 2040 (.n (val% «verify_keccak» "last_local"))

/-- `keccak_form`. -/
abbrev vkFinFA : List Stmt := (formAll (.n (val% «verify_keccak» "last_lanes")) vkSh (slotLaneV 1742 2) 3139).1

/-- **The openings' blocks, by one kernel evaluation** (their stores, `vkSt`, evaluated once): the committed
outputs' (`.1`), the inputs' pairs (`.2.1`), the slices (`.2.2.1`), the inputs' lane weights, shifts and
`keccak_form` (`.2.2.2`). -/
theorem vk_ker :
    (noneIn [.load (.n (val% «verify_keccak» "x@2")) (.n (val% «verify_keccak» "cursor@14")) 0] vkSt = true ∧
      vkOutSL.all isAtom = true ∧
      (resid (atomsL vkOutSL)).all (ldR [(.n (val% «verify_keccak» "out_slot"), 0, 6), (.n (val% «verify_keccak» "s52#0"), 0, 1)]) = true ∧
      noneIn (resid (atomsL vkOutSL)) vkSt = true ∧
      vkOutDL.all isAtom = true ∧
      (resid (atomsL vkOutDL)).all (ldR [(.n (val% «verify_keccak» "lane_tree"), 30, 55)]) = true ∧
      noneIn (resid (atomsL vkOutDL)) vkSt = true) ∧
    (noneIn [.load (.n (val% «verify_keccak» "fs0@15~9")) (.n (val% «verify_keccak» "claims")) 264] vkSt = true ∧
      noneIn (eqtreeReads (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "low_tree")) 39 1206 4) vkSt = true ∧
      vkInPD.all isAtom = true ∧
      (resid (atomsL vkInPD)).all (ldR [(.n (val% «verify_keccak» "low_tree"), 14, 30), (.n (val% «verify_keccak» "claims"), 270, 286)]) = true ∧
      noneIn (resid (atomsL vkInPD)) vkSt = true) ∧
    ((slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340).all isAtom = true ∧
      (resid (atomsL (slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340))).all slRes = true) ∧
    (noneIn ([.load (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "claims")) 266, .load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 268,
        .load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 267] ++ (List.range 64).map fun z ↦ .load (.n ((val% «verify_keccak» "level[0]") + z)) (.n (val% «verify_keccak» "slices")) z)
        vkSt = true ∧
      vkFinSL.all isAtom = true ∧
      (resid (atomsL vkFinSL)).all (ldR [(.n (val% «verify_keccak» "in_slot"), 0, 6), (.n (val% «verify_keccak» "s72#0"), 0, 1)]) = true ∧
      noneIn (resid (atomsL vkFinSL)) vkSt = true ∧
      vkFinFT.all isAtom = true ∧
      (resid (atomsL vkFinFT)).all (ldR [(.n (val% «verify_keccak» "last_local"), 0, 6)]) = true ∧
      noneIn (resid (atomsL vkFinFT)) vkSt = true ∧
      vkFinFA.all isAtom = true ∧
      (resid (atomsL vkFinFA)).all (ldR [(.n (val% «verify_keccak» "last_lanes"), 0, 25)]) = true ∧
      noneIn (resid (atomsL vkFinFA)) vkSt = true ∧
      (formAll (.n (val% «verify_keccak» "last_lanes")) vkSh (slotLaneV 1742 2) 3139).2.2 = 3352) := by
  decide +kernel

end
end LeanVM.Guest.Functions.VerifySub
