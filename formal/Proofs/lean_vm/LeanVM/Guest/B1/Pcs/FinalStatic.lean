/-
  LeanVM.Guest.B1.Pcs.FinalStatic

  `pcs_final`'s static facts: its buffers, its pinned hints, its dispatches' arms against the
  shape's, and its callees' functions, distinct.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalGlue
import LeanVM.Guest.B1.KeccakGkr.FlatGI

/-!
# `pcs_final`'s static facts

What `completeAt_flatGRBK` and `pcs_final_placed_of_node` take of `pcs_final`'s body that no
valuation decides.

* `finalFlat_allocs`, `finalFlat_addrs`, `finalFlat_runs`: three `HeapBuf`s, no frame pointer and
  no frame run.
* `finalBody_pins`: the body's computed hints but the inline grind's window hints are pinned.
* `messageArms_eq`, `scaledArms_eq`, `finalFoldsArms_eq`, `closingArms_eq`, `foldMsgArms_eq`: the
  dispatches' arms are the shape's (the fold rounds' and the positions' are `foldArms_eq` and
  `positionsArms_eq`).
* `finalKidNames_nodup`: the eight callees' functions are distinct, at every size.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-! ## The body -/

/-- The body's three `HeapBuf`s: the final polynomial's, its scaled copy's and the query
records'. -/
theorem finalFlat_allocs :
    finalFlat.filterMap Main.Stmt.allocSz =
      [(.n 13, .inl (2 ^ pcsYrCap)), (.n 14, .inl (2 ^ pcsYrCap)),
        (.n 15, .inl (4 * guest_const% LIG_POS_CAP))] := rfl

/-- The body takes no pointer to its frame. -/
theorem finalFlat_addrs : finalFlat.filterMap Main.Stmt.addrS = [] := rfl

set_option maxRecDepth 100000 in
/-- The body has no frame run. -/
theorem finalFlat_runs (σ : Val) : runs (finalFlat.flatMap (flEvs σ)) = [] := rfl

/-- **The body's computed hints but the inline grind's window hints are pinned**, one kernel
check. -/
theorem finalBody_pins :
    Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll [] finalBody = true := by
  decide +kernel

/-! ## The arms -/

/-- The final polynomial's message's dispatch's arms are the shape's. -/
theorem messageArms_eq : pcsMessageArms = messageArms := by decide +kernel

/-- The scaled copy's dispatch's arms are the shape's. -/
theorem scaledArms_eq : pcsScaledArms = scaledTable.map (·.2) := by decide +kernel

/-- The queries' checks' dispatch's arms are the shape's. -/
theorem finalFoldsArms_eq : pcsFinalFoldsArms = finalFoldsTable.map (·.2.1) := by decide +kernel

/-- The closing rounds' dispatch's arms are the shape's. -/
theorem closingArms_eq : pcsClosingArms = closingTable.map (·.2) := by decide +kernel

/-- The polynomial's evaluation's dispatch's arms are the shape's. -/
theorem foldMsgArms_eq : pcsFoldMsgArms = foldFinalMsgNames.map (·.1) := by decide +kernel

/-! ## The callees' functions -/

/-- The eight callees' functions are distinct at every size, one kernel check. -/
theorem finalKidNames_nodup_all :
    ((List.range 17).all fun k ↦ decide (finalKidNames (k + 16)).Nodup) = true := by
  decide +kernel

/-- **The eight callees' functions are distinct**, for `2^n` words. -/
theorem finalKidNames_nodup {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : (finalKidNames n).Nodup := by
  have h := List.all_eq_true.mp finalKidNames_nodup_all (n - 16) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h16] at h
  exact of_decide_eq_true h

end
end LeanVM.Guest.B1.Pcs
