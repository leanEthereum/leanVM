/-
  LeanVM.Guest.B1.Pcs.FinalStatic

  `pcs_final`'s static facts: its buffers, its pinned hints, its dispatches' arms against the
  shape's, and its callees' functions, distinct.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalAt
import LeanVM.Guest.B1.KeccakGkr.FlatGI
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_final`'s static facts

What `completeAt_flatGRBK` and `pcs_final_placed_of_node` take of `pcs_final`'s body that no
valuation decides.

* `finalFlat_allocs`, `finalFlat_addrs`: two `HeapBuf`s and no frame pointer.
* `finalBody_pins`: the body's computed hints but the inline grind's window hints are pinned.
* `messageArms_eq`, `finalFoldsArms_eq`, `closingArms_eq`: the dispatches' arms are the shape's
  (the fold rounds' and the positions' are `foldArms_eq` and `positionsArms_eq`).
* `finalKidNames_nodup`: the six callees' functions are distinct, at every size.
* `finalShp_eval`: the words of `finalShp` are the frame's, the buffers' and the callees'.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding Layout
open LeanPcs

@[expose] public section

/-! ## The body -/

/-- The body's two `HeapBuf`s: the final polynomial's and the query records'. -/
theorem finalFlat_allocs :
    finalFlat.filterMap Main.Stmt.allocSz =
      [(.n 13, .inl (2 ^ pcsYrCap)), (.n 14, .inl (4 * guest_const% LIG_POS_CAP))] := rfl

/-- The body takes no pointer to its frame. -/
theorem finalFlat_addrs : finalFlat.filterMap Main.Stmt.addrS = [] := rfl

/-- **The body's computed hints but the inline grind's window hints are pinned**, one kernel
check. -/
theorem finalBody_pins :
    Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll [] finalBody = true := by
  decide +kernel

/-! ## The arms -/

/-- The final polynomial's message's dispatch's arms are the shape's. -/
theorem messageArms_eq : pcsMessageArms = messageArms := by decide +kernel

/-- The queries' checks' dispatch's arms are the shape's. -/
theorem finalFoldsArms_eq : pcsFinalFoldsArms = finalFoldsTable.map (·.2.1) := by decide +kernel

/-- The closing rounds' dispatch's arms are the shape's. -/
theorem closingArms_eq : pcsClosingArms = closingTable.map (·.2) := by decide +kernel

/-! ## The callees' functions -/

/-- The six callees' functions are distinct at every size, one kernel check. -/
theorem finalKidNames_nodup_all :
    ((List.range 17).all fun k ↦ decide (finalKidNames (k + 16)).Nodup) = true := by
  decide +kernel

/-- **The six callees' functions are distinct**, for `2^n` words. -/
theorem finalKidNames_nodup {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : (finalKidNames n).Nodup := by
  have h := List.all_eq_true.mp finalKidNames_nodup_all (n - 16) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h16] at h
  exact of_decide_eq_true h

/-! ## The words -/

/-- The words of a list of shapes are its head's and its tail's. -/
theorem evalL_cons_some {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {s : Shp} {ss : List Shp}
    {v : ℕ} (h : Shp.evalL α cert ω (s :: ss) = some v) :
    ∃ a b, s.eval α cert ω = some a ∧ Shp.evalL α cert ω ss = some b ∧ v = a + b := by
  simp only [Shp.evalL] at h
  split at h
  · rename_i a b ha hb
    exact ⟨a, b, ha, hb, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- **The words of `finalShp`** are `pcs_final`'s frame, its two buffers and its six callees'
words. -/
theorem finalShp_eval {n v : ℕ}
    (hv : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    ∃ vs : List ℕ, vs.length = 6 ∧
      (∀ j < 6, ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs =
        some (vs.getD j 0)) ∧
      v = LeanVM.Guest.Deployed.fs fn_idx% «pcs_final» +
        (2 ^ pcsYrCap + 4 * guest_const% LIG_POS_CAP) + vs.sum := by
  rw [finalShp, Shp.eval] at hv
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨v0, m0, h0, t0, rfl⟩ := evalL_cons_some hm
  obtain ⟨v1, m1, h1, t1, rfl⟩ := evalL_cons_some t0
  obtain ⟨v2, m2, h2, t2, rfl⟩ := evalL_cons_some t1
  obtain ⟨v3, m3, h3, t3, rfl⟩ := evalL_cons_some t2
  obtain ⟨v4, m4, h4, t4, rfl⟩ := evalL_cons_some t3
  obtain ⟨v5, m5, h5, t5, rfl⟩ := evalL_cons_some t4
  obtain rfl : m5 = 0 := (Option.some.inj t5).symm
  refine ⟨[v0, v1, v2, v3, v4, v5], rfl, fun j hj ↦ ?_, by simp [List.sum_cons]⟩
  interval_cases j
  exacts [h0, h1, h2, h3, h4, h5]

end
end LeanVM.Guest.B1.Pcs
