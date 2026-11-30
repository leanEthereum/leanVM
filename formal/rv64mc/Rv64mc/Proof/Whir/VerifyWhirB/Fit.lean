/-
  Rv64mc.Proof.Whir.VerifyWhirB.Fit

  **Function 74's no-abort budget is satisfiable**: at every size and rate `whir_queries` tabulates
  (`16 ≤ log_n ≤ 30`, rates `1` to `4`) and at most `MAX_STACKED_CLAIMS = 512` stacked claims, `vwN` is below
  `2^23`, so `CtxB.fit` holds on the image's heap for every admissible shape. No callee's charge is bounded by the
  heap used so far: each term of `vwN` is a closed form in the level's sizes (`VerifyWhirB.Defs`).

  ## Main results

  * `levelsN_mono`, `vwN_mono`, `vwN_lt`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Inv

namespace Rv64mc.Proof.Whir.VerifyWhirB

/-- `levelsN` is monotone in the claim count. -/
theorem levelsN_mono {L n n' : Nat} (h : n ≤ n') :
    ∀ (fs qs : List Nat) (lv a : Nat), levelsN L n lv a fs qs ≤ levelsN L n' lv a fs qs
  | [], _, _, _ => by simp [levelsN]
  | [_], [], _, _ => by simp [levelsN]
  | [F], q :: _, lv, a => by
    simp only [levelsN, finN, ebN]
    have := Nat.mul_le_mul_right (StackClaimsOkB.wBudget L) h
    omega
  | _ :: _ :: _, [], _, _ => by simp [levelsN]
  | F :: F' :: fs, q :: qs, lv, a => by
    simp only [levelsN]
    exact Nat.add_le_add_left (levelsN_mono (L := L) h (F' :: fs) qs (lv + 1) (a + F)) _

theorem vwN_mono {L n n' : Nat} (qs : List Nat) (h : n ≤ n') : vwN L n qs ≤ vwN L n' qs := by
  unfold vwN
  have := levelsN_mono (L := L) h (DeriveConfigW.foldsOf L) qs 0 0
  omega

private theorem vwN_lt512 : ∀ k < 15, ∀ r < 4, vwN (16 + k) 512 (qsOf (16 + k) (r + 1)) < 2 ^ 23 := by
  decide +kernel

/-- **`vwN` is below `2^23`** at every tabulated size and rate and at most `512` stacked claims. -/
theorem vwN_lt {L r n : Nat} (hL : 16 ≤ L ∧ L ≤ 30) (hr : 1 ≤ r ∧ r ≤ 4) (hn : n ≤ 512) :
    vwN L n (qsOf L r) < 2 ^ 23 := by
  have h := vwN_lt512 (L - 16) (by omega) (r - 1) (by omega)
  rw [show 16 + (L - 16) = L by omega, show r - 1 + 1 = r by omega] at h
  exact Nat.lt_of_le_of_lt (vwN_mono _ hn) h

end Rv64mc.Proof.Whir.VerifyWhirB

/-- info: 'Rv64mc.Proof.Whir.VerifyWhirB.vwN_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyWhirB.vwN_lt
