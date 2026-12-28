/-
  LeanVM.Guest.Budget.Instrs

  `main`'s instruction bound (`mainCount`) at the honest counts within a budget linear in the
  node's work (`mainInstrs`).
-/

module

public import LeanVM.Guest.Budget.MainCount
public import LeanVM.Guest.B1.Main.MainHonestFit
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Complete
import Mathlib.Tactic.Ring

/-!
# The instruction budget

`mainInstrs H c5 s5 v5 jt`: per unit of work, `mainCount`'s terms: a constant, `main`'s static
callees and the claim lists' constants, the claim lists' slope per declared claim, the costliest of
the three duplicates' loops per coverage slot (a slot is a claim or one loop's duplicate), the raw
signatures' loops per raw signature, a frame of the raw leanPCS loop and
`verify_lean_pcs_statement`'s constant per raw leanPCS statement and its slope per opening proof, a
frame of the merge's loop and `merge_lean_pcs_statements`' constant per merge,
`da_verify`'s constant per direct blob and slopes per row and padded row, the children's loop
(`kidStLin`): `c5` and `aggregate_claims`' per child and `s5` per child's claim, and the children's
proofs' loop (`kidPfLin`): `v5 μ r` per child of announced stack log `μ` and rate `r`.
`mainCount_le`: on the honest run within the limits, `mainCount` at the claim lists' and
`da_verify`'s affine bounds and the children's loops' `kidStLin` and `kidPfLin`, plus `jt`, is at
most it.
-/
namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (Linear work)
open LeanVM.Guest.B1.Main (hm hData hData_bounds coverage_eq xPlan sPlan pPlan)

@[expose] public section

/-- **The children's loop's instructions** at the work `u`: `c5` per child, `s5` per child's
claim. -/
def kidStLin (c5 s5 : ℕ) (u : End.Work) : ℕ := c5 * u.children + s5 * u.childClaims

/-- **The children's proofs' loop's instructions** at the work `u`: `v5 μ r` per child of announced
stack log `μ` and rate `r`. -/
def kidPfLin (v5 : ℕ → ℕ → ℕ) (u : End.Work) : ℕ := (u.childShapes.map fun p => v5 p.1 p.2).sum

variable {ω fs : FnId → ℕ}

/-- **The instruction budget** at `ω`: `mainCount`'s terms, linearly in the work, the children's
loops' at `kidStLin c5 s5` and `kidPfLin v5`. -/
def mainInstrs (H : MainCounts ω fs) (c5 s5 : ℕ) (v5 : ℕ → ℕ → ℕ) (jt : ℕ) : Linear where
  base := ω fn_idx% «main» + H.kExp + H.kSd + jt + 3 * H.clA
  declared := H.clS
  coverage := max H.kDupX (max H.kDupS H.kDupP) + H.kLeanPcsPin
  rawXmss := H.kRawX
  rawSphincs := H.kRawS
  rawLeanPcs := ω fn_idx% main_loop5 + H.leanPcsA
  rawLeanPcsOpeningProofs := H.leanPcsS
  merges := ω fn_idx% main_loop9 + H.mergeA
  rawDa := H.dvA
  rawDaRows := H.dvR
  rawDaPad := H.dvP
  children := c5 + H.aggC + H.aggD
  childClaims := s5
  childShape := v5

/-- **`main`'s instruction bound within the budget** on the honest run within the limits, the
claim lists within their affine bounds on their claims, the raw leanPCS statement's loop within a
frame and `verify_lean_pcs_statement`'s constant per statement and its slope per opening proof,
`da_verify` on its rows, the children's loops within `kidStLin c5 s5` and `kidPfLin v5`, the merge's loop
within a frame and `merge_lean_pcs_statements`' constant per merge. -/
theorem mainCount_le (H : MainCounts ω fs) (c5 s5 : ℕ) (v5 : ℕ → ℕ → ℕ) (jt : ℕ)
    {iv : Digest256} {s : NodeStatement} {w : NodeWitness} (hl : GuestLimits s w) :
    mainCount H (hm fs 0 iv s w) (H.clA + H.clS * s.claims.xmss.length)
      (H.clA + H.clS * s.claims.sphincs.length) (H.clA + H.clS * s.claims.leanPcs.length)
      (H.dvA + H.dvR * (work s w).rawDaRows + H.dvP * (work s w).rawDaPad)
      ((ω fn_idx% main_loop5 + H.leanPcsA) * (work s w).rawLeanPcs + H.leanPcsS * (work s w).rawLeanPcsOpeningProofs)
      (kidStLin c5 s5 (work s w)) (kidPfLin v5 (work s w))
      ((ω fn_idx% main_loop9 + H.mergeA) * (work s w).merges) + jt ≤
      (mainInstrs H c5 s5 v5 jt).eval (work s w) := by
  have hcov := coverage_eq (s := s) (w := w)
  simp only [List.length_append] at hcov
  have hd : (hm fs 0 iv s w).nd ≤ 1 := (hData_bounds hl fs 0).nd
  have hdecl : s.claims.xmss.length + s.claims.sphincs.length + s.claims.leanPcs.length ≤ (work s w).declared := by
    simp only [work]; omega
  have hcov' : Coverage.planSlots s w = (work s w).coverage := rfl
  have e1 : (hm fs 0 iv s w).nxd = (xPlan s w).duplicates.length := rfl
  have e2 : (hm fs 0 iv s w).nsd = (sPlan s w).duplicates.length := rfl
  have e2p : (hm fs 0 iv s w).npd = (pPlan s w).duplicates.length := rfl
  have e2c : (hm fs 0 iv s w).npc = s.claims.leanPcs.length := rfl
  have e3 : (hm fs 0 iv s w).nrx = (work s w).rawXmss := rfl
  have e4 : (hm fs 0 iv s w).nrs = (work s w).rawSphincs := rfl
  have e5 : (hm fs 0 iv s w).nc = (work s w).children := rfl
  have e6 : (hm fs 0 iv s w).nd = (work s w).rawDa := rfl
  -- the duplicates: each takes a coverage slot of its own
  have cD : (hm fs 0 iv s w).nxd * H.kDupX + (hm fs 0 iv s w).nsd * H.kDupS + (hm fs 0 iv s w).npd * H.kDupP ≤
      max H.kDupX (max H.kDupS H.kDupP) * (work s w).coverage := by
    have h1 : H.kDupX ≤ max H.kDupX (max H.kDupS H.kDupP) := le_max_left _ _
    have h2 : H.kDupS ≤ max H.kDupX (max H.kDupS H.kDupP) := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : H.kDupP ≤ max H.kDupX (max H.kDupS H.kDupP) := le_trans (le_max_right _ _) (le_max_right _ _)
    refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))
      (Nat.mul_le_mul_left _ h3)) ?_
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm (_ + _)]
    exact Nat.mul_le_mul_left _ (by rw [e1, e2, e2p]; omega)
  -- the pin: once a slot of the leanPCS table, a coverage slot each
  have cP : ((hm fs 0 iv s w).npc + (hm fs 0 iv s w).npd) * H.kLeanPcsPin ≤ H.kLeanPcsPin * (work s w).coverage := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by rw [e2p, e2c]; omega)
  have cX : H.clS * s.claims.xmss.length + H.clS * s.claims.sphincs.length + H.clS * s.claims.leanPcs.length ≤
      H.clS * (work s w).declared := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hdecl
  unfold mainCount
  simp only [Linear.eval, mainInstrs]
  rw [e3, e4]
  have r3 : (work s w).rawXmss * H.kRawX = H.kRawX * (work s w).rawXmss := Nat.mul_comm _ _
  have r4 : (work s w).rawSphincs * H.kRawS = H.kRawS * (work s w).rawSphincs := Nat.mul_comm _ _
  have eC : (max H.kDupX (max H.kDupS H.kDupP) + H.kLeanPcsPin) * (work s w).coverage =
      max H.kDupX (max H.kDupS H.kDupP) * (work s w).coverage + H.kLeanPcsPin * (work s w).coverage := Nat.add_mul _ _ _
  have hRaw : (if (hm fs 0 iv s w).nrp = 0 then 0 else
      (ω fn_idx% main_loop5 + H.leanPcsA) * (work s w).rawLeanPcs + H.leanPcsS * (work s w).rawLeanPcsOpeningProofs) ≤
      (ω fn_idx% main_loop5 + H.leanPcsA) * (work s w).rawLeanPcs + H.leanPcsS * (work s w).rawLeanPcsOpeningProofs := by
    split_ifs
    exacts [Nat.zero_le _, le_rfl]
  have hMg : (if (hm fs 0 iv s w).nm = 0 then 0 else (ω fn_idx% main_loop9 + H.mergeA) * (work s w).merges) ≤
      (ω fn_idx% main_loop9 + H.mergeA) * (work s w).merges := by
    split_ifs
    exacts [Nat.zero_le _, le_rfl]
  -- the direct blob
  have hDa : (if (hm fs 0 iv s w).nd = 1 then
      H.dvA + H.dvR * (work s w).rawDaRows + H.dvP * (work s w).rawDaPad else 0) ≤
      H.dvA * (work s w).rawDa + H.dvR * (work s w).rawDaRows +
        H.dvP * (work s w).rawDaPad := by
    split_ifs with h1
    · have hra : (work s w).rawDa = 1 := by rw [← e6, h1]
      rw [hra]; omega
    · omega
  -- the children
  have hCh : (if (hm fs 0 iv s w).nc = 0 then 0 else
      kidStLin c5 s5 (work s w) + kidPfLin v5 (work s w) + (H.aggC + H.aggD * (hm fs 0 iv s w).nc)) ≤
      (c5 + H.aggC + H.aggD) * (work s w).children + s5 * (work s w).childClaims +
        ((work s w).childShapes.map fun p => v5 p.1 p.2).sum := by
    split_ifs with h0
    · omega
    · have hn1 : 1 ≤ (work s w).children := Nat.pos_of_ne_zero (by rw [← e5]; exact h0)
      have : H.aggC ≤ H.aggC * (work s w).children := Nat.le_mul_of_pos_right _ hn1
      have e7 : (c5 + H.aggC + H.aggD) * (work s w).children = c5 * (work s w).children +
          H.aggC * (work s w).children + H.aggD * (work s w).children := by ring
      rw [e5]
      unfold kidStLin kidPfLin
      omega
  omega

end
end LeanVM.Guest.Budget
