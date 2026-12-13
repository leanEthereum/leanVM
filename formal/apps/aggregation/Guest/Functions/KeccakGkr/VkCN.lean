/-
  Guest.Functions.KeccakGkr.VkCN

  `verify_keccak` on its layout: the honest valuation's arguments, oracle values and equations, the
  words the memory holds.
-/

module

public import Guest.Functions.KeccakGkr.VkCM
public import Guest.Functions.KeccakGkr.VkCR1
import Guest.Functions.KeccakGkr.VkCH
import Mathlib.Data.List.GetD

/-!
# The layout's facts

* `lins_atAllO_get`, `outsOk_atAllO_get`, `takenOuts_atAllO_get`: callee `i` placed after the
  frame pointers, results and demands before it: its words are among the callees', its results
  satisfy its `Out`, its returned layout is among the entered callees'.
* For `σ = D.σA …`: `σA_good` (the body's equations), `σA_params` (the arguments), `σA_ret` (a
  call's returns are its callee's results), `w_bits` (the bits of `y`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters

@[expose] public section

/-! ## Callees placed -/

theorem lins_atAllO_get : ∀ (ks : List KidO) (pre : List ℕ) (po : List (List E × Main.Layout))
    (pd : List Main.Layout) (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout)
    (i : ℕ) (hi : i < ks.length), i < fps.length → i < outs.length → i < dems.length →
    ∀ q ∈ ks[i].Lin (pre ++ fps.take (i + 1)) (po ++ outs.take i) (pd ++ dems.take i),
      q ∈ Kid.lins (atAllO pre po pd ks fps outs dems)
  | [], _, _, _, _, _, _, _, hi, _, _, _, _, _ => absurd hi (by simp)
  | _ :: _, _, _, _, [], _, _, _, _, h1, _, _, _, _ => absurd h1 (by simp)
  | _ :: _, _, _, _, _ :: _, [], _, _, _, _, h2, _, _, _ => absurd h2 (by simp)
  | _ :: _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, h3, _, _ => absurd h3 (by simp)
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, 0, _, _, _, _, q, hq => by
    simp only [List.take_succ_cons, List.take_zero, List.append_nil, List.getElem_cons_zero] at hq
    simp only [atAllO, Kid.lins, List.flatMap_cons, KidO.at]
    exact List.mem_append_left _ (List.mem_append_left _ hq)
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, i + 1, hi, h1, h2, h3, q, hq => by
    simp only [List.take_succ_cons, List.getElem_cons_succ] at hq
    simp only [atAllO, Kid.lins, List.flatMap_cons]
    refine List.mem_append_right _ ?_
    have := lins_atAllO_get ks (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ps os ds i
      (by simpa using hi) (by simpa using h1) (by simpa using h2) (by simpa using h3) q
      (by simpa only [List.append_assoc, List.singleton_append] using hq)
    simpa only [Kid.lins] using this

theorem outsOk_atAllO_get : ∀ (ks : List KidO) (pre : List ℕ) (po : List (List E × Main.Layout))
    (pd : List Main.Layout) (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
    OutsOk (atAllO pre po pd ks fps outs dems) outs →
    ∀ (i : ℕ) (hi : i < ks.length) (_ : i < fps.length) (h2 : i < outs.length) (h3 : i < dems.length),
      ks[i].taken = true → ks[i].Out (pre ++ fps.take (i + 1)) outs[i].1 outs[i].2 dems[i]
  | [], _, _, _, _, _, _, _, _, hi, _, _, _, _ => absurd hi (by simp)
  | _ :: _, _, _, _, [], _, _, _, _, _, h1, _, _, _ => absurd h1 (by simp)
  | _ :: _, _, _, _, _ :: _, [], _, _, _, _, _, h2, _, _ => absurd h2 (by simp)
  | _ :: _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, h3, _ => absurd h3 (by simp)
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, ho, 0, _, _, _, _, ht => by
    simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_zero]
    exact ho.1 ht
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, ho, i + 1, hi, h1, h2, h3, ht => by
    simp only [List.take_succ_cons, List.getElem_cons_succ] at ht ⊢
    have := outsOk_atAllO_get ks (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ps os ds ho.2 i
      (by simpa using hi) (by simpa using h1) (by simpa using h2) (by simpa using h3) ht
    simpa only [List.append_assoc, List.singleton_append] using this

theorem takenOuts_atAllO_get : ∀ (ks : List KidO) (pre : List ℕ) (po : List (List E × Main.Layout))
    (pd : List Main.Layout) (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout)
    (i : ℕ) (hi : i < ks.length) (_ : i < fps.length) (h2 : i < outs.length), i < dems.length →
    ks[i].taken = true → ∀ q ∈ outs[i].2, q ∈ takenOuts (atAllO pre po pd ks fps outs dems) outs
  | [], _, _, _, _, _, _, _, hi, _, _, _, _, _, _ => absurd hi (by simp)
  | _ :: _, _, _, _, [], _, _, _, _, h1, _, _, _, _, _ => absurd h1 (by simp)
  | _ :: _, _, _, _, _ :: _, [], _, _, _, _, h2, _, _, _, _ => absurd h2 (by simp)
  | _ :: _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, h3, _, _, _ => absurd h3 (by simp)
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, 0, _, _, _, _, ht, q, hq => by
    simp only [List.getElem_cons_zero] at ht hq
    simp only [atAllO, takenOuts, KidO.at, ht, ↓reduceIte]
    exact List.mem_append_left _ hq
  | k :: ks, pre, po, pd, p :: ps, o :: os, d :: ds, i + 1, hi, h1, h2, h3, ht, q, hq => by
    simp only [List.getElem_cons_succ] at ht hq
    simp only [atAllO, takenOuts]
    exact List.mem_append_right _ (takenOuts_atAllO_get ks (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ps os
      ds i (by simpa using hi) (by simpa using h1) (by simpa using h2) (by simpa using h3) ht q hq)

/-! ## The calls' returns in the oracle -/

/-- Call `k`'s return `j`. -/
def retIdx (k j : ℕ) : ℕ := ((vkCalls.getD k default).2.2.2.getD j (.n 0)).idx

/-- Call `k`'s return `j` is apart from the oracle's other values and names its call and position
in `vkRetTab`. -/
def retOkB (k j : ℕ) : Bool :=
  !(decide (15 ≤ retIdx k j) && decide (retIdx k j < 20)) && retIdx k j != 54 && retIdx k j != 84 &&
    retIdx k j != 88 && retIdx k j != step0I && retIdx k j != 668 && retIdx k j != 3410 &&
    VkData.vkRetTab.find? (fun r ↦ r.1 == retIdx k j) == some (retIdx k j, k, j)

theorem retTab_ok : ∀ k < 15, ∀ j < ((vkCalls.getD k default).2.2.2).length, retOkB k j = true := by
  decide +kernel

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

theorem w_retAt {k : ℕ} (hk : k < 15) {j : ℕ} (hj : j < ((vkCalls.getD k default).2.2.2).length) :
    D.w fs cert fp outs ((vkCalls.getD k default).2.2.2.getD j (.n 0)).idx = (outs.getD k ([], [])).1.getD j 0 := by
  have hb := retTab_ok k hk j hj
  simp only [retOkB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hb
  rw [show (3410 : ℕ) = vkE + 6 by rw [vkE_eq]] at h7
  unfold retIdx at h1 h2 h3 h4 h5 h6 h7 h8
  have h1' : ¬(15 ≤ ((vkCalls.getD k default).2.2.2.getD j (.n 0)).idx ∧
      ((vkCalls.getD k default).2.2.2.getD j (.n 0)).idx < 20) := by omega
  unfold w
  simp only [h1', h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

theorem w_bits {j : ℕ} (hj : j < 5) : D.w fs cert fp outs (15 + j) = bitE (D.ny.testBit j) := by
  unfold w
  simp only [show 15 ≤ 15 + j by omega, show 15 + j < 20 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-! ## The honest valuation -/

theorem argsA_length : (D.argsA A).length = vkNParams := rfl

theorem σA_idx (v : V) : D.σA fs cert rd A fp outs v = D.σA fs cert rd A fp outs (.n v.idx) := rfl

theorem σA_good {s : Stmt} (hs : s ∈ vkT) (hp : pinB s = false) :
    GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) s :=
  vk_good argsA_length hs hp

/-- The arguments: the sponge's run, the cursor, `g^τ`, `rho`, the weights, `in_value`,
`out_value`, `z_vals`, `slices`, the window tables, the stream. -/
theorem σA_params :
    D.σA fs cert rd A fp outs (.n 0) = ptr A.fsE ∧ D.σA fs cert rd A fp outs (.n 1) = ptr A.curE ∧
    D.σA fs cert rd A fp outs (.n 2) = gen ^ D.τ ∧ D.σA fs cert rd A fp outs (.n 3) = ptr A.rhoE ∧
    D.σA fs cert rd A fp outs (.n 4) = ptr A.wtsE ∧ D.σA fs cert rd A fp outs (.n 5) = D.inv ∧
    D.σA fs cert rd A fp outs (.n 6) = D.outv ∧ D.σA fs cert rd A fp outs (.n 7) = ptr A.zvE ∧
    D.σA fs cert rd A fp outs (.n 8) = ptr A.slE ∧ D.σA fs cert rd A fp outs (.n 9) = ptr A.tbE ∧
    D.σA fs cert rd A fp outs (.n 10) = A.stream := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [σA_param (by decide)]; rfl)

/-- **A call's returns are its callee's results.** -/
theorem σA_ret {k : ℕ} (hk : k < 15) {j : ℕ} (hj : j < ((vkCalls.getD k default).2.2.2).length) :
    D.σA fs cert rd A fp outs ((vkCalls.getD k default).2.2.2.getD j (.n 0)) =
      (outs.getD k ([], [])).1.getD j 0 := by
  rw [← w_retAt (D := D) (fs := fs) (cert := cert) (fp := fp) hk hj]
  have hm : (vkCalls.getD k default).2.2.2.getD j (.n 0) ∈ (vkCalls.getD k default).2.2.2 := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hkl : k < vkCalls.length := by rw [show vkCalls.length = 15 from rfl]; exact hk
  have hc : vkCalls.getD k default ∈ vkCalls := by
    rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem hkl
  have hc' : vkCalls.getD k default ∈ vkPre.filterMap Main.Stmt.callS := by
    rw [vkPre_kernel.2.2.2.2]; exact hc
  have hmem := List.mem_filterMap.mp hc'
  obtain ⟨s, hs, hcs⟩ := hmem
  have hsT : s ∈ vkT := by rw [vkT_pre]; exact List.mem_append_left _ hs
  cases s with
  | call f args rets =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hcs
    have hg := σA_good (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
      hsT (by simp [pinB])
    rw [← hcs] at hm ⊢
    exact hg _ hm
  | callIf c f args =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hcs
    rw [← hcs] at hm
    simp at hm
  | _ => simp [Main.Stmt.callS] at hcs

end VkData

end
end LeanVM.Guest.Functions.VerifySub
