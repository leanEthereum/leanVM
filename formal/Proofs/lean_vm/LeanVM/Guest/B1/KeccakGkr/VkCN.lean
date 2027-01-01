/-
  LeanVM.Guest.B1.KeccakGkr.VkCN

  `verify_keccak` on its layout: the honest valuation's arguments, oracle values and equations, the
  words the memory holds.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCM
public import LeanVM.Guest.B1.KeccakGkr.VkCR1
import LeanVM.Guest.B1.KeccakGkr.VkCH
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The layout's facts

* `lins_atAllO_get`, `takenOuts_atAllO_get`: callee `i` placed after the
  frame pointers, results and demands before it: its words are among the callees', its returned
  layout is among the entered callees'.
* For `σ = D.σA …`: `σA_good` (the body's equations), `σA_params` (the arguments), `σA_ret` (a
  call's returns are its callee's results), `w_bits` (the bits of `y`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
  !(decide (14 ≤ retIdx k j) && decide (retIdx k j < 19)) && retIdx k j != v% "rounds" &&
    retIdx k j != v% "claims" && retIdx k j != v% "inst_tree" && retIdx k j != step0I && retIdx k j != v% "fs0@13~4"
        && retIdx k j != vkE + 6 &&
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
  unfold retIdx at h1 h2 h3 h4 h5 h6 h7 h8
  have h1' : ¬(14 ≤ ((vkCalls.getD k default).2.2.2.getD j (.n 0)).idx ∧
      ((vkCalls.getD k default).2.2.2.getD j (.n 0)).idx < 19) := by omega
  unfold w
  simp only [h1', h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

theorem w_bits {j : ℕ} (hj : j < 5) : D.w fs cert fp outs (14 + j) = bitE (D.ny.testBit j) := by
  unfold w
  simp only [show 14 ≤ 14 + j by omega, show 14 + j < 19 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-! ## The honest valuation -/

theorem argsA_length : (D.argsA A).length = vkNParams := rfl

theorem σA_idx (v : V) : D.σA fs cert rd A fp outs v = D.σA fs cert rd A fp outs (.n v.idx) := rfl

theorem σA_good {s : Stmt} (hs : s ∈ vkT) (hp : pinB s = false) :
    GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) s :=
  vk_good argsA_length hs hp

/-- The arguments: the sponge's run, the cursor, `g^τ`, `rho`, the weights, `in_value`,
`out_value`, `z_vals`, `slices`, the stream. -/
theorem σA_params :
    D.σA fs cert rd A fp outs (.n v% "fs0") = ptr A.fsE ∧ D.σA fs cert rd A fp outs (.n v% "cursor@1") = ptr A.curE ∧
    D.σA fs cert rd A fp outs (.n v% "tau_g") = gen ^ D.τ ∧ D.σA fs cert rd A fp outs (.n v% "rho") = ptr A.rhoE ∧
    D.σA fs cert rd A fp outs (.n v% "weights") = ptr A.wtsE ∧ D.σA fs cert rd A fp outs (.n v% "in_value") = D.inv ∧
    D.σA fs cert rd A fp outs (.n v% "out_value") = D.outv ∧ D.σA fs cert rd A fp outs (.n v% "z_vals") = ptr A.zvE ∧
    D.σA fs cert rd A fp outs (.n v% "slices") = ptr A.slE ∧ D.σA fs cert rd A fp outs (.n v% "stream") = A.stream := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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
end LeanVM.Guest.B1.VerifySub
