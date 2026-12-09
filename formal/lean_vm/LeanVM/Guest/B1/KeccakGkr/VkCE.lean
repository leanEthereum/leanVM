/-
  LeanVM.Guest.B1.KeccakGkr.VkCE

  `verify_keccak`'s inputs, completely: the pack's and the slot's plain rounds, `μ` at the low
  point, the slices.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkCDK
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.StmtsAppend
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The inputs, completely

`slices_complete`: on `verify_keccak`'s evaluated valuation, the 64 slices at the cursor and at
`slices`, the reads are the slices, the sponge absorbing them ends with a full queue whose
permutation's capacity is the last one's, and the block holds.

`vkIn_complete`: on it, the last claim's value at `claims·g^528`, the low point at `in_point` and
its tree at `low_tree`, the last claim's `μ` at `claims·g^534`, the slices at the slot's rounds'
returned cursor and at `slices` in memory, the section holds (its calls with any relation): the
plain rounds return the oracle's words, `μ` at the low point is `multilinearEval`, the slot is
`in_point·τ_g`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- **The slices, completely.** -/
theorem slices_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ vkSlT, GoodS rd vkSt w σ st)
    {slices : List E} (hslL : slices.length = 64)
    (hcur : ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@27"))) slices)
    (hsl : ReadsAt rd (σ (.n (val% «verify_keccak» "slices"))) slices) :
    (∀ z < 64, σ (.n (slB vkSlB z)) = slices.getD z 0) ∧
      ((⟨(cap5 vkSlCap).map σ, []⟩ : Fs).absorbAll slices dsObserve).pend.length = rateScalars ∧
      capOf ((⟨(cap5 vkSlCap).map σ, []⟩ : Fs).absorbAll slices dsObserve).perm =
        (cap5 (val% «verify_keccak» "nxt[8]@22")).map σ ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkSlT next kret := by
  obtain ⟨k1, k3⟩ := vk_kerSl
  -- each read
  have mR : ∀ z < 64, ∀ st ∈ fsNextT (.n (val% «verify_keccak» "cursor@27")) z (slB vkSlB z), st ∈ vkSlT := by
    intro z hz st h
    rw [vkSlT, slicesT]
    refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨z / 4,
      List.mem_range.mpr (by omega), rfl⟩, List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
        List.mem_map.mpr ⟨z % 4, List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), rfl⟩,
        List.mem_append_left _ ?_⟩)⟩)
    rw [Nat.div_add_mod]; exact h
  have R : ∀ z < 64, σ (.n (slB vkSlB z)) = slices.getD z 0 := by
    intro z hz
    have hm := mR z hz _ List.mem_cons_self
    have hns : Atom.load (.n (slB vkSlB z)) (.n (val% «verify_keccak» "cursor@27")) z ∉ vkSt := by
      have := List.all_eq_true.mp k3 _ (load_mem_resid hm)
      simp only [slRes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ⟨-, h⟩ | ⟨⟨h, -⟩, -⟩
      · exact not_mem_of_noneIn h _ List.mem_cons_self
      · exact absurd h (by simp)
    obtain ⟨e, -, -⟩ := fsNext_complete (C := C) (fun st h ↦ hg st (mR z hz st h))
      hns (v := slices.getD z 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hcur z (by omega))
    exact e
  have H : ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkSlT next kret :=
    fun hn ↦ block_holds (S := vkSt) (w := w) k1 hσ hg
      (fun a ha ↦ by
        have hs := List.all_eq_true.mp k3 a ha
        cases a with
        | load d p off =>
          simp only [slRes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
          rcases hs with ⟨⟨rfl, hoff⟩, hns⟩ | ⟨⟨rfl, hoff⟩, rfl⟩
          · have hl : off < slices.length := by rw [hslL]; exact hoff
            -- (`vkSt` abstracted: elaborating `Side` at it unfolds the stores)
            generalize vkSt = S at hns ⊢
            exact Or.inr (side_load (not_mem_of_noneIn hns _ List.mem_cons_self) (hcur off hl))
          · left
            show LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) off (σ (.n (slB vkSlB off)))
            rw [R off hoff, List.getD_eq_getElem _ _ (by omega)]
            exact hsl off (by omega)
        | _ => simp [slRes] at hs) hn
  obtain ⟨-, -, hpl, hcap, -⟩ := slicesT_holds (H (next := True) (kret := fun _ ↦ True) trivial)
  have hm : (List.range 64).map (fun z ↦ σ (.n (slB vkSlB z))) = slices := by
    apply List.ext_getElem (by simp [hslL])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [R k (by simpa using h1), List.getD_eq_getElem _ _ h2]
  rw [hm] at hpl hcap
  exact ⟨R, hpl, hcap.trans rfl, H⟩

/-- **The inputs, completely.** -/
theorem vkIn_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ vkInT, GoodS rd vkSt w σ st)
    {v : E} (hv : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 528 v)
    {low : List E} (hlowL : low.length = 4)
    (hlow : ∀ t < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "in_point"))) t (low.getD t 0))
    (hT : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t,
      LoadHolds rd (σ (.n (val% «verify_keccak» "low_tree"))) (2 ^ t - 2 + i) ((eqKernel (low.take t)).getD i 0))
    {mu : List E} (hmuL : mu.length = 16)
    (hmu : ∀ k < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (534 + k) (mu.getD k 0))
    {slices : List E} (hslL : slices.length = 64)
    (hcur : ReadsAt rd (w (val% «verify_keccak» "fs0@27" + 5)) slices)
    (hsl : ReadsAt rd (σ (.n (val% «verify_keccak» "slices"))) slices) :
    σ (.n (val% «verify_keccak» "s36#7")) = v ∧
      (∀ j < 7, σ (.n (val% «verify_keccak» "fs0@26" + j)) = w (val% «verify_keccak» "fs0@26" + j)) ∧
      σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval mu low ∧
      σ (.n (val% «verify_keccak» "in_slot")) =
        σ (.n (val% «verify_keccak» "in_point")) * σ (.n (val% «verify_keccak» "tau_g")) ∧
      (∀ j < 7, σ (.n (val% «verify_keccak» "fs0@27" + j)) = w (val% «verify_keccak» "fs0@27" + j)) ∧
      (∀ z < 64, σ (.n (slB vkSlB z)) = slices.getD z 0) ∧
      ((⟨(List.range 5).map fun j ↦ w (val% «verify_keccak» "fs0@27" + j), []⟩ : Fs).absorbAll slices
        dsObserve).pend.length = rateScalars ∧
      capOf ((⟨(List.range 5).map fun j ↦ w (val% «verify_keccak» "fs0@27" + j), []⟩ : Fs).absorbAll slices
        dsObserve).perm = (cap5 (val% «verify_keccak» "nxt[8]@22")).map σ ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkInT next kret := by
  obtain ⟨k1, k2, k3, k5, k6⟩ := vk_kerIn
  have mEQ : ∀ st ∈ eqtreeT (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "low_tree")) 0
      (val% «verify_keccak» "low_tree" + 1) 4, st ∈ vkInT := fun st h ↦ by
    simp only [vkInT, List.mem_append, h, true_or, or_true]
  have mPD : ∀ st ∈ vkInPD, st ∈ vkInT := fun st h ↦ by
    simp only [vkInT, List.mem_append, h, true_or, or_true]
  have mCP : ∀ st ∈ (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n (vkSlCap + j))
      (.n (val% «verify_keccak» "fs0@27" + j)))), st ∈ vkInT := fun st h ↦ by
    simp only [vkInT, List.mem_append, h, true_or, or_true]
  have mSL : ∀ st ∈ vkSlT, st ∈ vkInT := fun st h ↦ by
    simp only [vkInT, List.mem_append, h, or_true]
  have gA : ∀ a, Stmt.atom a ∈ vkInT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  -- the atoms
  have e0 : σ (.n (val% «verify_keccak» "s36#7")) = v :=
    load_val (gA (.load (.n (val% «verify_keccak» "s36#7")) (.n (val% «verify_keccak» "claims")) 528)
      (by simp [vkInT])) (not_mem_of_noneIn k1 _ (by simp)) hv
  have gc1 := hg (.call fn_idx% «keccak_plain_rounds__L4»
    (cap5 (val% «verify_keccak» "fs0@25") ++ [.n (val% «verify_keccak» "cursor@25"), .n (val% «verify_keccak» "s36#7"),
      .n (val% «verify_keccak» "in_point"), .n (val% «verify_keccak» "tabs")])
    ((List.range 7).map fun j ↦ .n (val% «verify_keccak» "fs0@26" + j))) (by simp [vkInT])
  have e26 : ∀ j < 7, σ (.n (val% «verify_keccak» "fs0@26" + j)) = w (val% «verify_keccak» "fs0@26" + j) :=
    fun j hj ↦ gc1 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have mslot := good_mul ⟨idx_lt (by norm_num), idx_lt (by norm_num)⟩
    (gA (.mul (.n (val% «verify_keccak» "in_slot")) (.n (val% «verify_keccak» "in_point"))
      (.n (val% «verify_keccak» "tau_g"))) (by simp [vkInT]))
  have gc2 := hg (.call fn_idx% «keccak_plain_rounds__L5»
    (cap5 (val% «verify_keccak» "fs0@26") ++ [.n (val% «verify_keccak» "cursor@26"), .n (val% «verify_keccak» "low_value"),
      .n (val% «verify_keccak» "in_slot"), .n (val% «verify_keccak» "tabs")])
    ((List.range 7).map fun j ↦ .n (val% «verify_keccak» "fs0@27" + j))) (by simp [vkInT])
  have e27 : ∀ j < 7, σ (.n (val% «verify_keccak» "fs0@27" + j)) = w (val% «verify_keccak» "fs0@27" + j) :=
    fun j hj ↦ gc2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have ecp : ∀ j < 5, σ (.n (vkSlCap + j)) = σ (.n (val% «verify_keccak» "fs0@27" + j)) := fun j hj ↦
    hg _ (mCP _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  -- the low tree and `μ` at the low point
  have EQ : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (eqtreeT (.n (val% «verify_keccak» "in_point"))
        (.n (val% «verify_keccak» "low_tree")) 0 (val% «verify_keccak» "low_tree" + 1) 4) next kret :=
    fun hn ↦ eqtree_complete (by norm_num) (fun st h ↦ hg st (mEQ st h)) (not_mem_of_noneIn k2)
      hlowL (fun t ht ↦ by rw [zero_add]; exact hlow t ht) hT hn
  have PD : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkInPD next kret :=
    fun hn ↦ loads_complete k3 hσ (fun st h ↦ hg st (mPD st h)) k5 k6 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only at h1 h2 ⊢
        have := hT 4 (by norm_num) le_rfl (off - 14) (by norm_num; omega)
        rw [show 2 ^ 4 - 2 + (off - 14) = off by norm_num; omega] at this
        exact ⟨_, this⟩
      · simp only at h1 h2 ⊢
        have := hmu (off - 534) (by omega)
        rw [show 534 + (off - 534) = off by omega] at this
        exact ⟨_, this⟩) hn
  obtain ⟨hdot, -⟩ := pairsDotT_holds (C := fun _ _ _ ↦ True) (P := fun i ↦ (eqKernel low).getD i 0)
    (Q := fun i ↦ mu.getD i 0) (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      simp only [consecOffs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some] at hv
      have := hT 4 (by norm_num) le_rfl k (by norm_num; omega)
      rw [show low.take 4 = low by rw [← hlowL]; exact List.take_length] at this
      exact loadHolds_unique hv (by simpa using this))
    (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      simp only [consecOffs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some] at hv
      have := hmu k hk
      rw [List.getD_eq_getElem?_getD] at this
      exact loadHolds_unique hv this)
    (by simp [consecOffs]) (PD (next := True) (kret := fun _ ↦ True) trivial)
  rw [show (consecOffs 14 534 16).length = 16 from rfl,
    show pairsDotV (eqtreeS (val% «verify_keccak» "low_tree" + 1) 4) 16 =
      val% «verify_keccak» "mu_at_low@16" from rfl] at hdot
  have emu : σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval mu low := by
    rw [hdot, multilinearEval_eqAt mu low hmuL hlowL]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 16 := Finset.mem_range.1 hi
    rw [eqKernel_getD]
    simp [hlowL, hi']
  -- the slices
  have hc5 : (cap5 vkSlCap).map σ = (List.range 5).map fun j ↦ w (val% «verify_keccak» "fs0@27" + j) := by
    apply List.ext_getElem (by simp [cap5])
    intro j h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← e27 j (by omega), ← ecp j h2]
    interval_cases j <;> rfl
  obtain ⟨esl, hpl, hcp, SL⟩ := slices_complete (C := fun _ _ _ ↦ True) hσ
    (fun st h ↦ hg st (mSL st h)) hslL
    (by rw [show (val% «verify_keccak» "cursor@27") = val% «verify_keccak» "fs0@27" + 5 from rfl,
      e27 5 (by omega)]; exact hcur) hsl
  rw [hc5] at hpl hcp
  refine ⟨e0, e26, emu, mslot, e27, esl, hpl, hcp, fun {next kret} hn ↦ ?_⟩
  rw [vkInT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨by rw [e0]; exact hv, trivial, trivial, EQ (PD ⟨mslot, trivial, ?_⟩)⟩
  rw [holdsList_map_atoms]
  exact ⟨fun j hj ↦ ecp j hj, SL hn⟩

end
end LeanVM.Guest.B1.VerifySub
