/-
  LeanVM.Guest.B1.KeccakGkr.VkCDK

  What the kernel checks of `verify_keccak`'s openings.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCCK.Steps
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.B1.KeccakGkr.EqTreeC
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The openings' blocks

`vk_ker`: of each opening's blocks, the loads that are not stores and the residual loads' pointers: the committed
outputs' lane weights (`vkOutSL`) and their dot product (`vkOutDL`), the inputs' pairs (`vkInPD`), the slices
(`slRes`), the inputs' lane weights (`vkFinSL`), the shifts (`vkFinFT`) and `keccak_form` (`vkFinFA`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd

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

/-- **`verify_keccak`'s stores, in one kernel evaluation**: the checks that read the body's stores
(`vkSt`) evaluate them once. The first record's (`vkFirst_kernel`), each step's core (`step_ker`), the
openings' blocks (`vk_ker`) and the pointers no store goes through (`vk_ker2`). -/
theorem vk_stores :
    (noneIn (eqtreeReads (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "mu_tree")) 0 159 4) vkSt = true ∧
      noneIn (eqtreeReads (.n (val% «verify_keccak» "r_lane")) (.n (val% «verify_keccak» "lane_tree")) 0 230 5) vkSt = true ∧
      noneIn (eqtreeReads (.n (val% «verify_keccak» "segment")) (.n (val% «verify_keccak» "segment_tree")) 0 338 1) vkSt = true ∧
      noneIn ((List.range 16).map fun i ↦ .load (.n ((val% «verify_keccak» "s36.u0.s0#0") + i)) (.n (val% «verify_keccak» "mu_tree")) (14 + i)) vkSt = true ∧
      vkFirstPD.all isAtom = true ∧
      (resid (atomsL vkFirstPD)).all (ldR [(.n (val% «verify_keccak» "lane_tree"), 30, 55), (.n (val% «verify_keccak» "output_lanes"), 0, 25)]) = true ∧
      noneIn (resid (atomsL vkFirstPD)) vkSt = true ∧
      noneIn [.load (.n (val% «verify_keccak» "s45#0")) (.n (val% «verify_keccak» "segment_tree")) 1] vkSt = true) ∧
    (∀ s < 12, stepKer s (stepB s)) ∧
    ((noneIn [.load (.n (val% «verify_keccak» "x@2")) (.n (val% «verify_keccak» "cursor@14")) 0] vkSt = true ∧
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
        (formAll (.n (val% «verify_keccak» "last_lanes")) vkSh (slotLaneV 1742 2) 3139).2.2 = 3352)) ∧
    (noStoreVia [.n (val% «verify_keccak» "cursor@1"), .n (val% «verify_keccak» "chi")] vkSt = true ∧
      (vkFirstT ++ vkStepsT ++ vkOutT ++ vkInT ++ vkFinT).all (fun s ↦ !pinB s) = true) := by
  decide +kernel

/-- The first record's checks. -/
theorem vkFirst_kernel :
    noneIn (eqtreeReads (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "mu_tree")) 0 159 4) vkSt = true ∧
    noneIn (eqtreeReads (.n (val% «verify_keccak» "r_lane")) (.n (val% «verify_keccak» "lane_tree")) 0 230 5) vkSt = true ∧
    noneIn (eqtreeReads (.n (val% «verify_keccak» "segment")) (.n (val% «verify_keccak» "segment_tree")) 0 338 1) vkSt = true ∧
    noneIn ((List.range 16).map fun i ↦ .load (.n ((val% «verify_keccak» "s36.u0.s0#0") + i)) (.n (val% «verify_keccak» "mu_tree")) (14 + i)) vkSt = true ∧
    vkFirstPD.all isAtom = true ∧
    (resid (atomsL vkFirstPD)).all (ldR [(.n (val% «verify_keccak» "lane_tree"), 30, 55), (.n (val% «verify_keccak» "output_lanes"), 0, 25)]) = true ∧
    noneIn (resid (atomsL vkFirstPD)) vkSt = true ∧
    noneIn [.load (.n (val% «verify_keccak» "s45#0")) (.n (val% «verify_keccak» "segment_tree")) 1] vkSt = true :=
  vk_stores.1

/-- **What the kernel checks of each of the twelve steps' cores** (`stepKer`, `VkCCK/Steps.lean`). -/
theorem step_ker : ∀ s < 12, stepKer s (stepB s) := vk_stores.2.1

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
      (formAll (.n (val% «verify_keccak» "last_lanes")) vkSh (slotLaneV 1742 2) 3139).2.2 = 3352) :=
  vk_stores.2.2.1

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- **The first claim's record, completely.** -/
theorem vkFirst_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ vkFirstT, GoodS rd vkSt w σ s)
    {chis outs rl : List E} {r0 : E} (h4 : 4 ≤ chis.length)
    (hzv : ∀ i < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "z_vals"))) i (chis.getD i 0))
    (hrlL : rl.length = 5) (hrl : ∀ i < 5, LoadHolds rd (σ (.n (val% «verify_keccak» "r_lane"))) i (rl.getD i 0))
    (hseg : LoadHolds rd (σ (.n (val% «verify_keccak» "segment"))) 0 r0) (houts : outs.length = 25)
    (hol : ReadsAt rd (σ (.n (val% «verify_keccak» "output_lanes"))) outs)
    (hT203 : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t,
      LoadHolds rd (σ (.n (val% «verify_keccak» "mu_tree"))) (2 ^ t - 2 + i) ((eqKernel ((chis.take 4).take t)).getD i 0))
    (hT274 : ∀ t, 1 ≤ t → t ≤ 5 → ∀ i < 2 ^ t,
      LoadHolds rd (σ (.n (val% «verify_keccak» "lane_tree"))) (2 ^ t - 2 + i) ((eqKernel (rl.take t)).getD i 0))
    (hT382 : ∀ i < 2, LoadHolds rd (σ (.n (val% «verify_keccak» "segment_tree"))) i ((eqKernel [r0]).getD i 0)) :
    σ (.n (val% «verify_keccak» "s32#0")) = 1 ∧ σ (.n (val% «verify_keccak» "s40#1")) = σ (.n (val% «verify_keccak» "lane_tree")) * gen ^ 30 ∧
    (∀ i < 16, σ (.n ((val% «verify_keccak» "s36.u0.s0#0") + i)) = (eqKernel (chis.take 4)).getD i 0) ∧
    σ (.n (val% «verify_keccak» "s45#2")) = σ (.n (val% «verify_keccak» "x@1")) + (eqKernel [r0]).getD 1 0 *
      ∑ k ∈ range 25, (eqKernel rl).getD k 0 * outs.getD k 0 ∧
    ∀ {next : Prop} {kret : List E → Prop},
      LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 1 (σ (.n (val% «verify_keccak» "s32#0"))) → LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 2 (σ (.n (val% «verify_keccak» "point"))) →
      (∀ i < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (6 + i) (σ (.n ((val% «verify_keccak» "s36.u0.s0#0") + i)))) →
      LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 3 (σ (.n (val% «verify_keccak» "s40#1"))) → LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 0 (σ (.n (val% «verify_keccak» "s45#2"))) →
      next → Stmt.HoldsList C rd σ vkFirstT next kret := by
  obtain ⟨k1, k2, k3, k4, k5, k7, k8, k9⟩ := vkFirst_kernel
  have gA : ∀ a, Stmt.atom a ∈ vkFirstT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  have mE1 : ∀ s ∈ eqtreeT (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "mu_tree")) 0 159 4, s ∈ vkFirstT := fun s hs ↦ by
    rw [vkFirstT]; exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))))))
  have mCW : ∀ s ∈ copyWordsT (.n (val% «verify_keccak» "mu_tree")) (.n (val% «verify_keccak» "claims")) 14 6 213 16, s ∈ vkFirstT := fun s hs ↦ by
    rw [vkFirstT]; exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))))))
  have mE2 : ∀ s ∈ eqtreeT (.n (val% «verify_keccak» "r_lane")) (.n (val% «verify_keccak» "lane_tree")) 0 230 5, s ∈ vkFirstT := fun s hs ↦ by
    rw [vkFirstT]; exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))))
  have mE3 : ∀ s ∈ eqtreeT (.n (val% «verify_keccak» "segment")) (.n (val% «verify_keccak» "segment_tree")) 0 338 1, s ∈ vkFirstT := fun s hs ↦ by
    rw [vkFirstT]; exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
  have mPD : ∀ s ∈ vkFirstPD, s ∈ vkFirstT := fun s hs ↦ by
    rw [vkFirstT]; exact (List.mem_append_left _ (List.mem_append_right _ hs))
  -- the atoms
  have c202 : σ (.n (val% «verify_keccak» "s32#0")) = word 1 0 := gA ((.const (.n (val% «verify_keccak» "s32#0")) (word 1 0))) (by simp [vkFirstT])
  have c380 : σ (.n (val% «verify_keccak» "s40#0")) = word 1073741824 0 :=
    gA ((.const (.n (val% «verify_keccak» "s40#0")) (word 1073741824 0))) (by simp [vkFirstT])
  have m381 := mulG (by norm_num) (by norm_num)
    (gA ((.mul (.n (val% «verify_keccak» "s40#1")) (.n (val% «verify_keccak» "lane_tree")) (.n (val% «verify_keccak» "s40#0")))) (by simp [vkFirstT]))
  have g485 : Good rd vkSt w σ (.load (.n (val% «verify_keccak» "s45#0")) (.n (val% «verify_keccak» "segment_tree")) 1) :=
    gA ((.load (.n (val% «verify_keccak» "s45#0")) (.n (val% «verify_keccak» "segment_tree")) 1)) (by simp [vkFirstT])
  have m486 := mulG (by norm_num) (by norm_num)
    (gA ((.mul (.n (val% «verify_keccak» "s45#1")) (.n (val% «verify_keccak» "s45#0")) (.n (val% «verify_keccak» "output@25")))) (by simp [vkFirstT]))
  have a487 : σ (.n (val% «verify_keccak» "s45#2")) = σ (.n (val% «verify_keccak» "x@1")) + σ (.n (val% «verify_keccak» "s45#1")) :=
    gA ((.add (.n (val% «verify_keccak» "s45#2")) (.n (val% «verify_keccak» "x@1")) (.n (val% «verify_keccak» "s45#1")))) (by simp [vkFirstT])
  have e202 : σ (.n (val% «verify_keccak» "s32#0")) = 1 := by rw [c202, word_one]
  have e381 : σ (.n (val% «verify_keccak» "s40#1")) = σ (.n (val% «verify_keccak» "lane_tree")) * gen ^ 30 := by rw [m381, c380, word_2p30]
  -- the trees
  have E1 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (eqtreeT (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "mu_tree")) 0 159 4) next kret :=
    fun hn ↦ eqtree_complete (by norm_num)
      (fun s hs ↦ hg s (mE1 s hs)) (not_mem_of_noneIn k1)
      (rs := chis.take 4) (by simp; omega)
      (fun t ht ↦ by
        have : (chis.take 4).getD t 0 = chis.getD t 0 := by
          simp [List.getD_eq_getElem?_getD, show t < 4 from ht]
        rw [this, zero_add]; exact hzv t ht)
      hT203 hn
  have E2 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (eqtreeT (.n (val% «verify_keccak» "r_lane")) (.n (val% «verify_keccak» "lane_tree")) 0 230 5) next kret :=
    fun hn ↦ eqtree_complete (by norm_num)
      (fun s hs ↦ hg s (mE2 s hs)) (not_mem_of_noneIn k2)
      (rs := rl) hrlL (fun t ht ↦ by rw [zero_add]; exact hrl t ht) hT274 hn
  have E3 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (eqtreeT (.n (val% «verify_keccak» "segment")) (.n (val% «verify_keccak» "segment_tree")) 0 338 1) next kret :=
    fun hn ↦ eqtree_complete (by norm_num)
      (fun s hs ↦ hg s (mE3 s hs)) (not_mem_of_noneIn k3)
      (rs := [r0]) rfl (fun t ht ↦ by obtain rfl : t = 0 := by omega
                                      simpa using hseg)
      (fun t h1 h2 i hi ↦ by
        obtain rfl : t = 1 := by omega
        simpa using hT382 i hi) hn
  -- the instance weights copied
  have e258 : ∀ i < 16, σ (.n ((val% «verify_keccak» "s36.u0.s0#0") + i)) = (eqKernel (chis.take 4)).getD i 0 := by
    intro i hi
    have g : Good rd vkSt w σ (.load (.n (213 + i)) (.n (val% «verify_keccak» "mu_tree")) (14 + i)) :=
      gA _ (mCW _ (by
        simp only [copyWordsT, List.mem_flatten, List.mem_map, List.mem_range]
        exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩))
    refine load_val g (not_mem_of_noneIn k4 _ (by simp only [List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩)) ?_
    have := hT203 4 (by norm_num) le_rfl i (by norm_num; omega)
    rw [List.take_take, min_self] at this
    simpa using this
  -- the output lanes' dot
  have PD : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ vkFirstPD next kret :=
    fun hn ↦ loads_complete k5 hσ (fun s hs ↦ hg s (mPD s hs))
      k7 k8 (fun q hq off h1 h2 ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · have := hT274 5 (by norm_num) le_rfl (off - 30) (by simp only at h1 h2 ⊢; norm_num; omega)
          simp only at h1 h2 ⊢
          rw [show 2 ^ 5 - 2 + (off - 30) = off by norm_num; omega] at this
          exact ⟨_, this⟩
        · exact ⟨_, hol off (by simp only at h2; omega)⟩) hn
  obtain ⟨hdot, -⟩ := pairsDotT_holds (C := C) (P := fun k ↦ (eqKernel rl).getD k 0)
    (Q := fun k ↦ outs.getD k 0) (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      have := hT274 5 (by norm_num) le_rfl k (by norm_num; omega)
      simp only [consecOffs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some] at hv
      rw [show rl.take 5 = rl by rw [← hrlL]; exact List.take_length] at this
      exact loadHolds_unique hv (by simpa using this))
    (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      simp only [consecOffs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some, zero_add] at hv
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact loadHolds_unique hv (hol k (by omega)))
    (by simp [consecOffs]) (PD (next := True) (kret := fun _ ↦ True) trivial)
  simp only [consecOffs, List.length_map, List.length_range, pairsDotV] at hdot
  have l485 : LoadHolds rd (σ (.n (val% «verify_keccak» "segment_tree"))) 1 ((eqKernel [r0]).getD 1 0) := hT382 1 (by norm_num)
  have e485 := load_val g485 (not_mem_of_noneIn k9 _ (by simp)) l485
  have e487 : σ (.n (val% «verify_keccak» "s45#2")) = σ (.n (val% «verify_keccak» "x@1")) + (eqKernel [r0]).getD 1 0 *
      ∑ k ∈ range 25, (eqKernel rl).getD k 0 * outs.getD k 0 := by
    rw [a487, m486, e485, hdot]
  refine ⟨e202, e381, e258, e487, fun {next kret} s1 s2 s6 s3 s0 hn ↦ ?_⟩
  rw [vkFirstT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨trivial, c202, s1, s2, trivial, E1 ?_⟩
  rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
    refine ⟨?_, s6 i hi⟩
    rw [e258 i hi]
    have := hT203 4 (by norm_num) le_rfl i (by norm_num; omega)
    rw [List.take_take, min_self] at this
    simpa using this
  refine ⟨trivial, E2 ?_⟩
  refine ⟨c380, m381, s3, trivial, E3 (PD ?_)⟩
  exact ⟨by rw [e485]; exact l485, m486, a487, s0, hn⟩

end
end LeanVM.Guest.B1.VerifySub
