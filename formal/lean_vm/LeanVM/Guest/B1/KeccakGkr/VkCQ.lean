/-
  LeanVM.Guest.B1.KeccakGkr.VkCQ

  `verify_keccak`'s claim records, its calls' returns and its steps, on its layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCL
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.VkCM
public import LeanVM.Guest.B1.KeccakGkr.VkCC
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The claim records, on the layout

`claims_slice`: record `k + 1` sits in the claim records, as layer `k` wrote it; `CL_mem`: on a memory
holding the layout, claim `s`'s record and buffers (`CL`) are in memory: the first in the table point
and `verify_keccak`'s buffers, the later ones in its claim records and the previous layer's buffers.
`rec_claim`: a later claim's record, as `keccak_layer` reads it (`ClaimRec`).

# The calls' returns

`step_rets`: layer `s`'s returns are its honest ones (`w_layer`), the plain rounds' likewise.

# The steps

`steps_on`: the twenty-four steps hold on the layout, the claims' pointers and `ι` terms the honest
ones (`vkSteps_complete`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The later steps' calls, one a step. -/
theorem stepsLCalls_eq : ∀ (k s : ℕ), 1 ≤ s →
    stepsLCalls k s (vkStepB s) = (List.range k).map fun j ↦ stepLCall (s + j) (vkStepB (s + j))
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | k + 1, s + 1, _ => by
    rw [stepsLCalls, List.range_succ_eq_map, List.map_cons, Nat.add_zero]
    congr 1
    have := stepsLCalls_eq k (s + 2) (by omega)
    rw [show stepLEnd (s + 1) (vkStepB (s + 1)) = vkStepB (s + 2) from rfl, this, List.map_map]
    exact List.map_congr_left fun j _ ↦ by
      simp only [Function.comp_apply]; rw [show s + 1 + (j + 1) = s + 2 + j by omega]

/-- Layer `s`'s call. -/
def layerCall (s : ℕ) : Option V × FnId × List V × List V :=
  if s = 0 then step0Call (vkStepB 0) else stepLCall s (vkStepB s)

theorem layerCall_mem {s : ℕ} (hs : s < 24) : layerCall s ∈ vkCalls := by
  unfold layerCall vkCalls
  split_ifs with h0
  · subst h0; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [show val% «verify_keccak» "claim_flips@1" = vkStepB 1 from rfl, stepsLCalls_eq 23 1 le_rfl]
    exact List.mem_map.mpr ⟨s - 1, List.mem_range.mpr (by omega), by rw [show 1 + (s - 1) = s by omega]⟩

/-- Layer `s`'s returned values. -/
theorem layerCall_rets {s : ℕ} (hs : s < 24) :
    (layerCall s).2.2.2 = (List.range 6).map fun j ↦ V.n (vkRetB s + j) := by
  unfold layerCall
  split_ifs with h0
  · subst h0
    simp only [step0Call, ← vkRet_ker.2.2.1]
  · simp only [stepLCall, ← vkRetB_succ (by omega) hs]

/-- The plain rounds' and the last layer's returned values, by name. -/
theorem vk_names : vkRetB 23 = val% «verify_keccak» "fs0@25" := by decide +kernel

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {ls : ℕ → ℕ}

/-- **The calls' returns are the oracle's.** -/
theorem calls_good (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    ∀ x ∈ vkCalls, ∀ v ∈ x.2.2.2, σ v = D.w B curE v.idx := by
  have hg : ∀ s ∈ vkPre, pinB s = false → GoodS rd vkSt (D.w B curE) σ s := fun s hs hp ↦ by
    subst hσd; exact (val_good h).2.1 s (by rw [vkT_pre]; exact List.mem_append_left _ hs) hp
  rw [← vkPre_kernel.2.2.2.2]
  exact rets_good hg

/-- **Layer `s`'s returns are its honest ones.** -/
theorem step_rets (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) {s : ℕ}
    (hs : s < 24) {j : ℕ} (hj : j < 6) :
    σ (.n (vkRetB s + j)) = ((D.layer s).rets (ptr (curE + D.lcur s))).getD j 0 := by
  have hv : V.n (vkRetB s + j) ∈ (layerCall s).2.2.2 := by
    rw [layerCall_rets hs]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rw [calls_good h hσd _ (layerCall_mem hs) _ hv]
  exact w_layer hs hj

theorem rets_length (s : ℕ) (cur : E) : ((D.layer s).rets cur).length = 6 := by
  simp [LayerData.rets, (sq_ok _).2, LayerData.beta, layerBeta]

theorem beta_cap_length (s : ℕ) : ((D.layer s).beta).2.cap.length = 5 := by
  simp only [LayerData.beta, layerBeta]; exact (sq_ok _).2

theorem rets_cap (h : D.Ok) {s : ℕ} (hs : s < 24) {cur : E} {j : ℕ} (hj : j < 5) :
    ((D.layer s).rets cur).getD j 0 = (D.chain (s + 1)).2.cap.getD j 0 := by
  rw [D.layer_succ h hs, LayerData.rets,
    List.getD_append _ _ _ _ (by rw [beta_cap_length]; exact hj)]

theorem rets_cur (h : D.Ok) {s : ℕ} (hs : s < 24) :
    ((D.layer s).rets (ptr (curE + D.lcur s))).getD 5 0 = ptr (curE + D.lcur (s + 1)) := by
  have hc := beta_cap_length (D := D) s
  rw [LayerData.rets, List.getD_append_right _ _ _ _ (by rw [hc]), hc, ptr_mul_gen, D.layer_y h hs.le]
  simp only [Nat.sub_self, List.getD_cons_zero, lcur, lw]
  congr 1
  ring

/-- The plain rounds' returns. -/
theorem plain4_rets (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) {j : ℕ}
    (hj : j < 7) : σ (.n (val% «verify_keccak» "fs0@26" + j)) = (D.iRets curE).getD j 0 := by
  have hv : V.n (val% «verify_keccak» "fs0@26" + j) ∈ plain4Call.2.2.2 := by
    simp only [plain4Call]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rw [calls_good h hσd _ (by simp [vkCalls]) _ hv]
  exact w_i hj

theorem plain5_rets (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) {j : ℕ}
    (hj : j < 7) : σ (.n (val% «verify_keccak» "fs0@27" + j)) = (D.sRets curE).getD j 0 := by
  have hv : V.n (val% «verify_keccak» "fs0@27" + j) ∈ plain5Call.2.2.2 := by
    simp only [plain5Call]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rw [calls_good h hσd _ (by simp [vkCalls]) _ hv]
  exact w_s hj

/-! ## The claim records -/

/-- Claim `k + 1`'s record, in the claim records. -/
theorem claims_slice (h : D.Ok) {k : ℕ} (hk : k < 24)
    (hc : ReadsAt rd (ptr (B + 6)) (D.claims B chiE ls)) :
    ReadsAt rd (ptr (B + 6 + 22 * (k + 1))) (D.outWs ls k) := by
  rw [claims, flatMap_range_split _ hk] at hc
  have := readsAt_mid (A := D.cw0 B chiE ++ (List.range k).flatMap (D.outWs ls))
    (by simpa only [List.append_assoc] using hc)
  rw [ptr_mul_gen, List.length_append, cw0_length h,
    flatMap_range_length _ (fun j _ ↦ outWs_length j)] at this
  rwa [show B + 6 + (22 + k * 22) = B + 6 + 22 * (k + 1) by ring] at this

/-- The first claim's point, in the table point's buffer. -/
theorem c0_point_reads (h : D.Ok) (hc : ReadsAt rd (ptr chiE) D.chis) :
    ReadsAt rd (ptr (chiE + 4)) D.c0.point := by
  have hτ := h.τ_ge
  have hl := inst_length h
  have h1 : ReadsAt rd (ptr chiE) D.inst := by
    rw [← List.take_append_drop D.τ D.chis] at hc
    exact (readsAt_append.1 hc).1
  rw [← List.take_append_drop 4 D.inst] at h1
  have := (readsAt_append.1 h1).2
  rwa [List.length_take, show min 4 D.inst.length = 4 by omega, ptr_mul_gen, ← c0_point_eq] at this

/-- The first claim's word table, the word tree's last level. -/
theorem lanes_first (hw : ReadsAt rd (ptr (B + 586)) (eqLevels D.wp 6)) :
    ReadsAt rd (ptr (B + 648)) ((eqKernel D.wp).take 34) := by
  rw [eqLevels_succ] at hw
  have := (readsAt_append.1 hw).2
  rw [ptr_mul_gen, eqLevels_length (by rw [wp_length]; norm_num),
    show D.wp.take (5 + 1) = D.wp from List.take_of_length_le (by rw [wp_length])] at this
  rw [← List.take_append_drop 34 (eqKernel D.wp)] at this
  exact (readsAt_append.1 this).1

/-- **Claim `s`'s record and buffers, in memory.** -/
theorem CL_mem (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {s : ℕ} (hs : s ≤ 24) :
    MemL rd ((D.CL B chiE ls s).L (firstOf s) (D.layer s).c) := by
  obtain ⟨-, mC, -, mW, -⟩ := own_mem hm.own
  rcases s with _ | k
  · intro q hq
    simp only [CL, ClaimLay.L, firstOf, ↓reduceIte, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (readsAt_append.1 (by rw [claims] at mC; exact mC)).1
    · exact c0_point_reads h (memL_entry hm.lin (by simp [lin]))
    · exact lanes_first mW
  · have hk : k < 24 := by omega
    have hL := hm.lay k hk
    rw [layerBufs_eq] at hL
    have hc : (D.layer (k + 1)).c = (D.layer k).next := by
      show (D.chain (k + 1)).1 = _
      rw [D.layer_succ h hk]
    intro q hq
    simp only [CL, ClaimLay.L, show firstOf (k + 1) = 0 from rfl, show (0 : ℕ) ≠ 1 by decide,
      ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | rfl | rfl
    · exact claims_slice h hk mC
    · rw [hc, show (D.layer k).next.point = (D.layer k).chs from rfl]
      exact hL _ (by simp)
    · exact hL _ (by simp)
    · exact hL _ (by simp)
    · have hw := (D.CL_ok h B chiE ls (s := k + 1) (by omega)).2.2.2.2.2.2.2.2
      simp only [show firstOf (k + 1) = 0 from rfl, zero_ne_one, ↓reduceIte] at hw
      rw [hw.2.2.2.2]
      exact hL _ (by simp [CL])

/-- Word `k` of claim `s`'s record, through the claim records' pointer. -/
theorem rec_word (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {p : E}
    (h201 : p = ptr (B + 6)) {s : ℕ} (hs : s ≤ 24) {k : ℕ} (hk : k < 22) :
    LoadHolds rd p (22 * s + k) ((D.CL B chiE ls s).cw.getD k 0) := by
  have hcw := memL_entry (CL_mem h hm hs) (b := (D.CL B chiE ls s).bclaim) (ws := (D.CL B chiE ls s).cw)
    (by simp [ClaimLay.L])
  have hbc : (D.CL B chiE ls s).bclaim = B + 6 + 22 * s := by cases s <;> rfl
  rw [hbc, ← ptr_mul_gen, ← h201] at hcw
  have := ClaimLay.getD_load hcw (k := k) (by rw [(D.CL_ok h B chiE ls hs).1]; exact hk)
  exact (loadHolds_mul_gen_pow rd _ _ _ _).1 this

/-- **A later claim's record, as `keccak_layer` reads it.** -/
theorem rec_claim (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {p : E}
    (h201 : p = ptr (B + 6)) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ 24) :
    ClaimRec rd false (p * gen ^ (22 * s)) (D.layer s).c (D.τ - 4) := by
  have hcr := ClaimLay.claimRec (D.CL_ok h B chiE ls hs) (CL_mem h hm hs)
  have hbc : (D.CL B chiE ls s).bclaim = B + 6 + 22 * s := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rfl
  have hf : firstOf s = 0 := by unfold firstOf; split <;> omega
  rw [hbc, ← ptr_mul_gen, ← h201, D.layer_y h hs, hf] at hcr
  simpa using hcr

/-- The first claim's position weights from its word table. -/
theorem c0_weights (h : D.Ok) (B chiE : ℕ) (ls : ℕ → ℕ) {z : ℕ} (hz : z < 64) :
    (D.layer 0).c.weights.getD z 0 = (eqKernel D.wp).getD 0 0 * eOfNat (2 ^ z) +
      (eqKernel D.wp).getD (25 + z / 16) 0 * eOfNat (2 ^ (z % 16)) := by
  have hw := (D.CL_ok h B chiE ls (s := 0) (by omega)).2.2.2.2.2.2.2.2
  simp only [firstOf, ↓reduceIte, CL] at hw
  rw [hw.2, firstWeights, List.getD_eq_getElem _ _ (by simp [keccakBits]; omega), List.getElem_map,
    List.getElem_range, Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz,
    ite_eq_left_of_eq_true _ _ (eq_true (show z < 16 * keccakPieces by simp [keccakPieces]; omega))]
  have ht : ∀ i < 34, ((eqKernel D.wp).take 34).getD i 0 = (eqKernel D.wp).getD i 0 := fun i hi ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  rw [ht 0 (by norm_num), ht _ (by omega)]

/-! ## The steps -/

/-- **The twenty-four steps, on the layout**: the claims' pointers the steps compute and their `ι`
terms. -/
theorem steps_on (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    σ (.n (iota0V (vkStepB 0) + 2)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ 22 ∧
      (∀ s, 1 ≤ s → s < 24 →
        σ (.n (iotaLV s (vkStepB s) + 2)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s) ∧
        σ (.n (iotaLV s (vkStepB s) + 4)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + 1))) ∧
      (∀ s < 24, σ (.n (vkIotaV s)) = keccakIota s (D.layer s).c) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkStepsT next kret := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, aC, aW, -, -, -⟩ := head_first h hm hσd
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hg : ∀ st ∈ vkStepsT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))
  obtain ⟨-, -, -, mW, -⟩ := own_mem hm.own
  have hL : ∀ k < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + k)
      ((eqKernel D.wp).getD k 0) := fun k hk ↦ by
    have := eqLevels_load (by rw [wp_length]) mW 6 (by norm_num) le_rfl k (by norm_num; omega)
    rw [aW]
    rwa [show D.wp.take 6 = D.wp from List.take_of_length_le (by rw [wp_length]),
      show (2 : ℕ) ^ 6 - 2 + k = 62 + k by norm_num] at this
  exact vkSteps_complete hσ hg hL (fun s ↦ (D.layer s).c) (fun z hz ↦ c0_weights h B chiE ls hz) fun s h1 hs ↦ rec_claim h hm aC h1 hs.le

end VkData

end
end LeanVM.Guest.B1.VerifySub
