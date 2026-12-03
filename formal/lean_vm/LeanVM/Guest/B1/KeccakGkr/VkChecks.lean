/-
  LeanVM.Guest.B1.KeccakGkr.VkChecks

  `verifyKeccak`'s two opening checks from the guest's.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkIn
public import LeanVM.Guest.B1.KeccakGkr.FoldT
public import LeanVM.Guest.B1.KeccakGkr.LayerWeight0
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
`verify_keccak`'s inputs' check, the copy of their pack coordinates, the return
 .
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {rd : Reader} {σ : Val}

set_option maxRecDepth 100000 in
theorem word_g64 : word 27 0 = gen ^ 64 := by
  rw [word_eOfNat, gen_pow_eq_ofK, ← gpowK_eq (by unfold u128Bound; omega)]
  show ofK (K.ofBits 27) = ofK (gpowK 64)
  congr 1

/-- **The inputs' check and the return**. -/
theorem vkFinT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4))
    {c : KeccakClaim} (hc : ClaimRec rd ((0 : ℕ) = 1) (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * 12)) c (τ - 3))
    {slotI : List E} (hsl : slotI.length = 6) (hslR : ReadsAt rd (σ (.n (val% «verify_keccak» "in_slot"))) slotI)
    {S : ℕ → E} (hS : ∀ z < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z (S z))
    (h1251 : σ (.n (val% «verify_keccak» "fs0@15~11")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkFinT next kret) :
    ∃ (lanes loc : List E), lanes.length = 25 ∧ loc.length = 11 ∧
      c.weights = laterWeights lanes (eqKernel (loc.take 6)) ∧
      σ (.n (val% «verify_keccak» "mu_at_low@16")) * formVal (fun l ↦ σ (.n (slotLaneV 1742 2 l))) (kLane lanes)
        (fun r ↦ σ (.n (vkSh r))) = σ (.n (val% «verify_keccak» "in_value")) ∧
      (∀ lane < 25, σ (.n (slotLaneV 1742 2 lane)) = ∑ m ∈ range 2,
        eqAt [c.point.getD (τ - 4) 0] m * eqAt slotI (25 * (0 + m) + lane)) ∧
      (∀ r ∈ shiftUsed, σ (.n (vkSh r)) = ∑ z ∈ range 64, S z * eqAt (loc.take 6) ((z + r) % 64)) ∧
      (∀ j < τ - 4, ∃ (pp v : E), LoadHolds rd (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * 12)) 2 pp ∧
        LoadHolds rd pp j v ∧ LoadHolds rd (σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 43) j v) ∧
      kret [σ (.n (val% «verify_keccak» "nxt[8]@22")), σ (.n (val% «verify_keccak» "nxt[9]@22")), σ (.n (val% «verify_keccak» "nxt[10]@22")), σ (.n (val% «verify_keccak» "nxt[11]@22")), σ (.n (val% «verify_keccak» "nxt[12]@22")),
        σ (.n (val% «verify_keccak» "cursor@16")) * gen ^ 64, σ (.n (val% «verify_keccak» "x@2"))] := by
  obtain ⟨-, hptL, -, -, -, ⟨pp, hpp, hpt⟩, lp, lanes, hlp, hlen, hlanes, hrest⟩ := hc
  simp only [show ((0 : ℕ) = 1) = False by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte] at hrest
  obtain ⟨lc, sl, loc, hlc, hlocL, hloc, -, -, hw⟩ := hrest
  rw [vkFinT] at h
  generalize hSLT : slotLanesT 1325 1741 1742 0 2 = SLT at h
  generalize hLD : (List.range 64).map (fun z ↦ Stmt.atom (.load (.n ((val% «verify_keccak» "level[0]") + z)) (.n (val% «verify_keccak» "slices")) z)) = LD at h
  generalize hFT : foldT (fun j ↦ 1976 + j) 2040 (.n (val% «verify_keccak» "last_local")) = FT at h
  generalize hFA : formAll (.n (val% «verify_keccak» "last_lanes")) vkSh (slotLaneV 1742 2) 3139 = FA at h
  generalize hCP : (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n ((val% «verify_keccak» "s82#0") + j)) (.n ((val% «verify_keccak» "nxt[8]@22") + j)))) = CP at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at h
  obtain ⟨l4977, e4978, h⟩ := h
  have epp : σ (.n (val% «verify_keccak» "last_point")) = pp := loadHolds_unique l4977 (by
    have := (loadHolds_mul_gen_pow rd _ _ _ _).1 hpp; simpa using this)
  -- the slot's lane weights
  rw [← hSLT] at h
  obtain ⟨rs, hrsL, hrs, r, hr, hlw, h⟩ := slotLanesT_holds (Or.inr rfl) (by norm_num) h
  have hrs' : rs = slotI := by
    apply List.ext_getElem (by rw [hrsL, hsl])
    intro k h1 h2
    exact loadHolds_unique (hrs k h1) (hslR k h2)
  have hr' : r = c.point.getD (τ - 4) 0 := by
    rw [e4978, epp, h17, loadHolds_mul_gen_pow] at hr
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique hr (by simpa using hpt (τ - 4) (by omega))
  -- the shifts of the slices
  obtain ⟨l5212, h⟩ := h
  have elc : σ (.n (val% «verify_keccak» "last_local")) = lc := loadHolds_unique l5212 (by
    have := (loadHolds_mul_gen_pow rd _ _ _ _).1 hlc; simpa using this)
  rw [← hLD, holdsList_map_atoms] at h
  obtain ⟨hld, h⟩ := h
  simp only [Atom.Holds] at hld
  rw [← hFT] at h
  obtain ⟨hsh, h⟩ := foldT_holds (A := loc.take 6) (S := S) (by simp [hlocL, keccakLocalBits])
    (fun t ht v hv ↦ by
      rw [elc] at hv
      rw [List.getD_eq_getElem _ _ (by simp [hlocL, keccakLocalBits]; omega), List.getElem_take]
      exact loadHolds_unique hv (hloc t (by simp [keccakLocalBits] at hlocL; omega)))
    (fun j hj ↦ loadHolds_unique (hld j hj) (hS j hj)) h
  -- keccak_form
  obtain ⟨l6363, h⟩ := h
  have elp : σ (.n (val% «verify_keccak» "last_lanes")) = lp := loadHolds_unique l6363 (by
    have := (loadHolds_mul_gen_pow rd _ _ _ _).1 hlp; simpa using this)
  rw [← elp] at hlanes
  rw [← hFA] at h
  obtain ⟨hform, h⟩ := formAll_holds hlanes hlen h
  obtain ⟨e6578, heq, c79, e80, c81, c82, e83, -, hcall13, h⟩ := h
  rw [← hCP, holdsList_map_atoms] at h
  obtain ⟨hcp, c89, e90, e91, e92, hret⟩ := h
  simp only [Atom.Holds] at hcp
  refine ⟨lanes, loc, hlen, by simpa [keccakLocalBits] using hlocL, hw, ?_, fun lane hl ↦ ?_,
    fun r hr ↦ hsh r hr, fun j hj ↦ ?_, ?_⟩
  · rw [← eq_of_add_eq_zero' heq, e6578, hform]
  · rw [hlw lane hl, hrs', hr']
  · have hne : 1 + σ (.n (val% «verify_keccak» "pack_g")) ≠ 0 := by
      rw [h17]; exact gen_pow_ne_one (by omega) (by unfold ordG; omega)
    have hcall := hcall13 (by rw [e80, c79, word_one]; exact hne)
    simp only [c81, e83, c82, word_one, word_16, epp, h1251, mul_assoc, ← pow_add] at hcall
    obtain ⟨v, h1, h2⟩ := copyLoop_sound find_copyLoop13 copyLoop_body13 rfl h17
      (by unfold ordG; omega) hcall j hj
    exact ⟨pp, v, hpp, h1, h2⟩
  · convert hret using 1
    simp only [e92, e91, e90, c89, word_g64]
    rw [hcp 0 (by omega), hcp 1 (by omega), hcp 2 (by omega), hcp 3 (by omega), hcp 4 (by omega)]

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

theorem vkFirst_weights (inst outs : List E) (comm : E) (seg rl : List E) {z : ℕ} (hz : z < 1600) :
    (vkFirst inst outs comm seg rl).weights.getD z 0 =
      (eqKernel rl).getD (z / 64) 0 * eOfNat (2 ^ (z % 64)) := by
  rw [vkFirst, List.getD_eq_getElem _ _ (by simp [keccakBits]; omega), List.getElem_map,
    List.getElem_range]

theorem point_drop (p : List E) {τ : ℕ} (hτ : 4 ≤ τ) (hp : p.length = τ - 3) :
    p.drop (τ - 4) = [p.getD (τ - 4) 0] := by
  rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem _ _ (by omega)]
  simp [show τ - 4 + 1 = p.length by omega]

theorem eqKernel_one (r : E) {m : ℕ} (hm : m < 2) : (eqKernel [r]).getD m 0 = eqAt [r] m := by
  rw [eqKernel_getD]; simp [hm]

/-- **The committed outputs' check**: the guest's lanes sum times the word. -/
theorem vk_out_check {τ : ℕ} (inst outs : List E) (comm : E) (r0 : E) (rl : List E)
    (hinst : (inst.drop 4).length = τ - 4) {slotO : List E} (hs : slotO.length = 6) {word v : E}
    (h : (∑ lane ∈ range 25, (∑ m ∈ range 1, eqAt [r0] m * eqAt slotO (25 * (1 + m) + lane)) *
      (eqKernel rl).getD lane 0) * word = v) :
    ((foldAll slotO (keccakSlotWeights τ (vkFirst inst outs comm [r0] rl) 1 1)).headD []).headD 0 *
      word = v := by
  rw [List.headD_eq_getD, openWeights_getD τ _ (Or.inl ⟨rfl, rfl⟩) slotO hs (by norm_num)]
  rw [← h]
  refine congrArg (· * word) (Finset.sum_congr rfl fun lane hl ↦ ?_)
  have hl' := Finset.mem_range.1 hl
  have hpd : (vkFirst inst outs comm [r0] rl).point.drop (τ - 4) = [r0] := by
    simp only [vkFirst, List.drop_append_of_le_length (by omega : τ - 4 ≤ (inst.drop 4).length),
      List.drop_eq_nil_of_le (by omega : (inst.drop 4).length ≤ τ - 4), List.nil_append]
  rw [hpd, vkFirst_weights _ _ _ _ _ (by omega), show (64 * lane + 0) / 64 = lane by omega,
    show (64 * lane + 0) % 64 = 0 by omega, pow_zero, Value.eOfNat_one, mul_one]
  refine congrArg (· * _) (Finset.sum_congr rfl fun m hm ↦ ?_)
  rw [eqKernel_one r0 (by have := Finset.mem_range.1 hm; omega)]

/-- **The inputs' check**: the guest's `μ(low)·keccak_form(...)`. -/
theorem vk_in_check {τ : ℕ} (hτ : 4 ≤ τ) {c : KeccakClaim} (hpt : c.point.length = τ - 3)
    {lanes loc : List E} (hlocL : loc.length = 11)
    (hw : c.weights = laterWeights lanes (eqKernel (loc.take 6))) {slotI : List E}
    (hs : slotI.length = 6) {slices : List E} (hsl : slices.length = 64) {F Sh : ℕ → E}
    (hF : ∀ lane < 25, F lane = ∑ m ∈ range 2,
      eqAt [c.point.getD (τ - 4) 0] m * eqAt slotI (25 * (0 + m) + lane))
    (hSh : ∀ r ∈ shiftUsed, Sh r = ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + r) % 64))
    {μ v : E} (h : μ * formVal F (kLane lanes) Sh = v) :
    μ * dot ((foldAll slotI (keccakSlotWeights τ c 0 2)).headD []) slices = v := by
  rw [← h]
  refine congrArg (μ * ·) ?_
  obtain ⟨-, hWl, -⟩ := foldAll_eq slotI (keccakSlotWeights τ c 0 2)
    (by rw [slotWeights_length _ _ _ _ (by norm_num), hs]; rfl)
    (fun o ho ↦ slotWeights_row_length _ _ _ _ (by norm_num)
      (by rwa [slotWeights_length _ _ _ _ (by norm_num)] at ho))
  have h6 : (loc.take 6).length = 6 := by simp [hlocL]
  rw [dot_eq _ _ (by rw [hWl, hsl]), hWl]
  rw [Finset.sum_congr rfl fun z hz ↦ by
    rw [openWeights_getD τ c (Or.inr ⟨rfl, rfl⟩) slotI hs (Finset.mem_range.1 hz)]]
  rw [Finset.sum_congr rfl fun z _ ↦ Finset.sum_mul (range 25) _ _, Finset.sum_comm]
  have hgen := later_dot_gen (loc.take 6) lanes h6
    (fun lane ↦ ∑ m ∈ range 2, (eqKernel (c.point.drop (τ - 4))).getD m 0 *
      eqAt slotI (25 * (0 + m) + lane)) (fun z ↦ slices.getD z 0)
  rw [← hw] at hgen
  rw [show ∑ y ∈ range 25, ∑ x ∈ range 64, (∑ m ∈ range 2, (eqKernel (c.point.drop (τ - 4))).getD m 0 *
      eqAt slotI (25 * (0 + m) + y)) * c.weights.getD (64 * y + x) 0 * slices.getD x 0 =
      ∑ l ∈ range 25, ∑ z ∈ range 64, (∑ m ∈ range 2, (eqKernel (c.point.drop (τ - 4))).getD m 0 *
      eqAt slotI (25 * (0 + m) + l)) * slices.getD z 0 * c.weights.getD (64 * l + z) 0 from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, hgen]
  refine formVal_congr (fun l hl ↦ ?_) (fun l hl ↦ ⟨?_, ?_⟩)
  · rw [hF l hl, point_drop c.point hτ hpt]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eqKernel_one _ (Finset.mem_range.1 hm)]
  · rw [hSh _ (rho_used l hl).1]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  · rw [hSh _ (rho_used l hl).2]
    exact Finset.sum_congr rfl fun z _ ↦ by ring

end
end LeanVM.Guest.B1.VerifySub
