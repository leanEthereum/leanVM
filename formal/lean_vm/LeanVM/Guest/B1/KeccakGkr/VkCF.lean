/-
  LeanVM.Guest.B1.KeccakGkr.VkCF

  `verify_keccak`'s final section, completely: the slot's lane weights, the shifts of the slices,
  `keccak_form`, the check, the copy of the last claim's point, the return.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkCDK
public import LeanVM.Guest.B1.KeccakGkr.KFormMath
import LeanVM.Guest.B1.KeccakGkr.LayerWeight0
import LeanVM.Guest.B1.KeccakGkr.FormT
import LeanVM.Guest.B1.KeccakGkr.EqFrame
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# The final section, completely

`vkFin_complete`: on `verify_keccak`'s evaluated valuation, the last claim's point, local point and
lanes through its record at `claims·g^530 .. 532`, the slot at `in_slot` and the slices in memory,
and `verifyKeccak`'s final check holding at them (`μ(low)·⟨keccakSlotWeights slot w, slices⟩`, the
last claim's weights `w` its lanes' and local point's), the section holds (the copy loop with any
relation) and returns the capacity copied and the cursor past the slices. The check is turned into
the guest's form by `vk_in_check` (`VkChecks.lean`) read backwards (`vk_dot_form`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

private theorem one_add_gen_pow_inK' (k : ℕ) : IsInK (1 + gen ^ k) :=
  isInK_add ((isInK_iff _).mpr ⟨1, ofK_one.symm⟩) ((isInK_iff _).mpr ⟨_, Value.gen_pow_eq_ofK k⟩)

/-- **The slot weights' dot product with the slices, in the guest's form**: `keccak_form` of the slot's
lane weights, the lanes and the slices' shifts. -/
theorem vk_dot_form {c : KeccakClaim} {lanes loc : List E} (hlocL : loc.length = keccakLocalBits)
    (hw : c.weights = laterWeights lanes (eqKernel (loc.take 6))) {slot : List E}
    (hs : slot.length = 5) {slices : List E} (hsl : slices.length = 64) :
    dot (keccakSlotWeights slot c.weights) slices = formVal (fun l ↦ eqAt slot l) (kLane lanes)
      (fun r ↦ ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + r) % 64)) := by
  have h := vk_in_check (μ := 1) (v := 1 * formVal (fun l ↦ eqAt slot l) (kLane lanes)
      (fun r ↦ ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + r) % 64)))
    hlocL hw hs hsl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl
  simpa using h

/-- **The final section, completely.** -/
theorem vkFin_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ vkFinT, GoodS rd vkSt w σ st)
    {τ : ℕ} (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4)) {pp lc lp : E}
    {c : KeccakClaim} {loc lanes slot slices : List E}
    (hpp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 530 pp)
    (hlc : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 532 lc) (hloc : ReadsAt rd lc loc)
    (hlocL : loc.length = keccakLocalBits)
    (hlp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 531 lp) (hlanes : ReadsAt rd lp lanes)
    (hlen : lanes.length = 25) (hw : c.weights = laterWeights lanes (eqKernel (loc.take 6)))
    (hslot : ReadsAt rd (σ (.n (val% «verify_keccak» "in_slot"))) slot) (hslotL : slot.length = 5)
    (hsl : ReadsAt rd (σ (.n (val% «verify_keccak» "slices"))) slices) (hslL : slices.length = 64)
    (hchk : σ (.n (val% «verify_keccak» "mu_at_low@16")) * dot (keccakSlotWeights slot c.weights) slices =
      σ (.n (val% «verify_keccak» "in_value"))) :
    σ (.n (val% «verify_keccak» "last_point")) = pp ∧
      σ (.n (val% «verify_keccak» "s58#1")) = 1 + σ (.n (val% «verify_keccak» "pack_g")) ∧
      σ (.n (val% «verify_keccak» "s58#2")) = 1 ∧
      σ (.n (val% «verify_keccak» "s58#4")) = σ (.n (val% «verify_keccak» "in_point")) * gen ^ 4 ∧
      ∀ {kret : List E → Prop}, kret ((cap5 (val% «verify_keccak» "nxt[8]@22")).map σ ++
          [σ (.n (val% «verify_keccak» "cursor@27")) * gen ^ 64]) →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinT False kret := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := vk_kerFin
  have mEF : ∀ st ∈ vkFinEF, st ∈ vkFinT := fun st h ↦ by
    simp only [vkFinT, List.mem_append, h, true_or]
  have mFT : ∀ st ∈ vkFinFT, st ∈ vkFinT := fun st h ↦ by
    simp only [vkFinT, List.mem_append, h, true_or, or_true]
  have mFA : ∀ st ∈ vkFinFA, st ∈ vkFinT := fun st h ↦ by
    simp only [vkFinT, List.mem_append, h, true_or, or_true]
  have mLD : ∀ z < 64, Stmt.atom (.load (.n (vkLevel z)) (.n (val% «verify_keccak» "slices")) z) ∈ vkFinT :=
    fun z hz ↦ by
      have h : Stmt.atom (.load (.n (vkLevel z)) (.n (val% «verify_keccak» "slices")) z) ∈
          (List.range 64).map (fun z ↦ Stmt.atom (.load (.n (vkLevel z)) (.n (val% «verify_keccak» "slices")) z)) :=
        List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩
      simp only [vkFinT, List.mem_append, h, true_or, or_true]
  have mCP : ∀ st ∈ (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n ((val% «verify_keccak» "s59#0") + j))
      (.n ((val% «verify_keccak» "nxt[8]@22") + j)))), st ∈ vkFinT := fun st h ↦ by
    simp only [vkFinT, List.mem_append, h, true_or, or_true]
  have gA : ∀ a, Stmt.atom a ∈ vkFinT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  -- the record's pointers
  have elp' : σ (.n (val% «verify_keccak» "last_point")) = pp :=
    load_val (gA (.load (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "claims")) 530)
      (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp [vkFinLoads])) hpp
  have elc : σ (.n (val% «verify_keccak» "last_local")) = lc :=
    load_val (gA (.load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 532)
      (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp [vkFinLoads])) hlc
  have elp : σ (.n (val% «verify_keccak» "last_lanes")) = lp :=
    load_val (gA (.load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 531)
      (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp [vkFinLoads])) hlp
  -- the slot's lane weights
  have EF : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinEF next kret :=
    fun hn ↦ loads_complete k2 hσ (fun st h ↦ hg st (mEF st h)) k3 k4 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h2 ⊢
      exact ⟨_, hslot off (by omega)⟩) hn
  obtain ⟨⟨rs, hrsL, hrsR, hent⟩, -⟩ := eqfT_holds (C := fun _ _ _ ↦ True) (n := 5) (count := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (EF (next := True) (kret := fun _ ↦ True) trivial)
  have hrs : rs = slot := by
    apply List.ext_getElem (by rw [hrsL, hslotL])
    intro k h1 h2
    exact loadHolds_unique (by simpa using hrsR k h1) (hslot k h2)
  -- the slices read
  have eLD : ∀ z < 64, σ (.n (vkLevel z)) = slices.getD z 0 := fun z hz ↦
    load_val (gA _ (mLD z hz))
      (not_mem_of_noneIn k1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩)))
      (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hsl z (by omega))
  -- the shifts
  have FT : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinFT next kret :=
    fun hn ↦ loads_complete k5 hσ (fun st h ↦ hg st (mFT st h)) k6 k7 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h2 ⊢
      rw [elc]; exact ⟨_, hloc off (by simp [keccakLocalBits] at hlocL; omega)⟩) hn
  obtain ⟨hsh, -⟩ := foldT_holds (C := fun _ _ _ ↦ True) (A := loc.take 6) (S := fun z ↦ slices.getD z 0)
    (by simp [hlocL, keccakLocalBits]) (fun t ht v hv ↦ by
      rw [elc] at hv
      rw [List.getD_eq_getElem _ _ (by simp [hlocL, keccakLocalBits]; omega), List.getElem_take]
      exact loadHolds_unique hv (hloc t (by simp [keccakLocalBits] at hlocL; omega)))
    eLD (FT (next := True) (kret := fun _ ↦ True) trivial)
  -- `keccak_form`
  have FA : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinFA next kret :=
    fun hn ↦ loads_complete k8 hσ (fun st h ↦ hg st (mFA st h)) k9 k10 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h2 ⊢
      rw [elp]; exact ⟨_, hlanes off (by omega)⟩) hn
  obtain ⟨hform, -⟩ := formAll_holds (C := fun _ _ _ ↦ True) (by rw [elp]; exact hlanes) hlen
    (FA (next := True) (kret := fun _ ↦ True) trivial)
  have hform' : σ (.n (val% «verify_keccak» "total@30")) = formVal (fun l ↦ eqAt slot l) (kLane lanes)
      (fun r ↦ ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + r) % 64)) := by
    rw [← k11]
    refine hform.trans (formVal_congr (fun l hl ↦ ?_) (fun l hl ↦ ⟨hsh _ (rho_used l hl).1, hsh _ (rho_used l hl).2⟩))
    rw [← hrs]; exact hent l hl
  -- the check, the copy loop, the return
  have m55 := good_mul ⟨idx_lt (by norm_num), idx_lt (by norm_num)⟩
    (gA (.mul (.n (val% «verify_keccak» "s55#1")) (.n (val% «verify_keccak» "mu_at_low@16"))
      (.n (val% «verify_keccak» "total@30"))) (by rw [← k11]; simp [vkFinT]))
  have e55 : σ (.n (val% «verify_keccak» "s55#1")) = σ (.n (val% «verify_keccak» "in_value")) := by
    rw [m55, hform', ← vk_dot_form hlocL hw hslotL hslL, hchk]
  have c0 : σ (.n (val% «verify_keccak» "s58#0")) = word 1 0 :=
    gA (.const (.n (val% «verify_keccak» "s58#0")) (word 1 0)) (by simp [vkFinT])
  have a1 : σ (.n (val% «verify_keccak» "s58#1")) = σ (.n (val% «verify_keccak» "s58#0")) +
      σ (.n (val% «verify_keccak» "pack_g")) :=
    gA (.add (.n (val% «verify_keccak» "s58#1")) (.n (val% «verify_keccak» "s58#0")) (.n (val% «verify_keccak» "pack_g")))
      (by simp [vkFinT])
  have c2 : σ (.n (val% «verify_keccak» "s58#2")) = word 1 0 :=
    gA (.const (.n (val% «verify_keccak» "s58#2")) (word 1 0)) (by simp [vkFinT])
  have c3 : σ (.n (val% «verify_keccak» "s58#3")) = word 16 0 :=
    gA (.const (.n (val% «verify_keccak» "s58#3")) (word 16 0)) (by simp [vkFinT])
  have m4 := good_mul ⟨idx_lt (by norm_num), idx_lt (by norm_num)⟩
    (gA (.mul (.n (val% «verify_keccak» "s58#4")) (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "s58#3")))
      (by simp [vkFinT]))
  have ecp : ∀ j < 5, σ (.n ((val% «verify_keccak» "s59#0") + j)) = σ (.n ((val% «verify_keccak» "nxt[8]@22") + j)) :=
    fun j hj ↦ hg _ (mCP _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have c5 : σ (.n (val% «verify_keccak» "s59#0" + 5)) = word 27 0 :=
    gA (.const (.n (val% «verify_keccak» "s59#0" + 5)) (word 27 0)) (by simp [vkFinT])
  have m6 := good_mul ⟨idx_lt (by norm_num), idx_lt (by norm_num)⟩
    (gA (.mul (.n (val% «verify_keccak» "s59#0" + 6)) (.n (val% «verify_keccak» "cursor@27"))
      (.n (val% «verify_keccak» "s59#0" + 5))) (by simp [vkFinT]))
  have e7 : σ (.n (val% «verify_keccak» "s59#0[5]")) = σ (.n (val% «verify_keccak» "s59#0" + 6)) :=
    gA (.copy (.n (val% «verify_keccak» "s59#0[5]")) (.n (val% «verify_keccak» "s59#0" + 6))) (by simp [vkFinT])
  have e1 : σ (.n (val% «verify_keccak» "s58#1")) = 1 + σ (.n (val% «verify_keccak» "pack_g")) := by
    rw [a1, c0, word_one]
  refine ⟨elp', e1, by rw [c2, word_one], by rw [m4, c3, word_16], fun {kret} hk ↦ ?_⟩
  rw [vkFinT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine EF ⟨by rw [elc]; exact hlc, ?_⟩
  rw [holdsList_map_atoms]
  refine ⟨fun z hz ↦ ?_, FT ⟨by rw [elp]; exact hlp, FA ?_⟩⟩
  · show LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z (σ (.n (vkLevel z)))
    rw [eLD z hz, List.getD_eq_getElem _ _ (by omega)]; exact hsl z (by omega)
  rw [k11]
  refine ⟨m55, by rw [e55]; exact Value.e_add_self _, by rw [elp']; exact hpp, c0, a1, c2, c3, m4,
    by rw [e1, h17]; exact one_add_gen_pow_inK' _, fun _ ↦ trivial, ?_⟩
  rw [holdsList_map_atoms]
  refine ⟨fun j hj ↦ ecp j hj, ?_⟩
  simp only [List.map_cons, List.map_nil]
  refine ⟨c5, m6, e7, ?_⟩
  convert hk using 1
  have h0 := ecp 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [cap5, List.map_cons, List.map_nil, List.cons_append, List.nil_append, h0, ecp 1 (by omega),
    ecp 2 (by omega), ecp 3 (by omega), ecp 4 (by omega), e7, m6, c5, word_g64]

end
end LeanVM.Guest.B1.VerifySub
