/-
  LeanVM.Guest.B1.KeccakGkr.VkCE

  `verify_keccak`'s inputs' opening, completely: the slices, then the rest.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkCDK
import LeanVM.Guest.B1.KeccakGkr.VkCC
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The inputs' opening, completely

`slices_complete`: on `verify_keccak`'s evaluated valuation, the 64 slices at the cursor and at
`slices`, the reads are the slices, the sponge absorbing them ends with a full queue whose
permutation's capacity is the last one's, and the section holds.
-/

/-!
# The committed outputs' opening, completely

`vkOut_complete`: on `verify_keccak`'s evaluated valuation, the word at the cursor the slot's
rounds return, the slot point at `z_vals·g^τ`, the segment coordinate and the lane weights in
memory, and the guest's check holding, the opening holds (its rounds' call and the copy loop
with any relation); the slot's rounds return the oracle's words.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

theorem one_add_gen_pow_inK (k : ℕ) : IsInK (1 + gen ^ k) :=
  isInK_add ((isInK_iff _).mpr ⟨1, ofK_one.symm⟩) ((isInK_iff _).mpr ⟨_, gen_pow_eq_ofK k⟩)

/-- **The committed outputs' opening, completely.** -/
theorem vkOut_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ vkOutT, GoodS rd vkSt w σ st)
    {τ : ℕ} (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4)) {wd : E}
    (hword : LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@14"))) 0 wd) {slotO : List E}
    (hslot : ReadsAt rd (σ (.n (val% «verify_keccak» "z_vals")) * σ (.n (val% «verify_keccak» "tau_g"))) slotO) (hslotL : slotO.length = 6) {r0 : E}
    (hr0 : LoadHolds rd (σ (.n (val% «verify_keccak» "point")) * σ (.n (val% «verify_keccak» "pack_g"))) 0 r0) {L : ℕ → E}
    (hL : ∀ lane < 25, LoadHolds rd (σ (.n (val% «verify_keccak» "lane_tree"))) (30 + lane) (L lane))
    (hchk : (∑ lane ∈ range 25, (∑ m ∈ range 1, eqAt [r0] m * eqAt slotO (25 * (1 + m) + lane)) *
      L lane) * wd = σ (.n (val% «verify_keccak» "out_value"))) :
    σ (.n (val% «verify_keccak» "out_slot")) = σ (.n (val% «verify_keccak» "z_vals")) * σ (.n (val% «verify_keccak» "tau_g")) ∧ (∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@14") + j)) = w (919 + j)) ∧
      σ (.n (val% «verify_keccak» "x@2")) = wd ∧ (σ (.n (val% «verify_keccak» "word_rate[0]")), σ (.n (val% «verify_keccak» "word_rate[1]"))) = Keccak.scalarCells wd dsObserve ∧
      σ (.n (val% «verify_keccak» "s52#0")) = σ (.n (val% «verify_keccak» "point")) * σ (.n (val% «verify_keccak» "pack_g")) ∧
      σ (.n (val% «verify_keccak» "s57#1")) = 1 + σ (.n (val% «verify_keccak» "pack_g")) ∧ σ (.n (val% «verify_keccak» "s57#2")) = 1 ∧ σ (.n (val% «verify_keccak» "s57#4")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 4 ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkOutT next kret := by
  obtain ⟨k1, k2, k4, k5, k6, k8, k9⟩ := vk_ker.1
  have mFN : ∀ st ∈ fsNextT (.n (val% «verify_keccak» "cursor@14")) 0 (val% «verify_keccak» "x@2"), st ∈ vkOutT := fun st h ↦ by
    rw [vkOutT]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ h))))
  have mSL : ∀ st ∈ vkOutSL, st ∈ vkOutT := fun st h ↦ by
    rw [vkOutT]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have mDL : ∀ st ∈ vkOutDL, st ∈ vkOutT := fun st h ↦ by
    rw [vkOutT]; exact List.mem_append_left _ (List.mem_append_right _ h)
  have gA : ∀ a, Stmt.atom a ∈ vkOutT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  -- the atoms
  have m3691 := mulG (by norm_num) (by norm_num) (gA (.mul (.n (val% «verify_keccak» "out_slot")) (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "tau_g"))) (by simp [vkOutT]))
  have c3692 : σ (.n (val% «verify_keccak» "fs0@14~7")) = word 0 0 := gA (.const (.n (val% «verify_keccak» "fs0@14~7")) (word 0 0)) (by simp [vkOutT])
  have c3693 : σ (.n (val% «verify_keccak» "fs0@14~8")) = word 0 0 := gA (.const (.n (val% «verify_keccak» "fs0@14~8")) (word 0 0)) (by simp [vkOutT])
  have gcall := hg (.call fn_idx% «keccak_plain_rounds__L6_L0» [.n (val% «verify_keccak» "fs0@13"), .n (val% «verify_keccak» "fs1@13"), .n (val% «verify_keccak» "fs2@13"), .n (val% «verify_keccak» "fs3@13"), .n (val% «verify_keccak» "fs4@13"),
    .n (val% «verify_keccak» "fs0@14~7"), .n (val% «verify_keccak» "fs0@14~8"), .n (val% «verify_keccak» "cursor@13"), .n (val% «verify_keccak» "x@1"), .n (val% «verify_keccak» "out_slot"), .n (val% «verify_keccak» "tabs")] ((List.range 7).map fun j ↦ .n ((val% «verify_keccak» "fs0@14") + j)))
    (by simp [vkOutT])
  have e3694 : ∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@14") + j)) = w (919 + j) := fun j hj ↦
    gcall _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have m3711 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s52#0")) (.n (val% «verify_keccak» "point")) (.n (val% «verify_keccak» "pack_g"))) (by simp [vkOutT]))
  have m3969 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s55#0")) (.n (val% «verify_keccak» "lanes_sum@25")) (.n (val% «verify_keccak» "x@2"))) (by simp [vkOutT]))
  have c3970 : σ (.n (val% «verify_keccak» "s57#0")) = word 1 0 := gA (.const (.n (val% «verify_keccak» "s57#0")) (word 1 0)) (by simp [vkOutT])
  have a3971 : σ (.n (val% «verify_keccak» "s57#1")) = σ (.n (val% «verify_keccak» "s57#0")) + σ (.n (val% «verify_keccak» "pack_g")) :=
    gA (.add (.n (val% «verify_keccak» "s57#1")) (.n (val% «verify_keccak» "s57#0")) (.n (val% «verify_keccak» "pack_g"))) (by simp [vkOutT])
  have c3972 : σ (.n (val% «verify_keccak» "s57#2")) = word 1 0 := gA (.const (.n (val% «verify_keccak» "s57#2")) (word 1 0)) (by simp [vkOutT])
  have c3973 : σ (.n (val% «verify_keccak» "s57#3")) = word 16 0 := gA (.const (.n (val% «verify_keccak» "s57#3")) (word 16 0)) (by simp [vkOutT])
  have m3974 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s57#4")) (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "s57#3"))) (by simp [vkOutT]))
  -- the word
  obtain ⟨ew, cells, FN⟩ := fsNext_complete (C := fun _ _ _ ↦ True)
    (fun st h ↦ hg st (mFN st h)) (not_mem_of_noneIn k1 _ (by simp)) hword
  -- the lane weights
  have SL : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkOutSL next kret :=
    fun hn ↦ loads_complete k2 hσ (fun st h ↦ hg st (mSL st h)) k4 k5 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only at h2 ⊢
        rw [m3691]; exact ⟨_, hslot off (by omega)⟩
      · simp only at h2 ⊢
        obtain rfl : off = 0 := by omega
        rw [m3711]; exact ⟨_, hr0⟩) hn
  obtain ⟨rs, hrsL, hrs, r, hr, hlanes, -⟩ := slotLanesT_holds (Or.inl rfl) (by norm_num)
    (SL (next := True) (kret := fun _ ↦ True) trivial)
  have hrs' : rs = slotO := by
    apply List.ext_getElem (by rw [hrsL, hslotL])
    intro k h1 h2
    exact loadHolds_unique (hrs k h1) (by rw [m3691]; exact hslot k h2)
  have hr' : r = r0 := loadHolds_unique hr (by rw [m3711] at hr ⊢; exact hr0)
  -- the dot product
  have DL : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkOutDL next kret :=
    fun hn ↦ loads_complete k6 hσ (fun st h ↦ hg st (mDL st h)) k8 k9 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2 ⊢
      have := hL (off - 30) (by omega)
      rw [show 30 + (off - 30) = off by omega] at this
      exact ⟨_, this⟩) hn
  obtain ⟨hdot, -⟩ := dotLoadsT_holds (xs := (List.range 25).map (slotLaneV 930 1)) (P := L)
    (fun k hk v hv ↦ loadHolds_unique hv (hL k (by simpa using hk))) (by simp)
    (DL (next := True) (kret := fun _ ↦ True) trivial)
  simp only [List.length_map, List.length_range] at hdot
  have e3968 : σ (.n (val% «verify_keccak» "lanes_sum@25")) = ∑ lane ∈ range 25,
      (∑ m ∈ range 1, eqAt [r0] m * eqAt slotO (25 * (1 + m) + lane)) * L lane := by
    rw [show (1186 : ℕ) = dotLoadsV 1113 25 from rfl, hdot]
    refine Finset.sum_congr rfl fun lane hl ↦ ?_
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range,
      hlanes lane (Finset.mem_range.1 hl), hrs', hr']
  have e3969 : σ (.n (val% «verify_keccak» "s55#0")) = σ (.n (val% «verify_keccak» "out_value")) := by rw [m3969, e3968, ew, hchk]
  refine ⟨m3691, e3694, ew, cells, m3711,
    by rw [a3971, c3970, word_one], by rw [c3972, word_one], by rw [m3974, c3973, word_16],
    fun {next kret} hn ↦ ?_⟩
  rw [vkOutT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨m3691, c3692, c3693, trivial, FN ⟨m3711, SL (DL ⟨m3969, ?_, c3970, a3971, c3972, c3973,
    m3974, ?_, fun _ ↦ trivial, hn⟩)⟩⟩
  · rw [e3969]; exact e_add_self _
  · rw [a3971, c3970, word_one, h17]; exact one_add_gen_pow_inK _

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

set_option maxRecDepth 20000 in
/-- **The slices, completely.** -/
theorem slices_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ st ∈ slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340, GoodS rd vkSt w σ st)
    {slices : List E} (hslL : slices.length = 64)
    (hcur : ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@16"))) slices) (hsl : ReadsAt rd (σ (.n (val% «verify_keccak» "slices"))) slices) :
    (∀ z < 64, σ (.n (slB 1340 z)) = slices.getD z 0) ∧
      ((⟨(cap5 1335).map σ, []⟩ : Fs).absorbAll slices dsObserve).pend.length = rateScalars ∧
      capOf ((⟨(cap5 1335).map σ, []⟩ : Fs).absorbAll slices dsObserve).perm =
        (cap5 (slP 1340 16 + 8)).map σ ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340) next kret := by
  obtain ⟨k1, k3⟩ := vk_ker.2.2.1
  -- each read
  have mR : ∀ z < 64, ∀ st ∈ fsNextT (.n (val% «verify_keccak» "cursor@16")) z (slB 1340 z), st ∈ slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340 := by
    intro z hz st h
    rw [slicesT]
    refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨z / 4,
      List.mem_range.mpr (by omega), rfl⟩, List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
        List.mem_map.mpr ⟨z % 4, List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), rfl⟩,
        List.mem_append_left _ ?_⟩)⟩)
    rw [Nat.div_add_mod]; exact h
  have R : ∀ z < 64, σ (.n (slB 1340 z)) = slices.getD z 0 := by
    intro z hz
    have hm := mR z hz _ List.mem_cons_self
    have hns : Atom.load (.n (slB 1340 z)) (.n (val% «verify_keccak» "cursor@16")) z ∉ vkSt := by
      have := List.all_eq_true.mp k3 _ (load_mem_resid hm)
      simp only [slRes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ⟨-, h⟩ | ⟨⟨h, -⟩, -⟩
      · exact not_mem_of_noneIn h _ List.mem_cons_self
      · exact absurd h (by simp)
    obtain ⟨e, -, -⟩ := fsNext_complete (C := C) (fun st h ↦ hg st (mR z hz st h))
      hns (v := slices.getD z 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hcur z (by omega))
    exact e
  have H : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340) next kret :=
    fun hn ↦ block_holds (S := vkSt) (w := w) k1 hσ hg
      (fun a ha ↦ by
        have hs := List.all_eq_true.mp k3 a ha
        cases a with
        | load d p off =>
          simp only [slRes, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
          rcases hs with ⟨⟨rfl, hoff⟩, hns⟩ | ⟨⟨rfl, hoff⟩, rfl⟩
          · exact Or.inr (side_load (not_mem_of_noneIn hns _ List.mem_cons_self) (hcur off (by omega)))
          · left
            show LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) off (σ (.n (slB 1340 off)))
            rw [R off hoff, List.getD_eq_getElem _ _ (by omega)]
            exact hsl off (by omega)
        | _ => simp [slRes] at hs) hn
  obtain ⟨-, -, hpl, hcap, -⟩ := slicesT_holds (H (next := True) (kret := fun _ ↦ True) trivial)
  have hm : (List.range 64).map (fun z ↦ σ (.n (slB 1340 z))) = slices := by
    apply List.ext_getElem (by simp [hslL])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [R k (by simpa using h1), List.getD_eq_getElem _ _ h2]
  rw [hm] at hpl hcap
  exact ⟨R, hpl, hcap, H⟩

set_option maxRecDepth 20000 in
/-- **The inputs' opening, completely.** -/
theorem vkIn_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ vkInT, GoodS rd vkSt w σ st)
    {v12 : E} (hv : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 264 v12) {low : List E} (hlowL : low.length = 4)
    (hlow : ∀ t < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "z_vals"))) (39 + t) (low.getD t 0))
    (hT : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t,
      LoadHolds rd (σ (.n (val% «verify_keccak» "low_tree"))) (2 ^ t - 2 + i) ((eqKernel (low.take t)).getD i 0))
    {mu : List E} (hmuL : mu.length = 16)
    (hmu : ∀ k < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (270 + k) (mu.getD k 0))
    {slices : List E} (hslL : slices.length = 64) (hcur : ReadsAt rd (w 1333) slices)
    (hsl : ReadsAt rd (σ (.n (val% «verify_keccak» "slices"))) slices) :
    σ (.n (val% «verify_keccak» "fs0@15~8")) = σ (.n (val% «verify_keccak» "cursor@14")) * gen ∧ σ (.n (val% «verify_keccak» "fs0@15~9")) = v12 ∧ σ (.n (val% «verify_keccak» "fs0@15~11")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39 ∧
      (∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@15") + j)) = w (1198 + j)) ∧ σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval mu low ∧
      σ (.n (val% «verify_keccak» "in_slot")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39 * σ (.n (val% «verify_keccak» "tau_g")) ∧ (∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@16") + j)) = w (1328 + j)) ∧
      (∀ z < 64, σ (.n (slB 1340 z)) = slices.getD z 0) ∧
      ((⟨(List.range 5).map fun j ↦ w (1328 + j), []⟩ : Fs).absorbAll slices dsObserve).pend.length =
        rateScalars ∧
      capOf ((⟨(List.range 5).map fun j ↦ w (1328 + j), []⟩ : Fs).absorbAll slices dsObserve).perm =
        (cap5 1735).map σ ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkInT next kret := by
  obtain ⟨k1, k2, k3, k5, k6⟩ := vk_ker.2.1
  have mEQ : ∀ st ∈ eqtreeT (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "low_tree")) 39 1206 4, st ∈ vkInT := fun st h ↦ by
    rw [vkInT]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ h))))
  have mPD : ∀ st ∈ vkInPD, st ∈ vkInT := fun st h ↦ by
    rw [vkInT]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h)))
  have mCP : ∀ st ∈ (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n (1335 + j)) (.n (1328 + j)))),
      st ∈ vkInT := fun st h ↦ by
    rw [vkInT]; exact List.mem_append_left _ (List.mem_append_right _ h)
  have mSL : ∀ st ∈ slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340, st ∈ vkInT := fun st h ↦ by
    rw [vkInT]; exact List.mem_append_right _ h
  have gA : ∀ a, Stmt.atom a ∈ vkInT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  -- the atoms
  have c3975 : σ (.n (val% «verify_keccak» "fs0@15~7")) = word 2 0 := gA (.const (.n (val% «verify_keccak» "fs0@15~7")) (word 2 0)) (by simp [vkInT])
  have m3976 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "fs0@15~8")) (.n (val% «verify_keccak» "cursor@14")) (.n (val% «verify_keccak» "fs0@15~7"))) (by simp [vkInT]))
  have e3977 : σ (.n (val% «verify_keccak» "fs0@15~9")) = v12 :=
    load_val (gA (.load (.n (val% «verify_keccak» "fs0@15~9")) (.n (val% «verify_keccak» "claims")) 264) (by simp [vkInT])) (not_mem_of_noneIn k1 _ (by simp)) hv
  have c3978 : σ (.n (val% «verify_keccak» "fs0@15~10")) = word 549755813888 0 :=
    gA (.const (.n (val% «verify_keccak» "fs0@15~10")) (word 549755813888 0)) (by simp [vkInT])
  have m3979 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "fs0@15~11")) (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "fs0@15~10"))) (by simp [vkInT]))
  have gc1 := hg (.call fn_idx% «keccak_plain_rounds__L4_L1» [.n (val% «verify_keccak» "fs0@14"), .n (val% «verify_keccak» "fs1@14"), .n (val% «verify_keccak» "fs2@14"), .n (val% «verify_keccak» "fs3@14"), .n (val% «verify_keccak» "fs4@14"),
    .n (val% «verify_keccak» "word_rate[0]"), .n (val% «verify_keccak» "word_rate[1]"), .n (val% «verify_keccak» "fs0@15~8"), .n (val% «verify_keccak» "fs0@15~9"), .n (val% «verify_keccak» "fs0@15~11"), .n (val% «verify_keccak» "tabs")] ((List.range 7).map fun j ↦ .n ((val% «verify_keccak» "fs0@15") + j)))
    (by simp [vkInT])
  have e3980 : ∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@15") + j)) = w (1198 + j) := fun j hj ↦
    gc1 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have c4105 : σ (.n (val% «verify_keccak» "in_slot~0")) = word 549755813888 0 :=
    gA (.const (.n (val% «verify_keccak» "in_slot~0")) (word 549755813888 0)) (by simp [vkInT])
  have m4106 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "in_slot~1")) (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "in_slot~0"))) (by simp [vkInT]))
  have m4107 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "in_slot")) (.n (val% «verify_keccak» "in_slot~1")) (.n (val% «verify_keccak» "tau_g"))) (by simp [vkInT]))
  have c4108 : σ (.n (val% «verify_keccak» "fs0@16~7")) = word 0 0 := gA (.const (.n (val% «verify_keccak» "fs0@16~7")) (word 0 0)) (by simp [vkInT])
  have c4109 : σ (.n (val% «verify_keccak» "fs0@16~8")) = word 0 0 := gA (.const (.n (val% «verify_keccak» "fs0@16~8")) (word 0 0)) (by simp [vkInT])
  have gc2 := hg (.call fn_idx% «keccak_plain_rounds__L6_L0» [.n (val% «verify_keccak» "fs0@15"), .n (val% «verify_keccak» "fs1@15"), .n (val% «verify_keccak» "fs2@15"), .n (val% «verify_keccak» "fs3@15"), .n (val% «verify_keccak» "fs4@15"),
    .n (val% «verify_keccak» "fs0@16~7"), .n (val% «verify_keccak» "fs0@16~8"), .n (val% «verify_keccak» "cursor@15"), .n (val% «verify_keccak» "low_value"), .n (val% «verify_keccak» "in_slot"), .n (val% «verify_keccak» "tabs")] ((List.range 7).map fun j ↦ .n ((val% «verify_keccak» "fs0@16") + j)))
    (by simp [vkInT])
  have e4110 : ∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@16") + j)) = w (1328 + j) := fun j hj ↦
    gc2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have ecp : ∀ j < 5, σ (.n ((val% «verify_keccak» "sp[0]@2") + j)) = σ (.n ((val% «verify_keccak» "fs0@16") + j)) := fun j hj ↦
    hg _ (mCP _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  -- the low tree and `μ` at the low point
  have EQ : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (eqtreeT (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "low_tree")) 39 1206 4) next kret :=
    fun hn ↦ eqtree_complete (by norm_num) (fun st h ↦ hg st (mEQ st h)) (not_mem_of_noneIn k2)
      hlowL hlow hT hn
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
        have := hmu (off - 270) (by omega)
        rw [show 270 + (off - 270) = off by omega] at this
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
  simp only [consecOffs, List.length_map, List.length_range, pairsDotV] at hdot
  have e4104 : σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval mu low := by
    rw [show (1322 : ℕ) = 1260 + 4 * (16 - 1) + 2 from rfl, hdot,
      multilinearEval_eqAt mu low hmuL hlowL]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 16 := Finset.mem_range.1 hi
    rw [eqKernel_getD]
    simp [hlowL, hi']
  -- the slices
  have hc5 : (cap5 1335).map σ = (List.range 5).map fun j ↦ w (1328 + j) := by
    simp only [cap5, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.nil_append]
    rw [ecp 0 (by omega), ecp 1 (by omega), ecp 2 (by omega), ecp 3 (by omega), ecp 4 (by omega),
      e4110 0 (by omega), e4110 1 (by omega), e4110 2 (by omega), e4110 3 (by omega),
      e4110 4 (by omega)]
    rfl
  obtain ⟨esl, hpl, hcp, SL⟩ := slices_complete (C := fun _ _ _ ↦ True) hσ
    (fun st h ↦ hg st (mSL st h)) hslL
    (by rw [show (1333 : ℕ) = 1328 + 5 from rfl, e4110 5 (by omega)]; exact hcur) hsl
  rw [hc5] at hpl hcp
  refine ⟨by rw [m3976, c3975, word_gen], e3977, by rw [m3979, c3978, word_2p39], e3980, e4104,
    by rw [m4107, m4106, c4105, word_2p39], e4110, esl, hpl, hcp, fun {next kret} hn ↦ ?_⟩
  rw [vkInT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c3975, m3976, ?_, c3978, m3979, trivial, trivial, EQ (PD ⟨c4105, m4106, m4107, c4108,
    c4109, trivial, ?_⟩)⟩
  · rw [e3977]; exact hv
  rw [holdsList_map_atoms]
  exact ⟨fun j hj ↦ ecp j hj, SL hn⟩

end
end LeanVM.Guest.B1.VerifySub
