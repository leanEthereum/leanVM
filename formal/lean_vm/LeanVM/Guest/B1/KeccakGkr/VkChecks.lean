/-
  LeanVM.Guest.B1.KeccakGkr.VkChecks

  `verify_keccak`'s last section: the shifts of the slices, `keccak_form`, the check.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.B1.KeccakGkr.LayerWeight0
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.FoldMath
public import LeanVM.Guest.B1.KeccakGkr.KFormMath
public import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Guest.B1.KeccakGkr.CopyLoop
import LeanVM.Guest.B1.KeccakGkr.FormT
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Guest.B1.KeccakGkr.EqFrame
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`'s check

* `foldT_holds`: `fold_shifts`' statements (`foldT`) compute `foldF`;
* `vkFinT_holds`: the section `vkFinT`;
* `vk_in_check`: its check is `verifyKeccak`'s;
* `vkTail_holds`: the sections `vkInT` and `vkFinT` together.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The pairs `q' = 2p + b` level `t` folds, in the guest's order. -/
def foldFilt (t : ℕ) : List ℕ :=
  (List.range (2 ^ (t + 1))).filter fun q' ↦
    t + 1 < 6 || shiftUsed.contains (q' / 2 + 2 ^ t * (q' % 2))

theorem foldLevelT_mem {src : ℕ → ℕ} {b : ℕ} {a : V} {t : ℕ} {q' : ℕ} (hq : q' ∈ foldFilt t)
    {k : ℕ} (hk : k < 2 ^ (6 - t) / 2) :
    let n := 2 ^ (6 - t)
    let x0 := foldVal src b t (q' / 2 * n + (2 * k + (n - 1) * (q' % 2)) % n)
    let x1 := foldVal src b t (q' / 2 * n + (2 * k + 1 + (n - 1) * (q' % 2)) % n)
    let d := b + 195 * t + 3 + 3 * ((foldFilt t).idxOf q' * (n / 2) + k)
    Stmt.atom (.mul (.n d) (.n (b + 195 * t + 2)) (.n x0)) ∈ foldLevelT src b a t ∧
      Stmt.atom (.mul (.n (d + 1)) (.n (b + 195 * t)) (.n x1)) ∈ foldLevelT src b a t ∧
      Stmt.atom (.add (.n (d + 2)) (.n d) (.n (d + 1))) ∈ foldLevelT src b a t := by
  intro n x0 x1 d
  have hz : (q', (foldFilt t).idxOf q') ∈ (foldFilt t).zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hq),
      List.getElem_idxOf]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [foldLevelT, List.mem_append, List.mem_cons, List.mem_flatMap]
    right
    refine ⟨(q', (foldFilt t).idxOf q'), hz, k, List.mem_range.2 hk, ?_⟩
    simp [d, x0, x1, n]

theorem foldLevelT_atoms (src : ℕ → ℕ) (b : ℕ) (a : V) (t : ℕ) :
    AllAtoms (foldLevelT src b a t) := by
  intro s hs
  simp only [foldLevelT, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | rfl | rfl) | ⟨_, _, k, _, hs⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- **A level of `fold_shifts`**: from level `t`'s cells, `foldF` of level `t + 1`. -/
theorem foldLevelT_holds {src : ℕ → ℕ} {b : ℕ} {a : V} {t : ℕ} (ht : t < 6) {A : List E}
    {S : ℕ → E} (hAl : A.length = 6)
    (hall : ∀ a', Stmt.atom a' ∈ foldLevelT src b a t → a'.Holds rd σ)
    (hA : ∀ v, LoadHolds rd (σ a) t v → v = A.getD t 0)
    (hprev : ∀ p < 2 ^ t, ∀ k < 2 ^ (6 - t),
      σ (.n (foldVal src b t (p * 2 ^ (6 - t) + k))) = foldF A S t p k) :
    ∀ q' ∈ foldFilt t, ∀ k < 2 ^ (5 - t),
      σ (.n (foldVal src b (t + 1) ((q' / 2 + 2 ^ t * (q' % 2)) * 2 ^ (5 - t) + k))) =
        foldF A S (t + 1) (q' / 2 + 2 ^ t * (q' % 2)) k := by
  intro q' hq k hk
  have hq2 : q' < 2 ^ (t + 1) := List.mem_range.1 (List.mem_filter.1 hq).1
  have hn2 : 2 ^ (6 - t) / 2 = 2 ^ (5 - t) := by interval_cases t <;> rfl
  obtain ⟨m1, m2, m3⟩ := foldLevelT_mem (src := src) (b := b) (a := a) hq (k := k) (by rwa [hn2])
  have a1 := hall _ m1
  have a2 := hall _ m2
  have a3 := hall _ m3
  have lB := hall (.load (.n (b + 195 * t)) a t) (by simp [foldLevelT])
  have c1 := hall (.const (.n (b + 195 * t + 1)) (word 1 0)) (by simp [foldLevelT])
  have e2 := hall (.add (.n (b + 195 * t + 2)) (.n (b + 195 * t + 1)) (.n (b + 195 * t)))
    (by simp [foldLevelT])
  simp only [Atom.Holds] at a1 a2 a3 lB c1 e2
  have hp : q' / 2 < 2 ^ t := by rw [pow_succ] at hq2; omega
  have hb : q' % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hpos : foldVal.foldPos' t (q' / 2 + 2 ^ t * (q' % 2)) = (foldFilt t).idxOf q' := by
    unfold foldVal.foldPos' foldFilt
    congr 1
    interval_cases t <;> omega
  have hv : foldVal src b (t + 1) ((q' / 2 + 2 ^ t * (q' % 2)) * 2 ^ (5 - t) + k) =
      b + 195 * t + 3 + 3 * ((foldFilt t).idxOf q' * (2 ^ (6 - t) / 2) + k) + 2 := by
    have hm0 : 0 < 2 ^ (5 - t) := by positivity
    have hd : ((q' / 2 + 2 ^ t * (q' % 2)) * 2 ^ (5 - t) + k) / 2 ^ (5 - t) =
        q' / 2 + 2 ^ t * (q' % 2) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hk, zero_add]
    have hm : ((q' / 2 + 2 ^ t * (q' % 2)) * 2 ^ (5 - t) + k) % 2 ^ (5 - t) = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    simp only [foldVal, hn2, hd, hm, hpos]
  rw [hv, a3, a2, a1, e2, c1, word_one, hA _ lB]
  have hx0 := hprev (q' / 2) hp ((2 * k + (2 ^ (6 - t) - 1) * (q' % 2)) % 2 ^ (6 - t))
    (Nat.mod_lt _ (by positivity))
  have hx1 := hprev (q' / 2) hp ((2 * k + 1 + (2 ^ (6 - t) - 1) * (q' % 2)) % 2 ^ (6 - t))
    (Nat.mod_lt _ (by positivity))
  rw [hx0, hx1, foldF_succ A hAl S ht hp hb hk]

/-- **`fold_shifts`**: the used shifts `Σ_z V[z]·eq(a, z + r)`. -/
theorem foldT_holds {src : ℕ → ℕ} {b : ℕ} {a : V} {A : List E} {S : ℕ → E} (hAl : A.length = 6)
    (hA : ∀ t < 6, ∀ v, LoadHolds rd (σ a) t v → v = A.getD t 0)
    (hsrc : ∀ j < 64, σ (.n (src j)) = S j) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (foldT src b a) next kret) :
    (∀ r ∈ shiftUsed, σ (.n (foldVal src b 6 r)) = ∑ z ∈ range 64, S z * eqAt A ((z + r) % 64)) ∧
      next := by
  rw [foldT, holdsList_range_flatten _ _ (fun t ↦ by
    unfold foldLevelT
    rw [noRetList_append]
    simp only [Stmt.noRetList, Stmt.noRet, Bool.true_and]
    induction ((List.range (2 ^ (t + 1))).filter _).zipIdx with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, noRetList_append, ih, Bool.and_true]
      induction (List.range (2 ^ (6 - t) / 2)) with
      | nil => rfl
      | cons y ys ih' => rw [List.flatMap_cons, noRetList_append, ih']; rfl)] at h
  obtain ⟨hlv, hn⟩ := h
  have hall : ∀ t < 6, ∀ a', Stmt.atom a' ∈ foldLevelT src b a t → a'.Holds rd σ := fun t ht ↦
    ((holdsList_atoms (foldLevelT_atoms src b a t) True kret).1 (hlv t ht)).1
  have lev : ∀ t ≤ 5, ∀ p < 2 ^ t, ∀ k < 2 ^ (6 - t),
      σ (.n (foldVal src b t (p * 2 ^ (6 - t) + k))) = foldF A S t p k := by
    intro t
    induction t with
    | zero =>
      intro _ p hp k hk
      obtain rfl : p = 0 := by simpa using hp
      simp only [foldVal, zero_mul, zero_add]
      rw [hsrc k (by simpa using hk), foldF_zero A S (by simpa using hk)]
    | succ t ih =>
      intro ht p hp k hk
      have hstep := foldLevelT_holds (src := src) (b := b) (a := a) (t := t) (by omega) hAl
        (hall t (by omega)) (hA t (by omega)) (ih (by omega))
      have hq : (p % 2 ^ t * 2 + p / 2 ^ t) ∈ foldFilt t := by
        simp only [foldFilt, List.mem_filter, List.mem_range]
        refine ⟨?_, by simp [show t + 1 < 6 by omega]⟩
        rw [pow_succ] at hp ⊢
        have := Nat.mod_lt p (show 0 < 2 ^ t by positivity)
        have : p / 2 ^ t < 2 := Nat.div_lt_of_lt_mul hp
        omega
      have e := hstep _ hq k (by rwa [show 6 - (t + 1) = 5 - t by omega] at hk)
      have hpq : (p % 2 ^ t * 2 + p / 2 ^ t) / 2 + 2 ^ t * ((p % 2 ^ t * 2 + p / 2 ^ t) % 2) = p := by
        rw [pow_succ] at hp
        have : p / 2 ^ t < 2 := Nat.div_lt_of_lt_mul hp
        have h1 : (p % 2 ^ t * 2 + p / 2 ^ t) / 2 = p % 2 ^ t :=
          (fun X Y (hY : Y < 2) ↦ by omega : ∀ X Y : ℕ, Y < 2 → (X * 2 + Y) / 2 = X) _ _ this
        have h2 : (p % 2 ^ t * 2 + p / 2 ^ t) % 2 = p / 2 ^ t :=
          (fun X Y (hY : Y < 2) ↦ by omega : ∀ X Y : ℕ, Y < 2 → (X * 2 + Y) % 2 = Y) _ _ this
        rw [h1, h2, Nat.add_comm, Nat.div_add_mod]
      rw [hpq, show 5 - t = 6 - (t + 1) by omega] at e
      exact e
  refine ⟨fun r hr ↦ ?_, hn⟩
  have hr64 : r < 64 := (show ∀ r ∈ shiftUsed, r < 64 by decide) r hr
  have hstep := foldLevelT_holds (src := src) (b := b) (a := a) (t := 5) (by omega) hAl
    (hall 5 (by omega)) (hA 5 (by omega)) (lev 5 le_rfl)
  have hq : (r % 32 * 2 + r / 32) ∈ foldFilt 5 := by
    simp only [foldFilt, List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp only [show ¬ (5 + 1 < 6) by omega, decide_false, Bool.false_or]
    rw [show (r % 32 * 2 + r / 32) / 2 + 2 ^ 5 * ((r % 32 * 2 + r / 32) % 2) = r by omega]
    simpa using hr
  have e := hstep _ hq 0 (by norm_num)
  rw [show (r % 32 * 2 + r / 32) / 2 + 2 ^ 5 * ((r % 32 * 2 + r / 32) % 2) = r by omega] at e
  simp only [show (5 : ℕ) - 5 = 0 from rfl, pow_zero, mul_one, add_zero] at e
  rw [e, foldF_six A hAl S hr64]

/-! ## The check and the return -/

set_option maxRecDepth 100000 in
theorem word_g64 : word 27 0 = gen ^ 64 := by
  rw [word_eOfNat, gen_pow_eq_ofK, ← gpowK_eq (by unfold u128Bound; omega)]
  show ofK (K.ofBits 27) = ofK (gpowK 64)
  congr 1

/-- **The check, the copy of the claim's point, the return**: the slot's lane weights, the shifts
of the slices, `keccak_form` and the check against the slot's rounds' value. -/
theorem vkFinT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4)) {c : KeccakClaim}
    (hc : ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ 528) c (τ - 4))
    {slot : List E} (hsl : slot.length = 5)
    (hslR : ReadsAt rd (σ (.n (val% «verify_keccak» "in_slot"))) slot)
    {S : ℕ → E} (hS : ∀ z < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z (S z))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkFinT next kret) :
    ∃ (lanes loc : List E), lanes.length = 25 ∧ loc.length = keccakLocalBits ∧
      c.weights = laterWeights lanes (eqKernel (loc.take 6)) ∧
      σ (.n (val% «verify_keccak» "mu_at_low@16")) *
          formVal (fun l ↦ σ (.n (vkLaneW l))) (kLane lanes) (fun r ↦ σ (.n (vkSh r))) =
        σ (.n (val% «verify_keccak» "in_value")) ∧
      (∀ l < 25, σ (.n (vkLaneW l)) = eqAt slot l) ∧
      (∀ r ∈ shiftUsed, σ (.n (vkSh r)) = ∑ z ∈ range 64, S z * eqAt (loc.take 6) ((z + r) % 64)) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "in_point")) * gen ^ 4) c.point ∧
      kret ((cap5 (val% «verify_keccak» "nxt[8]@22")).map σ ++
        [σ (.n (val% «verify_keccak» "cursor@27")) * gen ^ 64]) := by
  simp only [ClaimRec, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨-, hptL, -, -, -, ⟨pp, hpp, hpt⟩, lp, lanes, hlp, hlanes, hrest⟩ := hc
  obtain ⟨hlen, lc, -, loc, hlc, hlocL, hloc, -, -, hw⟩ := hrest
  rw [vkFinT] at h
  generalize hEF : eqfT (.n (val% «verify_keccak» "in_slot")) 0 5 25
    (val% «verify_keccak» "eqtree_frame.r0") = EF at h
  generalize hLD : (List.range 64).map (fun z ↦ Stmt.atom (.load (.n (vkLevel z))
    (.n (val% «verify_keccak» "slices")) z)) = LD at h
  generalize hFT : foldT vkLevel vkFoldB (.n (val% «verify_keccak» "last_local")) = FT at h
  generalize hFA : vkForm.1 = FA at h
  generalize hCP : (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n ((val% «verify_keccak» "s59#0") + j))
    (.n ((val% «verify_keccak» "nxt[8]@22") + j)))) = CP at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at h
  -- the slot's lane weights
  rw [← hEF] at h
  obtain ⟨⟨rs, hrsL, hrsR, hent⟩, h⟩ :=
    eqfT_holds (n := 5) (count := 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have hrs : rs = slot := by
    apply List.ext_getElem (by rw [hrsL, hsl])
    intro k h1 h2
    exact loadHolds_unique (by simpa using hrsR k h1) (hslR k h2)
  -- the shifts of the slices
  obtain ⟨l532, h⟩ := h
  have elc : σ (.n (val% «verify_keccak» "last_local")) = lc := loadHolds_unique l532 (by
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
  -- `keccak_form`
  obtain ⟨l531, h⟩ := h
  have elp : σ (.n (val% «verify_keccak» "last_lanes")) = lp := loadHolds_unique l531 (by
    have := (loadHolds_mul_gen_pow rd _ _ _ _).1 hlp; simpa using this)
  rw [← elp] at hlanes
  rw [← hFA] at h
  obtain ⟨hform, h⟩ := formAll_holds hlanes hlen h
  have hform' : σ (.n vkForm.2.2) =
      formVal (fun l ↦ σ (.n (vkLaneW l))) (kLane lanes) (fun r ↦ σ (.n (vkSh r))) := hform
  obtain ⟨emul, heq, l530, c0, e1, c2, c3, e4, -, hcall, h⟩ := h
  rw [← hCP, holdsList_map_atoms] at h
  obtain ⟨hcp, c5, e6, e7, hret⟩ := h
  refine ⟨lanes, loc, hlen, hlocL, hw, ?_, fun l hl ↦ ?_, hsh, ?_, ?_⟩
  · rw [← eq_of_add_eq_zero' heq, emul, hform']
  · rw [← hrs]; exact hent l hl
  · -- the claim's point, copied by `verify_keccak_loop0`
    have epp : σ (.n (val% «verify_keccak» "last_point")) = pp := loadHolds_unique l530 (by
      have := (loadHolds_mul_gen_pow rd _ _ _ _).1 hpp; simpa using this)
    have hne : 1 + σ (.n (val% «verify_keccak» "pack_g")) ≠ 0 := by
      rw [h17]; exact gen_pow_ne_one (by omega) (by unfold ordG; omega)
    have hcall' := hcall (by rw [e1, c0, word_one]; exact hne)
    simp only [c2, e4, c3, word_one, word_16, epp] at hcall'
    intro j hj
    obtain ⟨v, h1, h2⟩ := copyLoop_sound find_copyLoop copyLoop_body rfl h17
      (by unfold ordG; omega) hcall' j (by omega)
    rwa [← loadHolds_unique h1 (hpt j (by omega))]
  · convert hret using 1
    have hc : ∀ i < 5, σ (.n ((val% «verify_keccak» "s59#0") + i)) =
        σ (.n ((val% «verify_keccak» "nxt[8]@22") + i)) := fun i hi ↦ hcp i hi
    have h0 := hc 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [cap5, List.map_cons, List.map_nil, List.cons_append, List.nil_append, e7, e6, c5,
      word_g64, h0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega)]

/-- **The inputs' check**: the guest's `μ(low)·keccak_form(...)` is `verifyKeccak`'s. -/
theorem vk_in_check {c : KeccakClaim} {lanes loc : List E} (hlocL : loc.length = keccakLocalBits)
    (hw : c.weights = laterWeights lanes (eqKernel (loc.take 6))) {slot : List E}
    (hs : slot.length = 5) {slices : List E} (hsl : slices.length = 64) {F Sh : ℕ → E}
    (hF : ∀ l < 25, F l = eqAt slot l)
    (hSh : ∀ r ∈ shiftUsed, Sh r = ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + r) % 64))
    {μ v : E} (h : μ * formVal F (kLane lanes) Sh = v) :
    μ * dot (keccakSlotWeights slot c.weights) slices = v := by
  rw [← h]
  refine congrArg (μ * ·) ?_
  have h6 : (loc.take 6).length = 6 := by simp [hlocL, keccakLocalBits]
  rw [dot_eq _ _ (by rw [keccakSlotWeights_length, hsl]), keccakSlotWeights_length]
  have hrow : ∀ z < 64, (keccakSlotWeights slot c.weights).getD z 0 =
      ∑ l ∈ range 25, eqAt slot l * c.weights.getD (64 * l + z) 0 := by
    intro z hz
    rw [keccakSlotWeights_getD hs _ hz, show (2 : ℕ) ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
    have h7 : ∑ x ∈ range 7, eqAt slot (25 + x) * slotW c.weights (25 + x) z = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [slotW]
    rw [h7, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [slotW, Finset.mem_range.1 hl, hz, and_self, ↓reduceIte]
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [hrow z (Finset.mem_range.1 hz), Finset.sum_mul],
    Finset.sum_comm]
  have hgen := later_dot_gen (loc.take 6) lanes h6 (fun l ↦ eqAt slot l) (fun z ↦ slices.getD z 0)
  rw [← hw] at hgen
  rw [show ∑ y ∈ range 25, ∑ x ∈ range 64, eqAt slot y * c.weights.getD (64 * y + x) 0 *
      slices.getD x 0 = ∑ l ∈ range 25, ∑ z ∈ range 64, eqAt slot l * slices.getD z 0 *
      c.weights.getD (64 * l + z) 0 from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, hgen]
  refine formVal_congr (fun l hl ↦ (hF l hl).symm) (fun l hl ↦ ⟨?_, ?_⟩)
  · rw [hSh _ (rho_used l hl).1]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  · rw [hSh _ (rho_used l hl).2]; exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- Words read from `p`, then from past them. -/
private theorem readsAt_cat {p : E} {xs ys : List E} (h1 : ReadsAt rd p xs)
    (h2 : ReadsAt rd (p * gen ^ xs.length) ys) : ReadsAt rd p (xs ++ ys) := by
  intro k hk
  by_cases h : k < xs.length
  · rw [List.getElem_append_left h]; exact h1 k h
  · rw [List.getElem_append_right (by omega)]
    have := h2 (k - xs.length) (by simp at hk; omega)
    rwa [loadHolds_mul_gen_pow, Nat.add_sub_cancel' (by omega)] at this

/-- **`verify_keccak`'s inputs and check** (`vkInT`, `vkFinT`): from the last claim's record, the
pack's and the slot's rounds, the slices and `verifyKeccak`'s final check, the input opening's
point at `in_point`, and the returns. -/
theorem vkTail_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4))
    {c : KeccakClaim} (hc : ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ 528) c (τ - 4))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ (vkInT ++ vkFinT) next kret) :
    ∃ (mI mS : List (E × E)) (low slot slices : List E) (valL valI : E) (s5 s6 : Fs),
      mI.length = 4 ∧ mS.length = keccakLaneBits ∧ slices.length = 64 ∧
      plainRun mI c.value ⟨(cap5 (val% «verify_keccak» "fs0@25")).map σ, []⟩ = (low, valL, s5) ∧
      plainRun mS valL s5 = (slot, valI, s6) ∧
      multilinearEval c.mu low * dot (keccakSlotWeights slot c.weights) slices = valI ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@25")))
        (mI.flatMap (fun m ↦ [m.1, m.2]) ++ mS.flatMap (fun m ↦ [m.1, m.2]) ++ slices) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "in_point"))) (low ++ c.point ++ slot) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "slices"))) slices ∧
      (s6.absorbAll slices dsObserve).pend.length = rateScalars ∧
      kret (capOf (s6.absorbAll slices dsObserve).perm ++
        [σ (.n (val% «verify_keccak» "cursor@25")) * gen ^ (8 + 10 + 64)]) := by
  have hptL : c.point.length = τ - 4 := hc.2.1
  rw [holdsList_append] at h
  obtain ⟨mI, mS, low, slot, hmIL, hmSL, hI, hS, hmIR, hmSR, hslR, hcur, hlow, hslot, hins, hlowL,
    hslotL, hmu, hsl, hpend, hperm, h⟩ := vkInT_holds htg hc h
  have hslot5 : slot.length = 5 := hslotL
  obtain ⟨lanes, loc, -, hlocL, hw, hform, hF, hSh, hpt, hret⟩ :=
    vkFinT_holds hτ1 hτ2 h17 hc hslot5 (by rw [hins]; exact hslot) hsl h
  refine ⟨mI, mS, low, slot, vkSlices σ, _, _, _, _, hmIL, hmSL, vkSlices_length σ, hI, hS, ?_, ?_,
    ?_, ?_, hpend, ?_⟩
  · rw [← hmu]
    exact vk_in_check hlocL hw hslot5 (vkSlices_length σ) hF hSh hform
  · refine readsAt_cat (readsAt_cat hmIR ?_) ?_
    · rw [flatMap_pairs_length, hmIL]; exact hmSR
    · rw [List.length_append, flatMap_pairs_length, flatMap_pairs_length, hmIL, hmSL, pow_add,
        ← mul_assoc]
      exact hslR
  · refine readsAt_cat (readsAt_cat hlow (by rw [hlowL]; exact hpt)) ?_
    rw [List.length_append, hlowL, hptL, show 4 + (τ - 4) = τ by omega]
    exact hslot
  · intro k hk
    have := hsl k (by simpa [vkSlices_length] using hk)
    rwa [List.getD_eq_getElem _ _ hk] at this
  · rw [hperm]
    simp only [pow_add, ← mul_assoc]
    rw [← hcur]
    exact hret

end
end LeanVM.Guest.B1.VerifySub
