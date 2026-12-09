/-
  LeanVM.Guest.B1.KeccakGkr.VkChecks

  `verifyKeccak`'s two opening checks from the guest's.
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
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
`fold_shifts`' statements (`foldT`) compute `foldF`.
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

end
end LeanVM.Guest.B1.VerifySub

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
