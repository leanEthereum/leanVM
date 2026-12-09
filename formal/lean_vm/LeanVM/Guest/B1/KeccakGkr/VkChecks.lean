/-
  LeanVM.Guest.B1.KeccakGkr.VkChecks

  `verifyKeccak`'s two opening checks from the guest's.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkIn
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.FoldMath
public import LeanVM.Guest.B1.KeccakGkr.KFormMath
public import LeanVM.Guest.B1.KeccakGkr.VkSpec
public import LeanVM.Guest.B1.KeccakGkr.VkWin
import LeanVM.Guest.B1.KeccakGkr.FormT
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.StmtsAppend
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Algebra.BigOperators.Intervals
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
`verify_keccak`'s final check: the pieces of `vkFinT` and their values.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

theorem vk_formVal_congr {F F' L S S' : ℕ → E} (hF : ∀ l < 25, F l = F' l)
    (hS : ∀ l < 25, S (kRho l) = S' (kRho l) ∧ S ((kRho l + 1) % 64) = S' ((kRho l + 1) % 64)) :
    formVal F L S = formVal F' L S' := by
  unfold formVal colS colN
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_)
    (Finset.sum_congr rfl fun x hx ↦ ?_)
  · have := Finset.mem_range.1 hl
    rw [hF l this, (hS l this).1]
  · have := Finset.mem_range.1 hx
    refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun y hy ↦ ?_)
      (congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy ↦ ?_) (Finset.sum_congr rfl fun y hy ↦ ?_))
    · have := Finset.mem_range.1 hy
      rw [hF _ (by omega)]
    · have := Finset.mem_range.1 hy
      rw [(hS _ (by omega)).1]
    · have := Finset.mem_range.1 hy
      rw [(hS _ (by omega)).2]

theorem vk_rho_used : ∀ l < 25, kRho l ∈ shiftUsed ∧ (kRho l + 1) % 64 ∈ shiftUsed := by decide

/-! ## Additions onto a running sum, scales, runs -/

theorem addOpt_some_holds {t v b : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (addOpt (some t) v b).1 next kret) :
    σ (.n (addOpt (some t) v b).2.2) = σ (.n t) + σ (.n v) ∧ next := by
  simp only [addOpt, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h ⊢
  exact h

theorem scaleT_holds {w sc b : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (scaleT w sc b).1 next kret) :
    σ (.n (scaleT w sc b).2.2) = σ (.n w) * word sc 0 ∧ next := by
  by_cases hsc : sc = 1
  · simp only [scaleT, hsc, ↓reduceIte, Stmt.HoldsList] at h ⊢
    exact ⟨by rw [word_one, mul_one], h⟩
  · simp only [scaleT, hsc, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h ⊢
    obtain ⟨e0, e1, hn⟩ := h
    exact ⟨by rw [e1, e0], hn⟩

theorem scaleT_next (w sc b : ℕ) : (scaleT w sc b).2.1 = if sc = 1 then b else b + 2 := by
  unfold scaleT; split <;> simp_all

/-- The byte prefixes' values. -/
def PreOk (σ : Val) (s : ℕ → E) : Prop := ∀ k, 1 ≤ k → k ≤ 8 → σ (.n (prefixV k)) = pre s k

/-- A run of bytes `[fr, en)`. -/
theorem runT_holds {s : ℕ → E} (hp : PreOk σ s) {fr en b : ℕ} (hfr : fr = 0 ∨ 8 ≤ fr)
    (hfr' : fr ≤ 64) (hen : 8 ≤ en) (hen' : en ≤ 64) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (runT fr en b).1 next kret) :
    σ (.n (runT fr en b).2.2) = pre s (en / 8) + pre s (fr / 8) ∧ next := by
  by_cases h0 : fr = 0
  · simp only [runT, h0, ↓reduceIte, Stmt.HoldsList] at h ⊢
    exact ⟨by rw [hp _ (by omega) (by omega), Nat.zero_div, pre_zero, add_zero], h⟩
  · simp only [runT, h0, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h ⊢
    obtain ⟨e, hn⟩ := h
    exact ⟨by rw [e, hp _ (by omega) (by omega), hp _ (by omega) (by omega)], hn⟩

/-! ## The committed outputs' windows -/

/-- A window's term: its word weight, scaled, on its run. -/
def owTerm (cs : List E) (s : ℕ → E) (k : ℕ) : E :=
  cs.getD (owinWord.getD k 0) 0 * word (owinScale.getD k 0) 0 *
    (pre s (owinEnd.getD k 0 / 8) + pre s (owinFrom.getD k 0 / 8))

theorem owin_fields : ∀ k < owinWord.length, owinWord.getD k 0 < keccakOutputWords ∧
    (owinFrom.getD k 0 = 0 ∨ 8 ≤ owinFrom.getD k 0) ∧ owinFrom.getD k 0 ≤ 64 ∧
    8 ≤ owinEnd.getD k 0 ∧ owinEnd.getD k 0 ≤ 64 := by
  decide +kernel

theorem owinsOf_lt {l k : ℕ} (hk : k ∈ owinsOf l) : k < owinWord.length :=
  List.mem_range.1 (List.mem_filter.1 hk).1

/-- **A lane's windows** onto the running sum `t`. -/
theorem vkOwinT_holds {cs : List E} {s : ℕ → E} (hcsL : cs.length = keccakOutputWords)
    (hcs : ReadsAt rd (σ (.n 4)) cs) (hp : PreOk σ s) :
    ∀ (ks : List ℕ) (b t : ℕ), (∀ k ∈ ks, k < owinWord.length) → ∀ {next : Prop} {kret : List E → Prop},
      Stmt.HoldsList C rd σ (vkOwinT ks b (some t)).1 next kret →
      σ (.n (vkOwinT ks b (some t)).2.2) = σ (.n t) + (ks.map (owTerm cs s)).sum ∧ next
  | [], b, t, _, next, kret, h => by simpa [vkOwinT, Stmt.HoldsList] using h
  | k :: ks, b, t, hks, next, kret, h => by
    have hk := hks k (by simp)
    obtain ⟨hW, hfr, hfr', hen, hen'⟩ := owin_fields k hk
    simp only [vkOwinT, holdsList_append] at h ⊢
    obtain ⟨hr, h⟩ := runT_holds hp hfr hfr' hen hen' h
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
    obtain ⟨lw, h⟩ := h
    obtain ⟨hsc, h⟩ := scaleT_holds h
    obtain ⟨em, h⟩ := h
    obtain ⟨ea, h⟩ := addOpt_some_holds h
    obtain ⟨hrest, hn⟩ := vkOwinT_holds hcsL hcs hp ks _ _ (fun k' hk' ↦ hks k' (by simp [hk'])) h
    refine ⟨?_, hn⟩
    have hw := loadHolds_unique lw (hcs _ (by omega))
    rw [← List.getD_eq_getElem _ 0] at hw
    rw [hrest, ea, em, hsc, hr, hw, List.map_cons, List.sum_cons, owTerm]
    ring

/-- **A lane's windows**, the first starting the sum. -/
theorem vkOwinT_holds0 {cs : List E} {s : ℕ → E} (hcsL : cs.length = keccakOutputWords)
    (hcs : ReadsAt rd (σ (.n 4)) cs) (hp : PreOk σ s) {k : ℕ} {ks : List ℕ} {b : ℕ}
    (hks : ∀ k' ∈ k :: ks, k' < owinWord.length) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (vkOwinT (k :: ks) b none).1 next kret) :
    σ (.n (vkOwinT (k :: ks) b none).2.2) = ((k :: ks).map (owTerm cs s)).sum ∧ next := by
  have hk := hks k (by simp)
  obtain ⟨hW, hfr, hfr', hen, hen'⟩ := owin_fields k hk
  simp only [vkOwinT, holdsList_append] at h ⊢
  obtain ⟨hr, h⟩ := runT_holds hp hfr hfr' hen hen' h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨lw, h⟩ := h
  obtain ⟨hsc, h⟩ := scaleT_holds h
  obtain ⟨em, h⟩ := h
  simp only [addOpt] at h ⊢
  obtain ⟨hrest, hn⟩ := vkOwinT_holds hcsL hcs hp ks _ _ (fun k' hk' ↦ hks k' (by simp [hk'])) h
  refine ⟨?_, hn⟩
  have hw := loadHolds_unique lw (hcs _ (by omega))
  rw [← List.getD_eq_getElem _ 0] at hw
  rw [hrest, em, hsc, hr, hw, List.map_cons, List.sum_cons, owTerm]

/-- **The lanes with windows** onto the total `tot`. -/
theorem owinLanesT_holds {cs : List E} {s : ℕ → E} (hcsL : cs.length = keccakOutputWords)
    (hcs : ReadsAt rd (σ (.n 4)) cs) (hp : PreOk σ s) :
    ∀ (ls : List ℕ) (b tot : ℕ), (∀ l ∈ ls, owinsOf l ≠ []) → ∀ {next : Prop} {kret : List E → Prop},
      Stmt.HoldsList C rd σ (owinLanesT ls b tot).1 next kret →
      σ (.n (owinLanesT ls b tot).2.2) = σ (.n tot) +
        (ls.map fun l ↦ σ (.n (outLaneV l)) * ((owinsOf l).map (owTerm cs s)).sum).sum ∧ next
  | [], b, tot, _, next, kret, h => by simpa [owinLanesT, Stmt.HoldsList] using h
  | l :: ls, b, tot, hne, next, kret, h => by
    obtain ⟨k, ks, hks⟩ : ∃ k ks, owinsOf l = k :: ks := by
      cases h' : owinsOf l with
      | nil => exact absurd h' (hne l (by simp))
      | cons k ks => exact ⟨k, ks, rfl⟩
    simp only [owinLanesT, holdsList_append] at h ⊢
    rw [hks] at h ⊢
    obtain ⟨hw, h⟩ := vkOwinT_holds0 hcsL hcs hp (fun k' hk' ↦ owinsOf_lt (l := l) (hks ▸ hk')) h
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
    obtain ⟨em, ea, h⟩ := h
    obtain ⟨hrest, hn⟩ := owinLanesT_holds hcsL hcs hp ls _ _ (fun l' hl' ↦ hne l' (by simp [hl'])) h
    refine ⟨?_, hn⟩
    rw [hrest, ea, em, hw]
    simp only [List.map_cons, List.sum_cons, hks]
    ring

/-! ## The byte prefixes -/

theorem byteT_noRet (b j : ℕ) : Stmt.noRetList (byteT b j) = true := by
  simp only [byteT, Stmt.noRetList, Stmt.noRet, Bool.true_and]
  exact noRetList_flatten_map _ (fun _ ↦ rfl) _

/-- **A byte by Horner**: `Σ_(u < 8) x^u·s_(8j + u)` at `b + 28`. -/
theorem byteT_holds {s : ℕ → E} (hs : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (s z)) {b j : ℕ}
    (hj : j < 8) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (byteT b j) next kret) :
    σ (.n (b + 28)) = ∑ u ∈ range 8, gen ^ u * s (8 * j + u) ∧ next := by
  rw [byteT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l0, h⟩ := h
  obtain ⟨hall, hn⟩ := (holdsList_range_flatten _ _ (fun _ ↦ rfl) _ _).1 h
  have acc : ∀ m ≤ 7, σ (.n (b + 4 * m)) = ∑ u ∈ range (m + 1), gen ^ (m - u) * s (8 * j + 7 - u) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using loadHolds_unique l0 (hs _ (by omega))
    | succ m ih =>
      intro hm
      have hb := hall m (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hb
      obtain ⟨ec, em, el, ea⟩ := hb
      have h1 : ∑ u ∈ range (m + 1), gen ^ (m + 1 - u) * s (8 * j + 7 - u) =
          (∑ u ∈ range (m + 1), gen ^ (m - u) * s (8 * j + 7 - u)) * gen := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have := Finset.mem_range.1 hu
        rw [show m + 1 - u = (m - u) + 1 by omega, pow_succ]
        ring
      rw [show b + 4 * (m + 1) = b + 4 * m + 1 + 3 by ring, ea, em, ec, word_gen,
        show b + 4 * m + 1 - 1 = b + 4 * m by omega, ih (by omega),
        loadHolds_unique el (hs _ (by omega)), Finset.sum_range_succ _ (m + 1), h1,
        show 8 * j + 7 - (m + 1) = 8 * j + 6 - m by omega, Nat.sub_self, pow_zero, one_mul]
  refine ⟨?_, hn⟩
  rw [show b + 28 = b + 4 * 7 by ring, acc 7 le_rfl,
    ← Finset.sum_range_reflect (fun u ↦ gen ^ u * s (8 * j + u)) 8]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have := Finset.mem_range.1 hu
  rw [show 8 - 1 - u = 7 - u by omega, show 8 * j + 7 - u = 8 * j + (7 - u) by omega]

theorem pre_succ (s : ℕ → E) (k : ℕ) :
    pre s (k + 1) = pre s k + gen ^ (8 * k) * ∑ u ∈ range 8, gen ^ u * s (8 * k + u) := by
  rw [pre, pre, show 8 * (k + 1) = 8 * k + 8 by ring, Finset.sum_range_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [pow_add]; ring

theorem word_g8 (i : ℕ) (hi : i < 7) : word (2 ^ (8 * (i + 1))) 0 = gen ^ (8 * (i + 1)) :=
  word_two_pow (by omega)

/-- **The byte prefixes**. -/
theorem prefixT_holds {s : ℕ → E} (hs : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (s z))
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ prefixT next kret) :
    PreOk σ s ∧ next := by
  rw [prefixT, holdsList_append, holdsList_append] at h
  obtain ⟨hb0, h⟩ := byteT_holds hs (b := 2637) (j := 0) (by omega) h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e66, h⟩ := h
  obtain ⟨hall, hn⟩ := (holdsList_range_flatten _ _ (fun i ↦ by
    rw [noRetList_append, byteT_noRet]; rfl) _ _).1 h
  refine ⟨?_, hn⟩
  have step : ∀ i < 7, σ (.n (prefixV (i + 1 + 1))) = σ (.n (prefixV (i + 1))) +
      gen ^ (8 * (i + 1)) * ∑ u ∈ range 8, gen ^ u * s (8 * (i + 1) + u) := by
    intro i hi
    have hb := hall i hi
    rw [holdsList_append] at hb
    obtain ⟨hy, hb⟩ := byteT_holds hs (by omega) hb
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at hb
    obtain ⟨ec, em, ea, -⟩ := hb
    rw [show prefixV (i + 1 + 1) = 2667 + 32 * i + 31 by simp [prefixV]; omega, ea, em, ec, hy,
      word_g8 i hi]
    ring
  intro k hk1 hk8
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [show prefixV (0 + 1) = 2666 from rfl, e66, show (2665 : ℕ) = 2637 + 28 from rfl, hb0,
        pre_succ, pre_zero, zero_add, Nat.mul_zero, pow_zero, one_mul]
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [step i (by omega), ih (by omega) (by omega), pre_succ s (i + 1)]

/-! ## Lanes -/

/-- **The inputs' lane weights.** -/
theorem inLanesT_holds {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (inLanesT 1066 1067 1068) next kret) :
    (∀ l < 25, σ (.n (inLaneV l)) = σ (.n 1066) * σ (.n (vkSlotW l)) +
      σ (.n 1067) * σ (.n (vkSlotW (25 + l)))) ∧ next := by
  obtain ⟨hall, hn⟩ := (holdsList_range_flatten _ _ (fun _ ↦ rfl) _ _).1 h
  refine ⟨fun l hl ↦ ?_, hn⟩
  have hb := hall l hl
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hb
  obtain ⟨e0, e1, e2, e3⟩ := hb
  rw [inLaneV, show 1071 + 4 * l = 1068 + 4 * l + 3 by ring, e3, e2, e1, e0]

/-- **The committed outputs' lanes**: each lane's weight, and their sum against the word weights. -/
theorem outLanesT_holds {cs : List E} (hcsL : cs.length = keccakOutputWords)
    (hcs : ReadsAt rd (σ (.n 4)) cs) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ outLanesT next kret) :
    (∀ l < 25, σ (.n (outLaneV l)) = σ (.n 2893) * σ (.n (vkSlotW (25 + l)))) ∧
      σ (.n 3018) = ∑ l ∈ range 25, σ (.n (outLaneV l)) * cs.getD l 0 ∧ next := by
  rw [outLanesT, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e95, e96, l97, e98, h⟩ := h
  obtain ⟨hall, hn⟩ := (holdsList_range_flatten _ _ (fun _ ↦ rfl) _ _).1 h
  have hld : ∀ {w v : ℕ}, w < 25 → LoadHolds rd (σ (.n 4)) w (σ (.n v)) → σ (.n v) = cs.getD w 0 :=
    fun {w v} hw hl ↦ by
      rw [List.getD_eq_getElem _ _ (by rw [hcsL]; exact Nat.lt_of_lt_of_le hw (by decide))]
      exact loadHolds_unique hl (hcs w (by rw [hcsL]; exact Nat.lt_of_lt_of_le hw (by decide)))
  have hlane : ∀ l < 25, σ (.n (outLaneV l)) = σ (.n 2893) * σ (.n (vkSlotW (25 + l))) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [show outLaneV 0 = 2896 from rfl, e96, e95]
    · have hb := hall (l - 1) (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hb
      obtain ⟨e0, e1, -⟩ := hb
      rw [show outLaneV l = 2899 + 5 * (l - 1) + 1 by simp [outLaneV, show l ≠ 0 by omega]; omega,
        e1, e0,
        show 26 + (l - 1) = 25 + l by omega]
  have acc : ∀ i < 24, σ (.n (2899 + 5 * i + 4)) =
      ∑ l ∈ range (i + 2), σ (.n (outLaneV l)) * cs.getD l 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      have hb := hall 0 (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true, ↓reduceIte] at hb
      obtain ⟨e0, e1, l2, e3, e4⟩ := hb
      rw [e4, e3, e98, hld (by omega) l97, hld (by omega) l2, Finset.sum_range_succ,
        Finset.sum_range_one, show outLaneV 0 = 2896 from rfl, show outLaneV 1 = 2900 from rfl,
        e96, e1]
    | succ i ih =>
      intro hi
      have hb := hall (i + 1) hi
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true,
        show i + 1 ≠ 0 by omega, ↓reduceIte] at hb
      obtain ⟨e0, e1, l2, e3, e4⟩ := hb
      rw [show 2899 + 5 * (i + 1) - 1 = 2899 + 5 * i + 4 by omega] at e4
      rw [e4, ih (by omega), e3, hld (by omega) l2, Finset.sum_range_succ _ (i + 2),
        show outLaneV (i + 2) = 2899 + 5 * (i + 1) + 1 by simp [outLaneV]; omega, e1]
  refine ⟨hlane, ?_, hn⟩
  rw [show (3018 : ℕ) = 2899 + 5 * 23 + 4 from rfl, acc 23 (by omega)]

/-! ## The input words -/

/-- **The flags**: `Σ_(v < N_FLAGS) es_v·s_v`. -/
theorem flagsT_holds {es : List E} {s : ℕ → E} (hesL : es.length = keccakInputWords)
    (hes : ReadsAt rd (σ (.n 4) * gen ^ keccakOutputWords) es)
    (hs : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (s z)) {b : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (flagsT b) next kret) :
    σ (.n (flagsV b)) = ∑ v ∈ range keccakFlagCount, es.getD v 0 * s v ∧ next := by
  have hld : ∀ {v x : ℕ}, v < keccakFlagCount →
      LoadHolds rd (σ (.n 4)) (outWords + v) (σ (.n x)) → σ (.n x) = es.getD v 0 := fun {v x} hv hl ↦ by
    have := hes v (by rw [hesL]; exact Nat.lt_of_lt_of_le hv (by decide))
    rw [loadHolds_mul_gen_pow] at this
    rw [List.getD_eq_getElem _ _ (by rw [hesL]; exact Nat.lt_of_lt_of_le hv (by decide))]
    rw [show keccakOutputWords = outWords by decide] at this
    exact loadHolds_unique hl this
  rw [flagsT, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l0, s0, m0, h⟩ := h
  obtain ⟨hall, hn⟩ := (holdsList_range_flatten _ _ (fun _ ↦ rfl) _ _).1 h
  have acc : ∀ i < nFlags - 1, σ (.n (b + 3 + 4 * i + 3)) =
      ∑ v ∈ range (i + 2), es.getD v 0 * s v := by
    intro i
    induction i with
    | zero =>
      intro _
      have hb := hall 0 (by decide)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true, ↓reduceIte] at hb
      obtain ⟨l1, s1, e2, e3⟩ := hb
      rw [e3, e2, m0, hld (v := 0) (by decide) (by simpa using l0),
        loadHolds_unique s0 (hs 0 (by omega)), hld (v := 1) (by decide) (by simpa using l1),
        loadHolds_unique s1 (hs _ (by omega))]
      simp [Finset.sum_range_succ]
    | succ i ih =>
      intro hi
      have hb := hall (i + 1) hi
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true,
        show i + 1 ≠ 0 by omega, ↓reduceIte] at hb
      obtain ⟨l1, s1, e2, e3⟩ := hb
      rw [show b + 3 + 4 * (i + 1) - 1 = b + 3 + 4 * i + 3 by omega] at e3
      have hnf : nFlags = 30 := rfl
      rw [hnf] at hi
      rw [e3, ih (by omega), e2, hld (v := i + 2) (by simp [keccakFlagCount]; omega)
        (by rw [show outWords + (i + 2) = outWords + (i + 1) + 1 by ring]; exact l1),
        loadHolds_unique s1 (hs _ (by omega)), Finset.sum_range_succ _ (i + 2)]
  refine ⟨?_, hn⟩
  rw [flagsV, show nFlags = 30 from rfl, show b + 2 + 4 * (30 - 1) = b + 3 + 4 * 28 + 3 by ring,
    acc 28 (by decide)]
  rfl

/-- An input window entry's term: its word's weight times its slot's weight. -/
def iwTerm (es : List E) (σ : Val) (e : ℕ) : E :=
  es.getD (iwinWord.getD e 0) 0 * σ (.n (vkSlotW (iwinSlot.getD e 0)))

theorem iwin_fields : (∀ e < iwinWord.length, iwinWord.getD e 0 < keccakInputWords) ∧
    ∀ g < iwinFrom.length, iwinStart.getD g 0 < iwinStart.getD (g + 1) 0 ∧
      iwinStart.getD (g + 1) 0 ≤ iwinWord.length ∧
      (iwinFrom.getD g 0 = 0 ∨ 8 ≤ iwinFrom.getD g 0) ∧ iwinFrom.getD g 0 ≤ 64 ∧
      8 ≤ iwinEnd.getD g 0 ∧ iwinEnd.getD g 0 ≤ 64 := by
  decide +kernel

theorem es_load {es : List E} (hesL : es.length = keccakInputWords)
    (hes : ReadsAt rd (σ (.n 4) * gen ^ keccakOutputWords) es) {v x : ℕ} (hv : v < keccakInputWords)
    (hl : LoadHolds rd (σ (.n 4)) (outWords + v) (σ (.n x))) : σ (.n x) = es.getD v 0 := by
  have := hes v (by omega)
  rw [loadHolds_mul_gen_pow, show keccakOutputWords = outWords by decide] at this
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact loadHolds_unique hl this

/-- **A group's coefficient** onto the running sum `t`. -/
theorem coefT_holds {es : List E} (hesL : es.length = keccakInputWords)
    (hes : ReadsAt rd (σ (.n 4) * gen ^ keccakOutputWords) es) :
    ∀ (xs : List ℕ) (b t : ℕ), (∀ e ∈ xs, e < iwinWord.length) → ∀ {next : Prop} {kret : List E → Prop},
      Stmt.HoldsList C rd σ (coefT xs b (some t)).1 next kret →
      σ (.n (coefT xs b (some t)).2.2) = σ (.n t) + (xs.map (iwTerm es σ)).sum ∧ next
  | [], b, t, _, next, kret, h => by simpa [coefT, Stmt.HoldsList] using h
  | e :: xs, b, t, hxs, next, kret, h => by
    have he := hxs e (by simp)
    simp only [coefT, holdsList_append] at h ⊢
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
    obtain ⟨l0, m1, h⟩ := h
    obtain ⟨ea, h⟩ := addOpt_some_holds h
    obtain ⟨hrest, hn⟩ := coefT_holds hesL hes xs _ _ (fun e' he' ↦ hxs e' (by simp [he'])) h
    refine ⟨?_, hn⟩
    rw [hrest, ea, m1, es_load hesL hes (iwin_fields.1 e he) l0, List.map_cons, List.sum_cons, iwTerm]
    ring

theorem coefT_holds0 {es : List E} (hesL : es.length = keccakInputWords)
    (hes : ReadsAt rd (σ (.n 4) * gen ^ keccakOutputWords) es) {e : ℕ} {xs : List ℕ} {b : ℕ}
    (hxs : ∀ e' ∈ e :: xs, e' < iwinWord.length) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (coefT (e :: xs) b none).1 next kret) :
    σ (.n (coefT (e :: xs) b none).2.2) = ((e :: xs).map (iwTerm es σ)).sum ∧ next := by
  have he := hxs e (by simp)
  simp only [coefT, holdsList_append, addOpt] at h ⊢
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l0, m1, h⟩ := h
  obtain ⟨hrest, hn⟩ := coefT_holds hesL hes xs _ _ (fun e' he' ↦ hxs e' (by simp [he'])) h
  refine ⟨?_, hn⟩
  rw [hrest, m1, es_load hesL hes (iwin_fields.1 e he) l0, List.map_cons, List.sum_cons, iwTerm]

/-- A group's entries. -/
def grpOf (g : ℕ) : List ℕ :=
  List.range' (iwinStart.getD g 0) (iwinStart.getD (g + 1) 0 - iwinStart.getD g 0)

/-- **The input window groups** onto the running sum `acc`. -/
theorem iwinT_holds {es : List E} {s : ℕ → E} (hesL : es.length = keccakInputWords)
    (hes : ReadsAt rd (σ (.n 4) * gen ^ keccakOutputWords) es) (hp : PreOk σ s) :
    ∀ (gs : List ℕ) (b acc : ℕ), (∀ g ∈ gs, g < iwinFrom.length) → ∀ {next : Prop} {kret : List E → Prop},
      Stmt.HoldsList C rd σ (iwinT gs b acc).1 next kret →
      σ (.n (iwinT gs b acc).2.2) = σ (.n acc) + (gs.map fun g ↦ ((grpOf g).map (iwTerm es σ)).sum *
        word (iwinScale.getD g 0) 0 *
        (pre s (iwinEnd.getD g 0 / 8) + pre s (iwinFrom.getD g 0 / 8))).sum ∧ next
  | [], b, acc, _, next, kret, h => by simpa [iwinT, Stmt.HoldsList] using h
  | g :: gs, b, acc, hgs, next, kret, h => by
    have hg := hgs g (by simp)
    obtain ⟨hlt, hle, hfr, hfr', hen, hen'⟩ := iwin_fields.2 g hg
    obtain ⟨e, xs, hgrp⟩ : ∃ e xs, grpOf g = e :: xs := by
      cases h' : grpOf g with
      | nil =>
        have := congrArg List.length h'
        simp only [grpOf, List.length_range', List.length_nil] at this
        omega
      | cons e xs => exact ⟨e, xs, rfl⟩
    have hmem : ∀ e' ∈ e :: xs, e' < iwinWord.length := by
      intro e' he'
      rw [← hgrp, grpOf] at he'
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 he'
      omega
    simp only [iwinT, holdsList_append] at h ⊢
    rw [show List.range' (iwinStart.getD g 0) (iwinStart.getD (g + 1) 0 - iwinStart.getD g 0) =
      e :: xs from hgrp] at h ⊢
    obtain ⟨hc, h⟩ := coefT_holds0 hesL hes hmem h
    obtain ⟨hr, h⟩ := runT_holds hp hfr hfr' hen hen' h
    obtain ⟨hsc, h⟩ := scaleT_holds h
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
    obtain ⟨em, ea, h⟩ := h
    obtain ⟨hrest, hn⟩ := iwinT_holds hesL hes hp gs _ _ (fun g' hg' ↦ hgs g' (by simp [hg'])) h
    refine ⟨?_, hn⟩
    rw [hrest, ea, em, hsc, hr, hc]
    simp only [List.map_cons, List.sum_cons, hgrp]
    ring

set_option maxRecDepth 100000 in
theorem word_g64 : word 27 0 = gen ^ 64 := by
  rw [word_eOfNat, gen_pow_eq_ofK, ← gpowK_eq (by unfold u128Bound; omega)]
  show ofK (K.ofBits 27) = ofK (gpowK 64)
  congr 1

theorem slot_fields : (∀ e < iwinWord.length, iwinSlot.getD e 0 < slotsUsed) ∧
    flagSlotG < slotsUsed ∧ 25 + 25 ≤ slotsUsed ∧ flagSlotG = flagSlot := by
  decide +kernel

theorem readsAt_unique {p : E} {xs ys : List E} (hx : ReadsAt rd p xs) (hy : ReadsAt rd p ys)
    (hl : xs.length = ys.length) : xs = ys :=
  List.ext_getElem hl fun k h1 h2 ↦ loadHolds_unique (hx k h1) (hy k h2)

/-- The final check's statements up to the checked value `3337`. -/
def vkFinA : List Stmt :=
  eqfT (.n 683) 0 6 slotsUsed 930 ⧺
  [.atom (.mul (.n 1063) (.n 670) (.n 12))] ⧺ eqfLevel0T (.n 1063) 0 1064 ⧺ inLanesT 1066 1067 1068 ⧺
  [.atom (.load (.n 1168) (.n 69) 268)] ⧺
  (List.range 64).map (fun z ↦ .atom (.load (.n (1169 + z)) (.n 8) z)) ⧺
  foldT (fun j ↦ 1169 + j) 1233 (.n 1168) ⧺
  eqfT (.n 7) 0 4 16 2331 ⧺
  dotLoadsT ((List.range 16).map (eqfVal 2331 4 16 3)) (.n 69) 270 2372 ⧺
  [.atom (.load (.n 2419) (.n 682) 3), .atom (.mul (.n 2420) (.n 2418) (.n 2419)),
    .atom (.load (.n 2421) (.n 69) 267)] ⧺
  (formAll (.n 2421) vkSh inLaneV 2422).1 ⧺
  [.atom (.mul (.n 2636) (.n 2420) (.n (formAll (.n 2421) vkSh inLaneV 2422).2.2))] ⧺
  prefixT ⧺ eqfLevel0T (.n 59) 0 2891 ⧺ outLanesT ⧺ totalT.1 ⧺ inputsT.1 ⧺
  [.atom (.load (.n 3332) (.n 682) 4), .atom (.mul (.n 3333) (.n 3332) (.n 636)),
    .atom (.mul (.n 3334) (.n 636) (.n inputsT.2.2)),
    .atom (.add (.n 3335) (.n totalT.2.2) (.n 3334)), .atom (.mul (.n 3336) (.n 3333) (.n 3335)),
    .atom (.add (.n 3337) (.n 2636) (.n 3336))]

/-- The check and the return. -/
def vkFinTail : List Stmt :=
  [.atom (.assertEq (.n 3337) (.n 689)), .atom (.copy (.n 3338) (.n 929)),
    .atom (.const (.n 3339) (word 27 0)), .atom (.mul (.n 3340) (.n 688) (.n 3339)),
    .atom (.copy (.n 3341) (.n 3340)), .ret [.n 3338, .n 3341]]

theorem vkFinT_split : vkFinT = vkFinA ⧺ vkFinTail := by
  simp only [vkFinT, vkFinA, vkFinTail, List.append_assoc, List.cons_append, List.nil_append]

/-- **The final check's value** `3337`, on the slot point `sp` at `683`, the last claim `c`, the
slices `s` at `slices`, the pack's coordinates `zA` at `z_vals`, the segment `r0` at `59`. -/
theorem vkFinA_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h12 : σ (.n 12) = gen ^ (τ - 4))
    {sp : List E} (hspL : sp.length = 6) (hsp : ReadsAt rd (σ (.n 683)) sp) {c : KeccakClaim}
    (hcr : ClaimRec rd ((0 : ℕ) = 1) (σ (.n 69) * gen ^ (22 * 12)) c (τ - 3))
    (h670 : ReadsAt rd (σ (.n 670)) c.point) {s : ℕ → E}
    (hs : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (s z)) {zA : List E} (hzAL : zA.length = 4)
    (hzA : ReadsAt rd (σ (.n 7)) zA) {r0 : E} (hr0 : LoadHolds rd (σ (.n 59)) 0 r0)
    {cs es : List E} (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n 4)) cs)
    (hesL : es.length = keccakInputWords) (hes : ReadsAt rd (σ (.n 4) * gen ^ keccakOutputWords) es)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkFinA next kret) :
    ∃ (lanes loc : List E), lanes.length = 25 ∧ loc.length = 11 ∧
      c.weights = laterWeights lanes (eqKernel (loc.take 6)) ∧
      LoadHolds rd (σ (.n 682)) 3 (σ (.n 2419)) ∧ LoadHolds rd (σ (.n 682)) 4 (σ (.n 3332)) ∧
      σ (.n 3337) = (∑ i ∈ range 16, eqAt zA i * c.mu.getD i 0) * σ (.n 2419) *
          formVal (fun l ↦ (1 + c.point.getD (τ - 4) 0) * eqAt sp l +
            c.point.getD (τ - 4) 0 * eqAt sp (25 + l)) (kLane lanes)
            (fun ρ ↦ ∑ z ∈ range 64, s z * eqAt (loc.take 6) ((z + ρ) % 64)) +
        σ (.n 3332) * σ (.n 636) *
          (((∑ l ∈ range 25, (1 + r0) * eqAt sp (25 + l) * cs.getD l 0) * pre s 8 +
            (owinLanes.map fun l ↦ (1 + r0) * eqAt sp (25 + l) *
              ((owinsOf l).map (owTerm cs s)).sum).sum) +
          σ (.n 636) * (eqAt sp flagSlot * ∑ v ∈ range keccakFlagCount, es.getD v 0 * s v +
            ((List.range iwinFrom.length).map fun g ↦ ((grpOf g).map fun e ↦
              es.getD (iwinWord.getD e 0) 0 * eqAt sp (iwinSlot.getD e 0)).sum *
              word (iwinScale.getD g 0) 0 *
              (pre s (iwinEnd.getD g 0 / 8) + pre s (iwinFrom.getD g 0 / 8))).sum)) ∧ next := by
  obtain ⟨hmuL, hptL, -, -, hmus, -, lp, lanes, hlp, hlanes, hlen, hrest⟩ := hcr
  obtain ⟨lc, fl, loc, hlc, hlocL, hloc, -, -, hw⟩ := hrest
  replace hlocL : loc.length = 11 := hlocL
  have hrec : ∀ {k : ℕ} {v : E}, LoadHolds rd (σ (.n 69) * gen ^ (22 * 12)) k v →
      LoadHolds rd (σ (.n 69)) (264 + k) v := fun {k v} h ↦ by
    have := (loadHolds_mul_gen_pow rd _ _ _ _).1 h
    rwa [show 22 * 12 + k = 264 + k from rfl] at this
  rw [vkFinA] at h
  simp only [holdsList_append] at h
  -- the slot's weights
  obtain ⟨⟨rs, hrsL, hrsR, hslot⟩, h⟩ := eqfT_holds (by norm_num) (by norm_num) (by decide)
    (by decide) h
  have hrs : rs = sp := readsAt_unique (fun k hk ↦ by simpa using hrsR k hk) hsp (by omega)
  subst hrs
  have hW : ∀ j < slotsUsed, σ (.n (vkSlotW j)) = eqAt rs j := fun j hj ↦ hslot j hj
  -- the last claim's segment weights
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e1063, h⟩ := h
  obtain ⟨⟨l1064, hseg⟩, h⟩ := eqfLevel0T_holds h
  have hr : σ (.n 1064) = c.point.getD (τ - 4) 0 := by
    rw [e1063, h12, loadHolds_mul_gen_pow, Nat.add_zero] at l1064
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique l1064 (h670 _ (by omega))
  -- the inputs' lane weights
  obtain ⟨hin, h⟩ := inLanesT_holds h
  -- the slices and their shifts
  obtain ⟨l1168, h⟩ := h
  obtain ⟨hsl, h⟩ := (holdsList_map_atoms 64 _ _ _).1 h
  have hsrc : ∀ j < 64, σ (.n (1169 + j)) = s j := fun j hj ↦
    loadHolds_unique (show LoadHolds rd (σ (.n 8)) j (σ (.n (1169 + j))) from hsl j hj) (hs j hj)
  have hlc' : σ (.n 1168) = lc := by
    have := hrec hlc
    rw [show 264 + 4 = 268 from rfl] at this
    exact loadHolds_unique l1168 this
  obtain ⟨hsh, h⟩ := foldT_holds (A := loc.take 6) (S := s) (by simp [hlocL])
    (fun t ht v hv ↦ by
      rw [hlc'] at hv
      rw [List.getD_eq_getElem _ _ (by simp [hlocL]; omega), List.getElem_take]
      exact loadHolds_unique hv (hloc t (by omega))) hsrc h
  -- `μ(z)`
  obtain ⟨⟨rs2, hrs2L, hrs2R, hlow⟩, h⟩ := eqfT_holds (by norm_num) (by norm_num) (by decide)
    (by decide) h
  have hrs2 : rs2 = zA := readsAt_unique (fun k hk ↦ by simpa using hrs2R k hk) hzA (by omega)
  rw [hrs2] at hlow
  obtain ⟨hmu, h⟩ := dotLoadsT_holds (P := fun k ↦ c.mu.getD k 0) (fun k hk v hv ↦ by
    simp only [List.length_map, List.length_range] at hk
    exact loadHolds_unique hv (by simpa [Nat.add_comm] using hrec (hmus k (by simp [pack]; omega))))
    (by simp) h
  obtain ⟨l2419, e2420, l2421, h⟩ := h
  have hlp' : σ (.n 2421) = lp := by
    have := hrec hlp
    rw [show 264 + 3 = 267 from rfl] at this
    exact loadHolds_unique l2421 this
  -- `keccak_form`
  obtain ⟨hform, h⟩ := formAll_holds (lp := .n 2421) (sh := vkSh) (f := inLaneV) (B := 2422)
    (by rw [hlp']; exact hlanes) hlen h
  obtain ⟨e2636, h⟩ := h
  -- the prefixes, the segment, the committed outputs
  obtain ⟨hpre, h⟩ := prefixT_holds hs h
  obtain ⟨⟨l2891, hseg2⟩, h⟩ := eqfLevel0T_holds h
  obtain ⟨hol, h3018, h⟩ := outLanesT_holds hcsL hcs h
  simp only [totalT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e3019, h⟩ := h
  obtain ⟨htot, h⟩ := owinLanesT_holds hcsL hcs hpre owinLanes 3020 3019
    (fun l hl ↦ by have := (List.mem_filter.1 hl).2; simpa using this) h
  -- the input words
  simp only [inputsT, holdsList_append] at h
  obtain ⟨hfl, h⟩ := flagsT_holds hesL hes hs h
  obtain ⟨e3226, h⟩ := h
  obtain ⟨hinp, h⟩ := iwinT_holds hesL hes hpre (List.range iwinFrom.length) 3227 3226
    (fun g hg ↦ List.mem_range.1 hg) h
  obtain ⟨l3332, e3333, e3334, e3335, e3336, e3337, hn⟩ := h
  have hsf := slot_fields
  -- `μ(z)`
  have hA : σ (.n 2418) = ∑ i ∈ range 16, eqAt zA i * c.mu.getD i 0 := by
    rw [show (2418 : ℕ) = dotLoadsV 2372 ((List.range 16).map (eqfVal 2331 4 16 3)).length from rfl,
      hmu, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]
    exact congrArg (· * _) (hlow i hi')
  -- `keccak_form`
  have hr1 : σ (.n 1066) = 1 + c.point.getD (τ - 4) 0 := by
    have := hseg 0 (by norm_num); simp only [Nat.add_zero] at this
    rw [this, hr]; simp [eqAt]
  have hr2 : σ (.n 1067) = c.point.getD (τ - 4) 0 := by
    have := hseg 1 (by norm_num)
    rw [this, hr]; simp [eqAt]
  have hB : σ (.n (formAll (.n 2421) vkSh inLaneV 2422).2.2) =
      formVal (fun l ↦ (1 + c.point.getD (τ - 4) 0) * eqAt rs l +
        c.point.getD (τ - 4) 0 * eqAt rs (25 + l)) (kLane lanes)
        (fun ρ ↦ ∑ z ∈ range 64, s z * eqAt (loc.take 6) ((z + ρ) % 64)) := by
    rw [hform]
    refine vk_formVal_congr (fun l hl ↦ ?_) (fun l hl ↦ ⟨?_, ?_⟩)
    · rw [hin l hl, hr1, hr2, hW l (by omega), hW (25 + l) (by omega)]
    · exact hsh _ (vk_rho_used l hl).1
    · exact hsh _ (vk_rho_used l hl).2
  -- the committed outputs
  have hr0' : σ (.n 2891) = r0 := loadHolds_unique l2891 hr0
  have h2893 : σ (.n 2893) = 1 + r0 := by
    have := hseg2 0 (by norm_num); simp only [Nat.add_zero] at this
    rw [this, hr0']; simp [eqAt]
  have hOL : ∀ l < 25, σ (.n (outLaneV l)) = (1 + r0) * eqAt rs (25 + l) := fun l hl ↦ by
    rw [hol l hl, h2893, hW _ (by omega)]
  have hC : σ (.n (owinLanesT owinLanes 3020 3019).2.2) = (∑ l ∈ range 25, (1 + r0) * eqAt rs (25 + l) * cs.getD l 0) *
      pre s 8 + (owinLanes.map fun l ↦ (1 + r0) * eqAt rs (25 + l) *
        ((owinsOf l).map (owTerm cs s)).sum).sum := by
    rw [htot, e3019, h3018,
      hpre 8 (by norm_num) le_rfl]
    refine congrArg₂ (· + ·) ?_ (congrArg List.sum (List.map_congr_left fun l hl ↦ ?_))
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l hl ↦ by rw [hOL l (Finset.mem_range.1 hl)]
    · rw [hOL l (by have := (List.mem_filter.1 hl).1; simpa using this)]
  -- the input words
  have hD : σ (.n (iwinT (List.range iwinFrom.length) 3227 3226).2.2) = eqAt rs flagSlot * ∑ v ∈ range keccakFlagCount, es.getD v 0 * s v +
      ((List.range iwinFrom.length).map fun g ↦ ((grpOf g).map fun e ↦
        es.getD (iwinWord.getD e 0) 0 * eqAt rs (iwinSlot.getD e 0)).sum *
        word (iwinScale.getD g 0) 0 *
        (pre s (iwinEnd.getD g 0 / 8) + pre s (iwinFrom.getD g 0 / 8))).sum := by
    rw [hinp, e3226,
      hfl, hW _ hsf.2.1, hsf.2.2.2]
    refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun g hg ↦ ?_))
    refine congrArg (fun x ↦ x * _ * _) (congrArg List.sum (List.map_congr_left fun e he ↦ ?_))
    have hg' := List.mem_range.1 hg
    obtain ⟨hlt, hle, -⟩ := iwin_fields.2 g hg'
    have he' : e < iwinWord.length := by
      rw [grpOf] at he
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 he
      omega
    rw [iwTerm, hW _ (hsf.1 e he')]
  refine ⟨lanes, loc, hlen, hlocL, hw, l2419, l3332, ?_, hn⟩
  rw [e3337, e3336, e3335, e3334, e3333, e2636, e2420, hA, hB, hC, hD]

/-- **The final check and the return**, on the slot point `sp` at `683`, the last claim `c`, the
slices `s` at `slices`, the pack's coordinates `zA` at `z_vals`, the segment `r0` at `59`. -/
theorem vkFinT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h12 : σ (.n 12) = gen ^ (τ - 4))
    {sp : List E} (hspL : sp.length = 6) (hsp : ReadsAt rd (σ (.n 683)) sp) {c : KeccakClaim}
    (hcr : ClaimRec rd ((0 : ℕ) = 1) (σ (.n 69) * gen ^ (22 * 12)) c (τ - 3))
    (h670 : ReadsAt rd (σ (.n 670)) c.point) {s : ℕ → E}
    (hs : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (s z)) {zA : List E} (hzAL : zA.length = 4)
    (hzA : ReadsAt rd (σ (.n 7)) zA) {r0 : E} (hr0 : LoadHolds rd (σ (.n 59)) 0 r0)
    {cs es : List E} (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n 4)) cs)
    (hesL : es.length = keccakInputWords) (hes : ReadsAt rd (σ (.n 4) * gen ^ keccakOutputWords) es)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkFinT next kret) :
    ∃ (lanes loc : List E), lanes.length = 25 ∧ loc.length = 11 ∧
      c.weights = laterWeights lanes (eqKernel (loc.take 6)) ∧
      LoadHolds rd (σ (.n 682)) 3 (σ (.n 2419)) ∧ LoadHolds rd (σ (.n 682)) 4 (σ (.n 3332)) ∧
      σ (.n 689) = (∑ i ∈ range 16, eqAt zA i * c.mu.getD i 0) * σ (.n 2419) *
          formVal (fun l ↦ (1 + c.point.getD (τ - 4) 0) * eqAt sp l +
            c.point.getD (τ - 4) 0 * eqAt sp (25 + l)) (kLane lanes)
            (fun ρ ↦ ∑ z ∈ range 64, s z * eqAt (loc.take 6) ((z + ρ) % 64)) +
        σ (.n 3332) * σ (.n 636) *
          (((∑ l ∈ range 25, (1 + r0) * eqAt sp (25 + l) * cs.getD l 0) * pre s 8 +
            (owinLanes.map fun l ↦ (1 + r0) * eqAt sp (25 + l) *
              ((owinsOf l).map (owTerm cs s)).sum).sum) +
          σ (.n 636) * (eqAt sp flagSlot * ∑ v ∈ range keccakFlagCount, es.getD v 0 * s v +
            ((List.range iwinFrom.length).map fun g ↦ ((grpOf g).map fun e ↦
              es.getD (iwinWord.getD e 0) 0 * eqAt sp (iwinSlot.getD e 0)).sum *
              word (iwinScale.getD g 0) 0 *
              (pre s (iwinEnd.getD g 0 / 8) + pre s (iwinFrom.getD g 0 / 8))).sum)) ∧
      σ (.n 3338) = σ (.n 929) ∧ σ (.n 3341) = σ (.n 688) * gen ^ 64 ∧
      kret [σ (.n 3338), σ (.n 3341)] := by
  rw [vkFinT_split, holdsList_append] at h
  obtain ⟨lanes, loc, hlen, hlocL, hw, l2419, l3332, h3337, h⟩ := vkFinA_holds hτ1 hτ2 h12 hspL hsp
    hcr h670 hs hzAL hzA hr0 hcsL hcs hesL hes h
  obtain ⟨hchk, e3338, e3339, e3340, e3341, hn⟩ := h
  refine ⟨lanes, loc, hlen, hlocL, hw, l2419, l3332, ?_, e3338, ?_, by simpa [Stmt.HoldsList, Stmt.Holds] using hn⟩
  · rw [← eq_of_add_eq_zero' hchk, h3337]
  · rw [e3341, e3340, e3339, word_g64]

theorem iwinSlot_lt (e : ℕ) : iwinSlot.getD e 0 < 64 := by
  by_cases he : e < iwinSlot.length
  · exact (show ∀ e < iwinSlot.length, iwinSlot.getD e 0 < 64 by decide +kernel) e he
  · rw [List.getD_eq_default _ _ (by omega)]; omega

/-! ## The check as the specification states it -/

theorem multilinearEval_eqAt (t p : List E) (ht : t.length = 16) (hp : p.length = 4) :
    multilinearEval t p = ∑ i ∈ range 16, eqAt p i * t.getD i 0 := by
  rw [LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum 4 t p ht hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← hp, ← LeanVM.Protocol.Whir.Complete.getD_eqKernel p i (by rw [hp]; exact Finset.mem_range.1 hi), eqKernel_getD]
  simp only [hp, show i < 2 ^ 4 from Finset.mem_range.1 hi, ↓reduceIte]
  ring

theorem eqKernel1 (r : E) : (eqKernel [r]).getD 0 0 = 1 + r ∧ (eqKernel [r]).getD 1 0 = r := by
  rw [eqKernel_getD, eqKernel_getD]
  simp [eqAt]

/-- A slot row's sum against the slices, by lanes. -/
theorem slotRow_sum (τ : ℕ) (c : KeccakClaim) (first count : ℕ) (hfc : first + count ≤ 2)
    (slots : List E) (s : ℕ → E) :
    ∑ z ∈ range 64, (keccakSlotRow τ c first count slots).getD z 0 * s z =
      ∑ l ∈ range 25, (∑ m ∈ range count, (eqKernel (c.point.drop (τ - 4))).getD m 0 *
        slots.getD (25 * (first + m) + l) 0) *
        ∑ z ∈ range 64, c.weights.getD (64 * l + z) 0 * s z := by
  rw [Finset.sum_congr rfl fun z hz ↦ by
    rw [slotRow_getD τ c first count hfc slots (Finset.mem_range.1 hz), Finset.sum_mul]]
  rw [Finset.sum_comm]
  have e := sum_slotW (eqKernel (c.point.drop (τ - 4))) c.weights first count hfc
    fun o z ↦ slots.getD o 0 * s z
  rw [Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun z _ ↦ by
    rw [show slots.getD o 0 * KeccakGkr.slotW (eqKernel (c.point.drop (τ - 4))) c.weights first count o z * s z =
      KeccakGkr.slotW (eqKernel (c.point.drop (τ - 4))) c.weights first count o z * (slots.getD o 0 * s z) by ring],
    e, Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- **The check**: the specification's weights against the slices are the guest's value. -/
theorem vk_check {τ : ℕ} (hτ : 9 ≤ τ) {inst : List E} (hinst : inst.length = τ) (inputs : List E × E) {cs : List E}
    (out committed seg : E) {c : KeccakClaim} (hptL : c.point.length = τ - 3)
    (hmuL : c.mu.length = 16) {lanes loc : List E} (hlocL : loc.length = 11)
    (hw : c.weights = laterWeights lanes (eqKernel (loc.take 6))) (gamma : E) {pt : List E}
    (hpt : pt.length = τ + 6) {slices : List E} (hsl : slices.length = 64) :
    dot (vkWeights τ inst inputs (keccakFirstClaim inst [seg] (keccakOutputWeights cs, out)
        committed) c gamma pt) slices =
      (∑ i ∈ range 16, eqAt (pt.take 4) i * c.mu.getD i 0) *
          eqEval (c.point.take (τ - 4)) ((pt.take τ).drop 4) *
          formVal (fun l ↦ (1 + c.point.getD (τ - 4) 0) * eqAt (pt.drop τ) l +
            c.point.getD (τ - 4) 0 * eqAt (pt.drop τ) (25 + l)) (kLane lanes)
            (fun ρ ↦ ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + ρ) % 64)) +
        eqEval inst (pt.take τ) * gamma *
          (((∑ l ∈ range 25, (1 + seg) * eqAt (pt.drop τ) (25 + l) * cs.getD l 0) *
              pre (fun z ↦ slices.getD z 0) 8 +
            (owinLanes.map fun l ↦ (1 + seg) * eqAt (pt.drop τ) (25 + l) *
              ((owinsOf l).map (owTerm cs fun z ↦ slices.getD z 0)).sum).sum) +
          gamma * (eqAt (pt.drop τ) flagSlot *
              ∑ v ∈ range keccakFlagCount, inputs.1.getD v 0 * slices.getD v 0 +
            ((List.range iwinFrom.length).map fun g ↦ ((grpOf g).map fun e ↦
              inputs.1.getD (iwinWord.getD e 0) 0 * eqAt (pt.drop τ) (iwinSlot.getD e 0)).sum *
              word (iwinScale.getD g 0) 0 * (pre (fun z ↦ slices.getD z 0) (iwinEnd.getD g 0 / 8) +
                pre (fun z ↦ slices.getD z 0) (iwinFrom.getD g 0 / 8))).sum)) := by
  set s : ℕ → E := fun z ↦ slices.getD z 0 with hs
  set sp := pt.drop τ with hsp
  have hspL : sp.length = 6 := by simp [hsp, hpt]
  have hslot : ∀ o < 64, (eqKernel sp).getD o 0 = eqAt sp o := fun o ho ↦ by
    rw [eqKernel_getD, hspL]; simp only [show o < 2 ^ 6 by omega, ↓reduceIte]
  have hseg : c.point.drop (τ - 4) = [c.point.getD (τ - 4) 0] := by
    rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp [show τ - 4 + 1 = c.point.length by omega]
  have hfseg : (keccakFirstClaim inst [seg] (keccakOutputWeights cs, out) committed).point.drop
      (τ - 4) = [seg] := by
    simp only [keccakFirstClaim]
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_eq_nil_of_le (by simp; omega),
      List.nil_append]
  have hsplit : ∀ (A B g : E) (a b d : ℕ → E), ∑ j ∈ range 64, (A * a j + B * g * (b j + g * d j)) * s j =
      A * ∑ j ∈ range 64, a j * s j + B * g * (∑ j ∈ range 64, b j * s j + g * ∑ j ∈ range 64, d j * s j) := by
    intro A B g a b d
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlen : (vkWeights τ inst inputs (keccakFirstClaim inst [seg] (keccakOutputWeights cs, out)
      committed) c gamma pt).length = 64 := by simp [vkWeights, kBits]
  have hdot : dot (vkWeights τ inst inputs (keccakFirstClaim inst [seg] (keccakOutputWeights cs, out)
      committed) c gamma pt) slices = ∑ j ∈ range 64, (vkWeights τ inst inputs
        (keccakFirstClaim inst [seg] (keccakOutputWeights cs, out) committed) c gamma pt).getD j 0 * s j := by
    rw [dot_eq _ _ (by rw [hlen, hsl]), hlen]
  rw [hdot]
  simp only [vkWeights]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [mapRange_getD _ _ (by simpa [kBits] using hj)]]
  rw [hsplit]
  -- the inputs' row
  have hA : ∑ j ∈ range 64, (keccakSlotRow τ c 0 keccakSegments (eqKernel sp)).getD j 0 * s j =
      formVal (fun l ↦ (1 + c.point.getD (τ - 4) 0) * eqAt sp l +
        c.point.getD (τ - 4) 0 * eqAt sp (25 + l)) (kLane lanes)
        (fun ρ ↦ ∑ z ∈ range 64, s z * eqAt (loc.take 6) ((z + ρ) % 64)) := by
    rw [slotRow_sum τ c 0 keccakSegments (by decide) (eqKernel sp) s, hw]
    have h6 : (loc.take 6).length = 6 := by simp [hlocL]
    have hg := later_dot_gen (loc.take 6) lanes h6 (fun l ↦ ∑ m ∈ range keccakSegments,
      (eqKernel (c.point.drop (τ - 4))).getD m 0 * (eqKernel sp).getD (25 * (0 + m) + l) 0) s
    rw [show ∑ l ∈ range 25, (∑ m ∈ range keccakSegments, (eqKernel (c.point.drop (τ - 4))).getD m 0 *
        (eqKernel sp).getD (25 * (0 + m) + l) 0) * ∑ z ∈ range 64,
        (laterWeights lanes (eqKernel (loc.take 6))).getD (64 * l + z) 0 * s z =
      ∑ l ∈ range 25, ∑ z ∈ range 64, (∑ m ∈ range keccakSegments,
        (eqKernel (c.point.drop (τ - 4))).getD m 0 * (eqKernel sp).getD (25 * (0 + m) + l) 0) * s z *
        (laterWeights lanes (eqKernel (loc.take 6))).getD (64 * l + z) 0 from
      Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring,
      hg]
    refine vk_formVal_congr (fun l hl ↦ ?_) (fun l hl ↦ ⟨?_, ?_⟩)
    · rw [keccakSegments_eq, Finset.sum_range_succ, Finset.sum_range_one, hseg,
        (eqKernel1 _).1, (eqKernel1 _).2, hslot _ (by omega), hslot _ (by omega)]
      simp only [Nat.zero_add, Nat.mul_zero, Nat.mul_one]
    · exact Finset.sum_congr rfl fun z _ ↦ by ring
    · exact Finset.sum_congr rfl fun z _ ↦ by ring
  -- the committed outputs' row
  have hB : ∑ j ∈ range 64, (keccakSlotRow τ (keccakFirstClaim inst [seg] (keccakOutputWeights cs, out)
      committed) 1 (keccakSegments - 1) (eqKernel sp)).getD j 0 * s j =
      (∑ l ∈ range 25, (1 + seg) * eqAt sp (25 + l) * cs.getD l 0) * pre s 8 +
        (owinLanes.map fun l ↦ (1 + seg) * eqAt sp (25 + l) *
          ((owinsOf l).map (owTerm cs s)).sum).sum := by
    rw [slotRow_sum τ _ 1 (keccakSegments - 1) (by decide) (eqKernel sp) s, hfseg]
    simp only [keccakFirstClaim, show keccakSegments - 1 = 1 from rfl, Finset.sum_range_one,
      (eqKernel1 seg).1, Nat.add_zero, Nat.mul_one]
    rw [Finset.sum_congr rfl fun l hl ↦ by rw [hslot _ (by have := Finset.mem_range.1 hl; omega)],
      committed_sum cs (fun l ↦ (1 + seg) * eqAt sp (25 + l)) s]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← sum_map_range, ← (owinLanes_perm.map _).sum_eq, List.flatMap_def, List.map_flatten,
      List.sum_flatten, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun l hl ↦ ?_)
    simp only [Function.comp_apply]
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun k hk ↦ ?_)
    have hlk : owinLane.getD k 0 = l := by simpa [owinsOf] using (List.mem_filter.1 hk).2
    rw [hlk, owTerm]
    ring
  -- the input words' row
  have hC : ∑ j ∈ range 64, (keccakInputSliceWeights inputs.1 (eqKernel sp)).getD j 0 * s j =
      eqAt sp flagSlot * ∑ v ∈ range keccakFlagCount, inputs.1.getD v 0 * s v +
        ((List.range iwinFrom.length).map fun g ↦ ((grpOf g).map fun e ↦
          inputs.1.getD (iwinWord.getD e 0) 0 * eqAt sp (iwinSlot.getD e 0)).sum *
          word (iwinScale.getD g 0) 0 * (pre s (iwinEnd.getD g 0 / 8) + pre s (iwinFrom.getD g 0 / 8))).sum := by
    rw [inputs_sum, hslot _ (by decide), sum_map_range]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun g hg ↦ ?_)
    refine congrArg (fun x ↦ x * _ * _) (congrArg List.sum (List.map_congr_left fun e he ↦ ?_))
    rw [hslot _ (iwinSlot_lt e)]
  rw [hA, hB, hC, multilinearEval_eqAt _ _ hmuL (by simp; omega),
    show (pt.take τ).take 4 = pt.take 4 by rw [List.take_take, Nat.min_eq_left (by omega)]]

end
end LeanVM.Guest.B1.VerifySub
