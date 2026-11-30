module

public import X86.Pilot.PBModel
public import LeanVM.FvEntry.Node

/-!
# Claims' order: the x86 model's `lexLe` and `formal/`'s `compareBytes`

`formal/`'s `FvEntry.compareBytes` is a lawful three-way comparison of byte strings (`cmp_swap`, `cmp_eq`,
`cmp_lt_trans`), and the x86 model's `CovModel.lexLe` is "not greater" under it (`lexLe_eq`). `cmpI k` is the order
`formal/`'s `sortedFirsts` sorts indices by (by the bytes `k i`, ties by index): total, transitive, antisymmetric
(`cmpI_total`, `cmpI_trans`, `cmpI_antisymm`), and the x86 merge's `lexLe` on indices `a <= b` (`le_eq_cmpI`).
-/

@[expose] public section

namespace X86Bridge.Plan

open LeanVM.FvEntry (compareBytes)
open X86.Pilot.CovModel (lexLe)

theorem cb_cons (x y : UInt8) (xs ys : List UInt8) :
    compareBytes (x :: xs) (y :: ys) = if x < y then .lt else if y < x then .gt else compareBytes xs ys := rfl

theorem u8_eq {x y : UInt8} (h1 : ¬x.toNat < y.toNat) (h2 : ¬y.toNat < x.toNat) : x = y :=
  UInt8.toNat_inj.mp (by omega)

theorem cmp_swap : ∀ a b : List UInt8, compareBytes b a = (compareBytes a b).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    rw [cb_cons, cb_cons]
    simp only [UInt8.lt_iff_toNat_lt]
    by_cases h1 : x.toNat < y.toNat
    · rw [ite_eq_right (show ¬y.toNat < x.toNat by omega), ite_eq_left h1, ite_eq_left h1]
      rfl
    · by_cases h2 : y.toNat < x.toNat
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, cmp_swap xs ys]

theorem cmp_eq : ∀ a b : List UInt8, compareBytes a b = .eq ↔ a = b
  | [], [] => by simp [compareBytes]
  | [], _ :: _ => by simp [compareBytes]
  | _ :: _, [] => by simp [compareBytes]
  | x :: xs, y :: ys => by
    rw [cb_cons]
    simp only [UInt8.lt_iff_toNat_lt, List.cons.injEq]
    by_cases h1 : x.toNat < y.toNat
    · rw [ite_eq_left h1]
      simp only [reduceCtorEq, false_iff, not_and]
      intro hxy
      rw [hxy] at h1
      omega
    · by_cases h2 : y.toNat < x.toNat
      · rw [ite_eq_right h1, ite_eq_left h2]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hxy
        rw [hxy] at h2
        omega
      · rw [ite_eq_right h1, ite_eq_right h2, cmp_eq xs ys, u8_eq h1 h2]
        simp

theorem cmp_lt_trans : ∀ a b c : List UInt8, compareBytes a b = .lt → compareBytes b c = .lt →
    compareBytes a c = .lt
  | [], [], _, h, _ => by simp [compareBytes] at h
  | [], _ :: _, [], _, h => by simp [compareBytes] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [compareBytes] at h
  | _ :: _, _ :: _, [], _, h => by simp [compareBytes] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    rw [cb_cons] at h1 h2 ⊢
    have ht := cmp_lt_trans xs ys zs
    simp only [UInt8.lt_iff_toNat_lt] at h1 h2 ⊢
    by_cases a1 : x.toNat < y.toNat
    · by_cases b1 : y.toNat < z.toNat
      · rw [ite_eq_left (show x.toNat < z.toNat by omega)]
      · by_cases b2 : z.toNat < y.toNat
        · rw [ite_eq_right b1, ite_eq_left b2] at h2
          cases h2
        · rw [ite_eq_left (show x.toNat < z.toNat by omega)]
    · by_cases a2 : y.toNat < x.toNat
      · rw [ite_eq_right a1, ite_eq_left a2] at h1
        cases h1
      · rw [ite_eq_right a1, ite_eq_right a2] at h1
        by_cases b1 : y.toNat < z.toNat
        · rw [ite_eq_left (show x.toNat < z.toNat by omega)]
        · by_cases b2 : z.toNat < y.toNat
          · rw [ite_eq_right b1, ite_eq_left b2] at h2
            cases h2
          · rw [ite_eq_right b1, ite_eq_right b2] at h2
            rw [ite_eq_right (show ¬x.toNat < z.toNat by omega), ite_eq_right (show ¬z.toNat < x.toNat by omega)]
            exact ht h1 h2

/-- **`lexLe` is "not greater"** under `compareBytes`. -/
theorem lexLe_eq : ∀ a b : List UInt8, lexLe a b = (compareBytes a b != .gt)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    rw [cb_cons]
    simp only [lexLe, UInt8.lt_iff_toNat_lt]
    by_cases h1 : x.toNat < y.toNat
    · rw [ite_eq_left h1, ite_eq_left h1]
      rfl
    · by_cases h2 : y.toNat < x.toNat
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_right (show ¬x = y by
          intro e; rw [e] at h2; omega)]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_left (u8_eq h1 h2), lexLe_eq xs ys]

/-! ## Indices by their bytes -/

/-- The order `formal/`'s `sortedFirsts` sorts indices by: their bytes `k i`, ties by index. -/
def cmpI (k : ℕ → List UInt8) (i j : ℕ) : Bool :=
  match compareBytes (k i) (k j) with
  | .lt => true
  | .eq => decide (i ≤ j)
  | .gt => false

theorem cmpI_total (k : ℕ → List UInt8) (i j : ℕ) : (cmpI k i j || cmpI k j i) = true := by
  unfold cmpI
  rw [cmp_swap (k i) (k j)]
  cases compareBytes (k i) (k j) <;> simp [Ordering.swap]
  omega

theorem cmpI_antisymm (k : ℕ → List UInt8) (i j : ℕ) (h1 : cmpI k i j = true) (h2 : cmpI k j i = true) :
    i = j := by
  unfold cmpI at h1 h2
  rw [cmp_swap (k i) (k j)] at h2
  cases h : compareBytes (k i) (k j) <;> rw [h] at h1 h2 <;> simp [Ordering.swap] at h1 h2
  omega

theorem cmpI_trans (k : ℕ → List UInt8) (i j l : ℕ) (h1 : cmpI k i j = true) (h2 : cmpI k j l = true) :
    cmpI k i l = true := by
  unfold cmpI at *
  cases e1 : compareBytes (k i) (k j) <;> rw [e1] at h1 <;> simp at h1 <;>
    cases e2 : compareBytes (k j) (k l) <;> rw [e2] at h2 <;> simp at h2
  · rw [cmp_lt_trans _ _ _ e1 e2]
  · rw [(cmp_eq _ _).mp e2] at e1
    rw [e1]
  · rw [(cmp_eq _ _).mp e1, e2]
  · rw [(cmp_eq _ _).mp e1, (cmp_eq _ _).mp e2, (cmp_eq _ _).mpr rfl]
    simp
    omega

/-- **The x86 merge's comparison** of indices `a <= b` is `cmpI`. -/
theorem le_eq_cmpI (k : ℕ → List UInt8) {a b : ℕ} (h : a ≤ b) : lexLe (k a) (k b) = cmpI k a b := by
  rw [lexLe_eq]
  unfold cmpI
  cases compareBytes (k a) (k b) <;> simp [h]

end X86Bridge.Plan

end
