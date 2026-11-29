/-
  Aggregation.Guest.Packed.Test

  Tests of lane fields: a predicate written once over the fields of a few lanes, its meaning a
  `Bool` of those fields, compiled to a lane expression that a column check evaluates.
-/

module

public import Aggregation.Guest.Packed.Join

/-!
# Tests of lane fields

A family's predicate at a lane compares fields of a few lanes (`LNum.fld k o b`: bits `[o, o + b)`
of lane `k`), constants and their sums: equal, at most, and the connectives (`LTest`). `LTest.holds x t` is its
meaning on lanes `x`, plain `Bool` arithmetic on `fld`s, which proofs unfold; `LTest.toL t` is the
lane expression a column check evaluates (`Packed.allOne`). `LTest.toL_spec`: they agree on every
lane, when the test `fits` the width `w` (each field inside the lane and narrower than `w`, each
constant and sum below `2^(w-1)` (`LNum.bnd`), so that `LExp.le`'s comparison of the low `w - 1` bits compares them
whole). `fits` is a `Bool`, decided once per test.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- A number read at a lane: a field of lane `k`, a constant, or a sum. -/
inductive LNum where
  | fld (k o b : ℕ)
  | cst (c : ℕ)
  | add (a b : LNum)

/-- A test of lane numbers. -/
inductive LTest where
  | tt
  | eq (a b : LNum)
  | le (a b : LNum)
  | and (s t : LTest)
  | or (s t : LTest)
  | not (t : LTest)

namespace LNum

/-- Its value on lanes `x`. -/
def val (x : ℕ → ℕ) : LNum → ℕ
  | fld k o b => Packed.fld (x k) o b
  | cst c => c
  | add a b => a.val x + b.val x

/-- Its lane expression. -/
def toL : LNum → LExp
  | fld k o b => .low (.shr (.var k) o) b
  | cst c => .cst c
  | add a b => .add a.toL b.toL

/-- A bound it is below, whatever the lanes. -/
def bnd : LNum → ℕ
  | fld _ _ b => 2 ^ b
  | cst c => c + 1
  | add a b => a.bnd + b.bnd

/-- Inside a lane of `w` bits, and below `2^(w-1)`. -/
def fits (w : ℕ) : LNum → Bool
  | fld _ o b => Nat.ble (o + b) w && Nat.blt b w
  | cst c => Nat.blt c (2 ^ (w - 1))
  | add a b => a.fits w && b.fits w && Nat.ble (a.bnd + b.bnd) (2 ^ (w - 1))

end LNum

namespace LTest

/-- Its meaning on lanes `x`. -/
def holds (x : ℕ → ℕ) : LTest → Bool
  | tt => true
  | eq a b => Nat.beq (a.val x) (b.val x)
  | le a b => Nat.ble (a.val x) (b.val x)
  | and s t => s.holds x && t.holds x
  | or s t => s.holds x || t.holds x
  | not t => !t.holds x

/-- Its lane expression: `1` or `0`. -/
def toL : LTest → LExp
  | tt => .cst 1
  | eq a b => LExp.eqE a.toL b.toL
  | le a b => .le a.toL b.toL
  | and s t => .and s.toL t.toL
  | or s t => .or s.toL t.toL
  | not t => .xor t.toL (.cst 1)

/-- Every number fits a lane of `w` bits. -/
def fits (w : ℕ) : LTest → Bool
  | tt => true
  | eq a b | le a b => a.fits w && b.fits w
  | and s t | or s t => s.fits w && t.fits w
  | not t => t.fits w

/-- `s → t`. -/
def imp (s t : LTest) : LTest := or (not s) t

/-- All of `ts`. -/
def all : List LTest → LTest
  | [] => tt
  | t :: ts => and t (all ts)

/-- One of `ts`. -/
def any : List LTest → LTest
  | [] => not tt
  | t :: ts => or t (any ts)

@[simp] theorem holds_imp (x : ℕ → ℕ) (s t : LTest) : (imp s t).holds x = (!s.holds x || t.holds x) := rfl

@[simp] theorem fits_imp (w : ℕ) (s t : LTest) : (imp s t).fits w = (s.fits w && t.fits w) := rfl

theorem holds_all (x : ℕ → ℕ) : ∀ ts : List LTest, (all ts).holds x = true ↔ ∀ t ∈ ts, t.holds x = true
  | [] => by simp [all, holds]
  | t :: ts => by simp [all, holds, holds_all x ts]

theorem holds_any (x : ℕ → ℕ) : ∀ ts : List LTest, (any ts).holds x = true ↔ ∃ t ∈ ts, t.holds x = true
  | [] => by simp [any, holds]
  | t :: ts => by simp [any, holds, holds_any x ts]

theorem fits_all (w : ℕ) : ∀ ts : List LTest, (all ts).fits w = true ↔ ∀ t ∈ ts, t.fits w = true
  | [] => by simp [all, fits]
  | t :: ts => by simp [all, fits, fits_all w ts]

theorem fits_any (w : ℕ) : ∀ ts : List LTest, (any ts).fits w = true ↔ ∀ t ∈ ts, t.fits w = true
  | [] => by simp [any, fits]
  | t :: ts => by simp [any, fits, fits_any w ts]

end LTest

variable {w : ℕ}

theorem ble_toNat (a b : ℕ) : (Nat.ble a b).toNat = if a ≤ b then 1 else 0 := by
  by_cases h : a ≤ b
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]; rfl
  · have : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [ite_eq_right h, this]; rfl

theorem beq_toNat (a b : ℕ) : (Nat.beq a b).toNat = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl, Nat.beq_refl]; rfl
  · have : Nat.beq a b = false := by
      cases hb : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [ite_eq_right h, this]; rfl

theorem LNum.toL_spec (hw : 2 ≤ w) (x : ℕ → ℕ) : ∀ a : LNum, a.fits w = true →
    LExp.evalLane w x a.toL = a.val x ∧ a.val x < 2 ^ (w - 1) ∧ a.val x < a.bnd
  | fld k o b, h => by
    simp only [fits, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    have hv : Packed.fld (x k) o b < 2 ^ (w - 1) :=
      Nat.lt_of_lt_of_le (fld_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨?_, hv, fld_lt _ _ _⟩
    simp only [toL, val, LExp.evalLane]
    rw [show Packed.fld (x k) o b = x k >>> o % 2 ^ b from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hi : i < b
    · simp [hi, show o + i < w by omega]
    · simp [hi]
  | cst c, h => by
    simp only [fits, Nat.blt_eq] at h
    have hc : c < 2 ^ w := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨by simp [toL, val, LExp.evalLane, Nat.mod_eq_of_lt hc], h, by simp [val, bnd]⟩
  | add a b, h => by
    simp only [fits, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨ea, la, ba⟩ := LNum.toL_spec hw x a h.1.1
    obtain ⟨eb, lb, bb⟩ := LNum.toL_spec hw x b h.1.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [toL, val, LExp.evalLane, ea, eb, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb]
    · simp only [val]; omega
    · simp only [val, bnd]; omega

/-- **A test's lane expression is its meaning**, `1` or `0`, on every lane, when it fits. -/
theorem LTest.toL_spec (hw : 2 ≤ w) (x : ℕ → ℕ) : ∀ t : LTest, t.fits w = true →
    LExp.evalLane w x t.toL = (t.holds x).toNat
  | tt, _ => by
    simp [toL, holds, LExp.evalLane, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ w)]
  | eq a b, h => by
    simp only [fits, Bool.and_eq_true] at h
    obtain ⟨ea, la, -⟩ := LNum.toL_spec hw x a h.1
    obtain ⟨eb, lb, -⟩ := LNum.toL_spec hw x b h.2
    simp only [toL, LExp.eqE, LExp.evalLane, ea, eb, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb, holds,
      beq_toNat]
    by_cases he : a.val x = b.val x
    · simp [he]
    · rcases Nat.lt_or_gt_of_ne he with h1 | h1
      · simp [he, Nat.not_le.mpr h1]
      · simp [he, Nat.not_le.mpr h1]
  | le a b, h => by
    simp only [fits, Bool.and_eq_true] at h
    obtain ⟨ea, la, -⟩ := LNum.toL_spec hw x a h.1
    obtain ⟨eb, lb, -⟩ := LNum.toL_spec hw x b h.2
    simp only [toL, LExp.evalLane, ea, eb, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb, holds, ble_toNat]
  | and s t, h => by
    simp only [fits, Bool.and_eq_true] at h
    simp only [toL, LExp.evalLane, LTest.toL_spec hw x s h.1, LTest.toL_spec hw x t h.2, holds]
    cases s.holds x <;> cases t.holds x <;> rfl
  | or s t, h => by
    simp only [fits, Bool.and_eq_true] at h
    simp only [toL, LExp.evalLane, LTest.toL_spec hw x s h.1, LTest.toL_spec hw x t h.2, holds]
    cases s.holds x <;> cases t.holds x <;> rfl
  | not t, h => by
    simp only [fits] at h
    simp only [toL, LExp.evalLane, LTest.toL_spec hw x t h, holds,
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ w)]
    cases t.holds x <;> rfl

/-- **A column check of a test**: when every lane's value is `1`, the test holds at every lane. -/
theorem LTest.allOne_holds (hw : 2 ≤ w) {n : ℕ} {X : ℕ → ℕ} {t : LTest} (hf : t.fits w = true)
    (h : allOne w n X t.toL = true) : ∀ i < n, t.holds (fun k ↦ lane (X k) w i) = true := fun i hi ↦ by
  have := allOne_spec hw h i hi
  rw [LTest.toL_spec hw _ t hf] at this
  cases hh : t.holds (fun k ↦ lane (X k) w i) <;> simp_all

end

end LeanVM.Guest.Packed
