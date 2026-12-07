module

public import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Decoder.CompiledEntry
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: the coverage table's searches

A child's slots are found by binary search among the region's sorted marks
(`Guest/Fast/Search.lean`): `lowerBound` a round per halving, `countIn` two of them, `slotIn` one
and a read, `kidSlotsIn` a count and a search per slot found (**`kidSlotsIn_le`**), the marks
below `2^64`, fewer than `2^40` of them (`Marks`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.Fast
open LeanVM.Guest.Fast
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

/-- `lowerBound t e lo hi`, `hi - lo < 2^k`: at most `k` halvings. -/
theorem lowerBound_le (t : Array ℕ) {e : ℕ} (he : e < 2 ^ 64) (k : ℕ) : ∀ (lo hi : ℕ),
    hi - lo < 2 ^ k → hi < 2 ^ 62 → lowerBound.c0.price t e lo hi ≤ k * 347 + 76 := by
  induction k with
  | zero =>
    intro lo hi hk hh
    have := op_lt_le_word (a := lo) (b := hi) (by omega)
    rw [lowerBound.c0.price_eq]
    simp only [show ¬ lo < hi by simp at hk; omega, ↓reduceIte]
    generalize op .lessThan lo hi = x1 at *
    link_norm
    omega
  | succ k ih =>
    intro lo hi hk hh
    have := op_lt_le_word (a := lo) (b := hi) (by omega)
    have := op_lt_le_word (a := t.getD ((lo + hi) / 2) 0) he
    rw [lowerBound.c0.price_eq]
    generalize op .lessThan lo hi = x1 at *
    generalize op .lessThan (t.getD ((lo + hi) / 2) 0) e = x2 at *
    by_cases hlh : lo < hi
    · have hm1 : hi - ((lo + hi) / 2 + 1) < 2 ^ k := by rw [pow_succ] at hk; omega
      have hm2 : (lo + hi) / 2 - lo < 2 ^ k := by rw [pow_succ] at hk; omega
      have ih1 := ih ((lo + hi) / 2 + 1) hi hm1 hh
      have ih2 := ih lo ((lo + hi) / 2) hm2 (by omega)
      simp only [hlh, ↓reduceIte, show hi - ((lo + hi) / 2 + 1) < hi - lo by omega,
        show (lo + hi) / 2 - lo < hi - lo by omega]
      bound_ops
      link_norm
      rw [Nat.succ_mul]
      split <;> omega
    · simp only [hlh, ↓reduceIte]
      link_norm
      omega

theorem lowerBound_le_hi (t : Array ℕ) (e : ℕ) (n : ℕ) : ∀ lo hi, hi - lo = n → lo ≤ hi →
    LeanVM.Guest.Fast.lowerBound t e lo hi ≤ hi := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn hlh
    rw [LeanVM.Guest.Fast.lowerBound]
    split
    · split
      · exact ih _ (by omega) _ _ rfl (by omega)
      · exact (ih _ (by omega) _ _ rfl (by omega)).trans (by omega)
    · omega

theorem countIn_lt {tm : Array ℕ} (hs : tm.size < 2 ^ 40) (a b : ℕ) :
    LeanVM.Guest.Fast.countIn tm a b < 2 ^ 40 := by
  have := lowerBound_le_hi tm b _ 0 tm.size rfl (by omega)
  unfold LeanVM.Guest.Fast.countIn
  omega

/-- The marks: below `2^64`, fewer than `2^40`. -/
structure Marks (tm : Array ℕ) : Prop where
  small : Words tm
  size : tm.size < 2 ^ 40

variable {tm : Array ℕ}

theorem lb_le (hm : Marks tm) {e : ℕ} (he : e < 2 ^ 64) :
    lowerBound.c0.price tm e 0 tm.size ≤ 13956 :=
  lowerBound_le tm he 40 0 tm.size (by have := hm.size; omega) (by have := hm.size; omega)

/-- `countIn tm a b`: two searches. -/
theorem countIn_le (hm : Marks tm) {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    countIn.c0.price tm a b ≤ 28127 := by
  have := lb_le hm ha
  have := lb_le hm hb
  have := lowerBound_le_hi tm a _ 0 tm.size rfl (by omega)
  have := lowerBound_le_hi tm b _ 0 tm.size rfl (by omega)
  have := hm.size
  rw [countIn.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- `slotIn tm ts e`: a search, a read. -/
theorem slotIn_le (hm : Marks tm) (ts : Array ℕ) {e : ℕ} (he : e < 2 ^ 64) :
    slotIn.c0.price tm ts e ≤ 14210 := by
  have := lb_le hm he
  have := hm.small (LeanVM.Guest.Fast.lowerBound tm e 0 tm.size)
  rw [slotIn.c0.price_eq]
  bound_ops
  link_norm
  split <;> omega

@[simp] theorem length_kidSlotsIn (tm ts : Array ℕ) (a b : ℕ) :
    (LeanVM.Guest.Fast.kidSlotsIn tm ts a b).length = LeanVM.Guest.Fast.countIn tm a b := by
  unfold LeanVM.Guest.Fast.kidSlotsIn LeanVM.Guest.Fast.slotsIn
  split <;> simp_all

/-- **A child's slots**: two counts, then a search per slot found. -/
theorem kidSlotsIn_le (hm : Marks tm) (ts : Array ℕ) {a b : ℕ} (ha : a < 2 ^ 62)
    (hb : b < 2 ^ 64) : kidSlotsIn.c0.price tm ts a b ≤
      (LeanVM.Guest.Fast.kidSlotsIn tm ts a b).length * 15059 + 85042 := by
  have hn := countIn_lt hm.size a b
  have hn1 := countIn_lt hm.size a (a + 1)
  have := countIn_le hm (a := a) (b := b) (by omega) hb
  have := countIn_le hm (a := a) (b := a + 1) (by omega) (by omega)
  have h1 : ∀ f : ℕ → ℕ, ∀ n, n < 2 ^ 40 → List.map.c0.price f
      (fun i ↦ slotsIn.c0.lam0.price tm ts a i + capture 3) (List.range n) ≤
        n * (13995 + Ext.step) + (case + body) := fun f n hn ↦ by
    simpa using Sharp.map_le f (fun i ↦ slotsIn.c0.lam0.price tm ts a i + capture 3) (c := 13995)
      (List.range n) fun i hi ↦ by
        have := List.mem_range.1 hi
        have := lb_le hm (e := a) (by omega)
        have := lowerBound_le_hi tm a _ 0 tm.size rfl (by omega)
        have := hm.size
        rw [slotsIn.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  have h2 : ∀ f : ℕ → ℕ, ∀ n, n < 2 ^ 40 → List.map.c0.price f
      (fun j ↦ kidSlotsIn.c0.lam0.price tm ts a j + capture 3) (List.range n) ≤
        n * (14181 + Ext.step) + (case + body) := fun f n hn ↦ by
    simpa using Sharp.map_le f (fun j ↦ kidSlotsIn.c0.lam0.price tm ts a j + capture 3)
      (c := 14181) (List.range n) fun j hj ↦ by
        have := List.mem_range.1 hj
        have := slotIn_le hm ts (e := a + j) (by omega)
        rw [kidSlotsIn.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  have := h1 (fun i ↦ ts.getD (LeanVM.Guest.Fast.lowerBound tm a 0 tm.size + i) 0) _ hn1
  have := h2 (fun j ↦ LeanVM.Guest.Fast.slotIn tm ts (a + j)) _ hn
  have := Sharp.rangeLoop_le (n := LeanVM.Guest.Fast.countIn tm a b) (by omega) []
  have := Sharp.rangeLoop_le (n := LeanVM.Guest.Fast.countIn tm a (a + 1)) (by omega) []
  rw [kidSlotsIn.c0.price_eq, length_kidSlotsIn]
  bound_ops
  split
  · rename_i heq
    rw [slotsIn.c0.price_eq]
    link_norm
    rw [heq] at *
    omega
  · link_norm
    omega

end

end LeanVM.Ram.Price.Dec
