module

public import NativeVm.Math.Layout
import NativeRustcVm.Layout.Rep

/-!
# `build_layout`'s model facts

The length a power of two (`Pow2`); a table's height word from its row count (`hgt`), the model's
height (`hgt_eq`, the sixth table's with its floor `hgt5_eq`); the heights at most `30`
(`heights_le`); the columns' log-sizes at most `36` (`cols_lt`).
-/

namespace NativeRustcVm.Layout.BuildLayout

open NativeVm.Model NativeVm.Math.Layout LeanVM.Protocol.Verifier
open LeanVM (bitLength log2Ceil)

@[expose] public section

/-- The length a power of two. -/
abbrev Pow2 (n : Nat) : Prop := 0 < n ∧ n &&& (n - 1) = 0

/-- A table's height word, from its row count. -/
abbrev hgt (rows : Array Nat) (t : Nat) : UInt64 := (bitLength (rows.getD t 0 - 1)).toUInt64

end

public section

theorem busBits_eq : busBits = 4 := rfl

theorem bitLength_pos {n : Nat} (h : 0 < n) : 1 ≤ bitLength n := by
  unfold bitLength; split <;> omega

theorem getElem_getD {xs : Array Nat} {t : Nat} (h : t < xs.size) : xs[t] = xs.getD t 0 := by
  simp [Array.getD, h]

theorem heights_le {rows : Array Nat} (hs : rows.size = 6) (hr : ∀ t < 6, rows.getD t 0 ≤ 2 ^ 30)
    {t : Nat} (ht : t < 6) : (heightsF rows).getD t 0 ≤ 30 := by
  rw [heightsF_getD hs ht]
  have := log2Ceil_le (hr t ht)
  unfold floorF
  split_ifs <;> omega

/-- Height `t` of the stored words is the model's. -/
theorem hgt_eq {rows : Array Nat} (hrs : rows.size = 6) {t : Nat} (ht : t < 5) :
    hgt rows t = ((heightsF rows).getD t 0).toUInt64 := by
  rw [heightsF_getD hrs (by omega)]
  unfold floorF
  simp only [show ¬t = 5 by omega, ↓reduceIte, Nat.max_zero]
  rfl

theorem hgt5_eq {rows : Array Nat} (hrs : rows.size = 6) :
    (max (bitLength (rows.getD 5 0 - 1)) 9).toUInt64 = ((heightsF rows).getD 5 0).toUInt64 := by
  rw [heightsF_getD hrs (by omega)]
  rfl

theorem heights_lt {rows : Array Nat} (hrs : rows.size = 6) (hr : ∀ t < 6, rows.getD t 0 ≤ 2 ^ 30) :
    ∀ x ∈ heightsF rows, x < 2 ^ 64 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  have := heights_le hrs hr (t := i) (by rw [heightsF_size hrs] at hi; exact hi)
  simp [Array.getD, hi] at this
  omega

theorem cols_lt {lm lb : Nat} {rows : Array Nat} (hrs : rows.size = 6) (hlm : lm ≤ 30)
    (hlb : lb ≤ 30) (hr : ∀ t < 6, rows.getD t 0 ≤ 2 ^ 30) :
    ∀ x ∈ columnKappas lm lb (heightsF rows), x ≤ 36 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  have hi' : i < lit% columnCountW := by rw [columnKappas_size'] at hi; exact hi
  rw [getElem_getD hi, columnKappas_getD _ _ _ hi']
  exact kapF_le hlm hlb (fun t ht ↦ heights_le hrs hr ht) i

end

end NativeRustcVm.Layout.BuildLayout
