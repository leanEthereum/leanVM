module

import Guest.Cost.Price.Decoder.LinkLog
import Zkvm.Cost.Price.Extractor.LinkAsmDecode
public import Guest.Cost.Decoder.CompiledEntry
import Guest.Cost.Price.Decoder.LinkKit

/-!
# The decoder compiled: the tables built once

The decoder's constant tables, each built once: the powers table (`genPows_c0_le`, `34`
squarings and `128` products), the sites' cells (`cellTabs_c0_le`, `14245` cells), and the
baby-step tables of the fallback logarithm (`discreteLogTablesC_le`: `2^16` steps for `6700417`,
sorted by a merge sort).
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram Cost.Ram.Price

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open _root_.LeanVM.Parameters LeanVM.Extraction.Fast LeanVM.Guest.Fast Common.Parameters

@[expose] public section

/-! ## The powers table -/

theorem squaresFrom_c0_le : ∀ (x : E) (n : ℕ), n < 2 ^ 64 →
    squaresFrom.c0.price x n ≤ 1483 * n + 76
  | x, 0, _ => by rw [squaresFrom.c0.price_eq]; simp only [Nat.rec_zero]; dl_ops; dl_omega
  | x, n + 1, hn => by
    have := squaresFrom_c0_le (x * x) n (by omega)
    rw [squaresFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

theorem powsFrom_c0_le : ∀ (y : K) (n : ℕ), n < 2 ^ 64 → powsFrom.c0.price y n ≤ 465 * n + 76
  | y, 0, _ => by rw [powsFrom.c0.price_eq]; simp only [Nat.rec_zero]; dl_ops; dl_omega
  | y, n + 1, hn => by
    have := powsFrom_c0_le (y * g) n (by omega)
    rw [powsFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

theorem append_c0_le {α : Type} : ∀ (xs ys : List α),
    List.append.c0.price xs ys ≤ 160 * xs.length + 54
  | [], ys => by rw [List.append.c0.price_eq]; dl_omega
  | x :: xs, ys => by
    have := append_c0_le xs ys
    rw [List.append.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    dl_omega

/-- **The powers table**: `119891`. -/
theorem genPows_c0_le : genPows.c0.price ≤ 119891 := by
  have h1 := squaresFrom_c0_le Common.Parameters.gen 34 (by omega)
  have h2 := powsFrom_c0_le 1 128 (by omega)
  have h3 := append_c0_le (squaresFrom Common.Parameters.gen 34) (powsFrom 1 128)
  have l1 : (squaresFrom Common.Parameters.gen 34).length = 34 := rfl
  have l2 : (powsFrom 1 128).length = 128 := rfl
  rw [genPows.c0.price_eq, show LeanVM.Guest.Functions.sizeBits = 34 from rfl,
    show smallPowBound = 128 from rfl, List.length_append, l1, l2]
  rw [l1] at h3
  dl_ops; dl_omega

/-! ## The sites' cells -/

/-- **The sites' cells**: `14245` cells. -/
theorem cellTabs_c0_le : LeanVM.Guest.DecodeR.cellTabs.c0.price ≤ 357700 := by
  rw [LeanVM.Guest.DecodeR.cellTabs.c0.price_eq]
  simp only [arrOfList, ctor, body, leaf, fetch, put, A]
  decide +kernel

/-! ## The baby-step tables -/

theorem powPairsBy_c0_le (b : K) : ∀ (n j : ℕ) (y : K), j + n < 2 ^ 64 →
    powPairsBy.c0.price b n j y ≤ 489 * n + 76
  | 0, j, y, _ => by rw [powPairsBy.c0.price_eq]; simp only [Nat.rec_zero]; dl_ops; dl_omega
  | n + 1, j, y, hn => by
    have := powPairsBy_c0_le b n (j + 1) (y * b) (by omega)
    rw [powPairsBy.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

/-- **A baby-step table of `s ≤ 2^k` steps**: the pairs, their merge sort, the array. -/
theorem babyTable_c0_le (b : K) {k s : ℕ} (hs : s ≤ 2 ^ k) (h63 : s < 2 ^ 63) :
    babyTable.c0.price b s ≤ s * (k * 7000 + 3514) + 3269 := by
  have h1 := powPairsBy_c0_le b s 0 1 (by omega)
  have hl := length_powPairsBy b s 0 1
  have h2 := mergeSortList_le (fun u v : ℕ × ℕ ↦ decide (u.1 ≤ v.1))
    (fun u v ↦ babyTable.c0.lam0.price u v + capture 0) (c := 0) k (powPairsBy b s 0 1)
    (by omega) (by omega) fun x hx y _ ↦ by
      have hm : x ∈ powPairsBy b s 0 (b ^ 0) := by rwa [pow_zero]
      have hx1 := ((mem_powPairsBy b x.1 x.2 s 0).1 hm).2.2
      have : x.1 < 2 ^ 64 := hx1 ▸ UInt64.toNat_lt_size _
      have := op_lt_le_word (a := y.1) this
      rw [babyTable.c0.lam0.price_eq]
      link_norm; omega
  have hm := length_mergeSortList (fun u v : ℕ × ℕ ↦ decide (u.1 ≤ v.1)) (powPairsBy b s 0 1)
  rw [babyTable.c0.price_eq, ← Cost.Ram.Lang.InitLib.mergeSort_eq_mergeSortList] at *
  rw [hl] at h2 hm
  rw [hm]
  have e : s * (k * (0 + 7000) + 3000) + s * 514 = s * (k * 7000 + 3514) := by ring
  link_norm
  omega

/-- **The baby-step tables**, built once. -/
theorem discreteLogTablesC_le : discreteLogTablesC.price ≤ 2 ^ 33 := by
  have t1 := babyTable_c0_le phBase3 (k := 2) (s := 3) (by norm_num) (by norm_num)
  have t2 := babyTable_c0_le phBase5 (k := 3) (s := 5) (by norm_num) (by norm_num)
  have t3 := babyTable_c0_le phBase17 (k := 5) (s := 17) (by norm_num) (by norm_num)
  have t4 := babyTable_c0_le phBase257 (k := 9) (s := 257) (by norm_num) (by norm_num)
  have t5 := babyTable_c0_le phBase641 (k := 10) (s := 641) (by norm_num) (by norm_num)
  have t6 := babyTable_c0_le phBase65537 (k := 12) (s := 4096) (by norm_num) (by norm_num)
  have t7 := babyTable_c0_le phBase6700417 (k := 16) (s := 65536) (by norm_num) (by norm_num)
  rw [discreteLogTablesC.price_eq]
  dl_ops; dl_omega

end

end LeanVM.Ram.Price.Dec
