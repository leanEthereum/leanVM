/-
  LeanVM.Guest.B1.Sig.SphincsDigestHonest

  `verify_lean_sphincs`'s claim stores, range rows, `H_msg`'s row, the accumulators and the digest's
  cells hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestWords
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The digest, honestly

The digest's two cells `N0`, `N1` (128-bit numbers) hold the fields of `T`, their first 27 bytes, at
the steps' places (`spPlace`) and the bits no window reads in the hinted junk (`spJ1`):
`N0 = ` the steps' constants' `XOR` and `N1 = ` that `XOR` `spJ1 N1` (`sp_cells_nat`). A position of
a cell is either `T`'s used bit (a step's field, whose bit the constants' sum holds,
`sp_cellN_bit`) or junk (a position no field reaches, `spJunk`), where the sum holds none.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The bits of the steps' constants -/

theorem testBit_small {c j : ℕ} (hc : c < 2) : c.testBit j = (decide (j = 0) && decide (c = 1)) := by
  interval_cases c <;> cases j <;> simp [Nat.testBit_succ]

/-- A term of `spPlace` at any bit `r`: `k`'s bit `i` where the field's bit `i` sits. -/
theorem testBit_placeTerm' {e i k q r : ℕ} :
    (if spCellQ (e + i) = q then k / 2 ^ i % 2 * 2 ^ spCellR (e + i) else 0).testBit r =
      (decide (spCellQ (e + i) = q ∧ spCellR (e + i) = r) && k.testBit i) := by
  by_cases hq : spCellQ (e + i) = q
  · have hk : k.testBit i = decide (k / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [ite_eq_left hq, Nat.testBit_mul_two_pow, testBit_small (Nat.mod_lt _ (by norm_num)), hk]
    by_cases hr : spCellR (e + i) = r
    · subst hr; simp [hq]
    · by_cases hle : spCellR (e + i) ≤ r
      · have : r - spCellR (e + i) ≠ 0 := by omega
        simp [hq, hr, hle, this]
      · simp [hq, hr, hle]
  · simp [hq]

/-- A field none of whose bits sits at `(q, r)` places no bit there. -/
theorem spPlace_testBit_false {e n k q r : ℕ} (h : ∀ i < n, ¬(spCellQ (e + i) = q ∧ spCellR (e + i) = r)) :
    (spPlace e n k q).testBit r = false := by
  rw [spPlace, testBit_xorL_map]
  have : ∀ i ∈ List.range n, ∀ b, (((if spCellQ (e + i) = q then k / 2 ^ i % 2 * 2 ^ spCellR (e + i) else 0).testBit r)
      ^^ b) = b := by
    intro i hi b
    rw [testBit_placeTerm', decide_eq_false (h i (List.mem_range.mp hi))]
    simp
  rw [foldr_congr_mem (g := fun _ b => b) this]
  induction (List.range n) <;> simp_all

/-! ## The digest's cells as numbers -/

/-- Whether cell `q`'s bit `r` is junk: a position no field of `T` reaches, the digest's bits `40` to
`45`, `49` to `55` and `85` to `87` of its second cell and its last five bytes. -/
def spJunk (q r : ℕ) : Bool :=
  q == 1 && ((40 ≤ r && r < 46) || (49 ≤ r && r < 56) || (85 ≤ r && r < 88) || 88 ≤ r)

/-- The `T` bit at cell `q`'s bit `r`. -/
def spTpos (q r : ℕ) : ℕ := 8 * (26 - (16 * q + r / 8)) + r % 8

set_option synthInstance.maxSize 2000 in
theorem junk_no_field : ∀ q < 2, ∀ r < 128, spJunk q r = true → ∀ s < 39, ∀ i < spN s,
    ¬(spCellQ (spE s + i) = q ∧ spCellR (spE s + i) = r) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
theorem used_in_field : ∀ q < 2, ∀ r < 128, spJunk q r = false → ∃ s < 39, spE s ≤ spTpos q r ∧
    spTpos q r < spE s + spN s ∧ spTpos q r < 216 ∧ spCellQ (spTpos q r) = q ∧
    spCellR (spTpos q r) = r := by
  decide +kernel

/-- **The junk of cell `1`**: the bits `N` holds where no field of `T` sits. -/
def spJ1 (N : ℕ) : ℕ :=
  (N / 2 ^ 40 % 2 ^ 6 * 2 ^ 40) ^^^ (N / 2 ^ 49 % 2 ^ 7 * 2 ^ 49) ^^^ (N / 2 ^ 85 % 2 ^ 3 * 2 ^ 85) ^^^
    (N / 2 ^ 88 % 2 ^ 32 * 2 ^ 88) ^^^ (N / 2 ^ 120 % 2 ^ 8 * 2 ^ 120)

theorem testBit_slice (N a w r : ℕ) :
    (N / 2 ^ a % 2 ^ w * 2 ^ a).testBit r = (decide (a ≤ r ∧ r < a + w) && N.testBit r) := by
  rw [Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : a ≤ r
  · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    by_cases h2 : r < a + w
    · have : r - a < w := by omega
      simp [this, h2]
    · have : ¬ r - a < w := by omega
      simp [this, h2]
  · simp [h]

set_option synthInstance.maxSize 2000 in
theorem junk_key : ∀ r < 128, ((((decide (40 ≤ r ∧ r < 46) ^^ decide (49 ≤ r ∧ r < 56)) ^^
    decide (85 ≤ r ∧ r < 88)) ^^ decide (88 ≤ r ∧ r < 120)) ^^ decide (120 ≤ r ∧ r < 128)) =
    spJunk 1 r := by
  decide +kernel

theorem spJ1_bit {N : ℕ} (hN : N < 2 ^ 128) (r : ℕ) : (spJ1 N).testBit r = (spJunk 1 r && N.testBit r) := by
  rw [spJ1]
  simp only [Nat.testBit_xor, testBit_slice]
  by_cases hr : r < 128
  · have key := junk_key r hr
    generalize N.testBit r = b
    cases b
    · simp
    · simpa using key
  · have : N.testBit r = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this]
    have h1 : ¬(40 ≤ r ∧ r < 46) := by omega
    have h2 : ¬(49 ≤ r ∧ r < 56) := by omega
    have h3 : ¬(85 ≤ r ∧ r < 88) := by omega
    have h4 : ¬(88 ≤ r ∧ r < 120) := by omega
    have h5 : ¬(120 ≤ r ∧ r < 128) := by omega
    simp [h1, h2, h3, h4, h5]

/-- The steps' values as the fields of `T`. -/
def kvOf (N0 N1 s : ℕ) : ℕ := spT N0 N1 / 2 ^ spE s % 2 ^ spN s

theorem kvOf_lt (N0 N1 : ℕ) : ∀ s < 39, kvOf N0 N1 s < 2 ^ spN s := fun s _ =>
  Nat.mod_lt _ (by positivity)

/-- Cell `q`'s sum of the steps' constants. -/
def spX (kv : ℕ → ℕ) (q : ℕ) : ℕ := xorL ((List.range 39).map fun s => spCst s (kv s) q)

/-- **At a junk position the constants' sum has no bit.** -/
theorem spX_junk {kv : ℕ → ℕ} (hk : ∀ s < 39, kv s < 2 ^ spN s) {q r : ℕ} (hq : q < 2) (hr : r < 128)
    (hj : spJunk q r = true) : (spX kv q).testBit r = false := by
  rw [spX, testBit_xorL_map]
  have : ∀ s ∈ List.range 39, ∀ b, ((spCst s (kv s) q).testBit r ^^ b) = b := by
    intro s hs b
    have hs' := List.mem_range.mp hs
    rw [(spCst_place s hs' (kv s) (hk s hs') q hq).1,
      spPlace_testBit_false (junk_no_field q hq r hr hj s hs')]
    simp
  rw [foldr_congr_mem (g := fun _ b => b) this]
  induction (List.range 39) <;> simp_all

/-- **At a used position the constants' sum holds `T`'s bit.** -/
theorem spX_used {N0 N1 : ℕ} {q r : ℕ} (hq : q < 2) (hr : r < 128) (hj : spJunk q r = false) :
    (spX (kvOf N0 N1) q).testBit r = (spT N0 N1).testBit (spTpos q r) := by
  obtain ⟨s, hs, h1, h2, h216, hQ, hR⟩ := used_in_field q hq r hr hj
  have e := sp_cellN_bit (kv := kvOf N0 N1) (J := fun _ => 0) (kvOf_lt N0 N1)
    (fun _ _ _ _ _ _ => Nat.zero_testBit _) hs h216 h1 h2
  rw [hQ, hR, spCellN, Nat.xor_zero] at e
  rw [show spX (kvOf N0 N1) q = xorL ((List.range 39).map fun s => spCst s (kvOf N0 N1 s) q) from rfl, e]
  unfold kvOf
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and,
    show spTpos q r - spE s + spE s = spTpos q r by omega]

/-- **A bit of a digest cell**: the constants' sum and the junk. -/
theorem sp_cells_bit {N0 N1 : ℕ} (h1 : N1 < 2 ^ 128) {q r : ℕ} (hq : q < 2)
    (hr : r < 128) :
    (if q = 0 then N0 else N1).testBit r =
      ((spX (kvOf N0 N1) q).testBit r ^^ if q = 1 then (spJ1 N1).testBit r else false) := by
  by_cases hj : spJunk q r = true
  · have hq1 : q = 1 := by
      unfold spJunk at hj; simp at hj; exact hj.1
    subst hq1
    rw [spX_junk (kvOf_lt N0 N1) hq hr hj, spJ1_bit h1, hj]
    simp
  · have hj' : spJunk q r = false := by simpa using hj
    rw [spX_used hq hr hj']
    obtain ⟨s, hs, h1', h2, h216, hQ, hR⟩ := used_in_field q hq r hr hj'
    have e := testBit_spT N0 N1 h216
    rw [hQ, hR] at e
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl
    · rw [e]; simp
    · rw [e]
      have : (spJ1 N1).testBit r = false := by rw [spJ1_bit h1, hj']; simp
      simp [this]

/-- **The digest's cells** are the constants' sums and the junk. -/
theorem sp_cells_nat {N0 N1 : ℕ} (h0 : N0 < 2 ^ 128) (h1 : N1 < 2 ^ 128) :
    N0 = spX (kvOf N0 N1) 0 ∧ N1 = spX (kvOf N0 N1) 1 ^^^ spJ1 N1 := by
  have hX : ∀ q < 2, spX (kvOf N0 N1) q < 2 ^ 128 := by
    intro q hq
    unfold spX
    refine xorL_lt fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact (spCst_place s (List.mem_range.mp hs) _ (kvOf_lt N0 N1 s (List.mem_range.mp hs)) q hq).2
  have hJ : spJ1 N1 < 2 ^ 128 := by
    unfold spJ1
    refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ?_ ?_) ?_) ?_) ?_ <;>
      omega
  constructor
  · apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 128
    · have := sp_cells_bit (N0 := N0) h1 (q := 0) (r := r) (by norm_num) hr
      simpa using this
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hX 0 (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 128
    · have := sp_cells_bit (N0 := N0) h1 (q := 1) (r := r) (by norm_num) hr
      simpa [Nat.testBit_xor] using this
    · rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hX 1 (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hJ (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rfl

/-! ## The accumulators -/

theorem wordN_xor {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : wordN a + wordN b = wordN (a ^^^ b) := by
  rw [wordN_eq ha, wordN_eq hb, wordN_eq (Nat.xor_lt_two_pow (n := 128) ha hb), eOfNat192_xor]

/-- Whether the last writer of cell `q` before step `s` is `spAccLast`: nothing between writes it. -/
def spLastOkB (q s : ℕ) : Bool :=
  match spAccLast q s with
  | none => (List.range s).all fun j => !spWrites q j
  | some s' => decide (s' < s) && spWrites q s' && (List.range' (s' + 1) (s - s' - 1)).all fun j => !spWrites q j

set_option synthInstance.maxSize 2000 in
theorem spLastOkAll : ∀ q < 2, ∀ s < 39, spWrites q s = true → spLastOkB q s = true := by
  decide +kernel

theorem spLastOk {q s : ℕ} (hq : q < 2) (hs : s < 39) (hw : spWrites q s = true) :
    (match spAccLast q s with
      | none => ∀ j < s, spWrites q j = false
      | some s' => s' < s ∧ spWrites q s' = true ∧ ∀ j, s' < j → j < s → spWrites q j = false) := by
  have := spLastOkAll q hq s hs hw
  unfold spLastOkB at this
  split at this <;> rename_i hl
  · intro j hj
    simpa using List.all_eq_true.mp this j (List.mem_range.mpr hj)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, h2, fun j hj1 hj2 => ?_⟩
    simpa using h3 j (List.mem_range'_1.mpr ⟨hj1, by omega⟩)

/-- **The accumulators' equations at the honest words**: each step writing a cell adds its constant
at its value to the accumulator before it. -/
theorem acc_step {ρ : SphName → E} {kv : ℕ → ℕ} (hk : ∀ s < 39, kv s < 2 ^ spN s)
    (hA : ∀ q < 2, ∀ s < 39, spWrites q s = true →
      ρ (.acc q s) = wordN (xorL ((List.range (s + 1)).map fun j => spCst j (kv j) q))) :
    ∀ s < 39, ∀ q < 2, spWrites q s = true →
      ρ (.acc q s) = (spAccTerm q s (spCst s (kv s) q)).eval ρ := by
  intro s hs q hq hw
  set c : ℕ → ℕ := fun j => spCst j (kv j) q with hc
  have hz : ∀ j < 39, spWrites q j = false → c j = 0 := fun j hj h => spCst_zero j hj _ (hk j hj) q hq h
  have hlt : ∀ j < 39, c j < 2 ^ 128 := fun j hj => (spCst_place j hj _ (hk j hj) q hq).2
  have hok := spLastOk hq hs hw
  rw [hA q hq s hs hw, xorL_range_succ]
  cases hl : spAccLast q s with
  | none =>
    simp only [hl] at hok
    have h0 := xorL_range_skip c 0 s fun j _ hj => hz j (by omega) (hok j (by omega))
    simp only [Nat.zero_add, List.range_zero, List.map_nil] at h0
    rw [h0]
    simp only [spAccTerm, hl, Tm.eval]
    show wordN (0 ^^^ c s) = wordN (c s)
    rw [Nat.zero_xor]
  | some s' =>
    simp only [hl] at hok
    obtain ⟨hlt', hw', hmid⟩ := hok
    have hprev := hA q hq s' (by omega) hw'
    have hskip := xorL_range_skip c (s' + 1) (s - s' - 1) fun j h1 h2 => hz j (by omega) (hmid j (by omega) (by omega))
    rw [show s' + 1 + (s - s' - 1) = s by omega] at hskip
    rw [hskip]
    simp only [spAccTerm, hl]
    split
    · rename_i h0
      rw [h0, Nat.xor_zero]
      show _ = ρ (.acc q s')
      rw [hprev]
    · show _ = ρ (.acc q s') + wordN (c s)
      rw [hprev, wordN_xor (xorL_lt fun x hx => ?_) (hlt s hs)]
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact hlt j (by have := List.mem_range.mp hj; omega)

end
end LeanVM.Guest.B1.Sig
