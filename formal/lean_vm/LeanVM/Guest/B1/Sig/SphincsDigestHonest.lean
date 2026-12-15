/-
  LeanVM.Guest.B1.Sig.SphincsDigestHonest

  `verify_lean_sphincs`'s claim stores, range rows, `H_msg`'s row, the accumulators and the digest's
  cells hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestWords
import LeanVM.Guest.B1.Sig.Addr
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

-- The statements below are checked as `Bool` folds: `decide` on the nested bounded `∀`s needs an
-- instance past the default `synthInstance.maxSize`.
theorem junk_no_field : ∀ q < 2, ∀ r < 128, spJunk q r = true → ∀ s < 39, ∀ i < spN s,
    ¬(spCellQ (spE s + i) = q ∧ spCellR (spE s + i) = r) := by
  have h : ((List.range 2).all fun q => (List.range 128).all fun r => !spJunk q r ||
      (List.range 39).all fun s => (List.range (spN s)).all fun i =>
        !(spCellQ (spE s + i) == q && spCellR (spE s + i) == r)) = true := by decide +kernel
  intro q hq r hr hj s hs i hi
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_range.mpr hq)) r
    (List.mem_range.mpr hr)
  simp only [hj, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h'
  exact fun hc => (h' s hs i hi).elim (· hc.1) (· hc.2)

theorem used_in_field : ∀ q < 2, ∀ r < 128, spJunk q r = false → ∃ s < 39, spE s ≤ spTpos q r ∧
    spTpos q r < spE s + spN s ∧ spTpos q r < 216 ∧ spCellQ (spTpos q r) = q ∧
    spCellR (spTpos q r) = r := by
  have h : ((List.range 2).all fun q => (List.range 128).all fun r => spJunk q r ||
      (List.range 39).any fun s => decide (spE s ≤ spTpos q r) &&
        decide (spTpos q r < spE s + spN s) && decide (spTpos q r < 216) &&
        spCellQ (spTpos q r) == q && spCellR (spTpos q r) == r) = true := by
    decide +kernel
  intro q hq r hr hj
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_range.mpr hq)) r
    (List.mem_range.mpr hr)
  simpa [hj, List.any_eq_true, List.mem_range, and_assoc] using h'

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

theorem spX_lt {kv : ℕ → ℕ} (hk : ∀ s < 39, kv s < 2 ^ spN s) {q : ℕ} (hq : q < 2) :
    spX kv q < 2 ^ 128 := by
  unfold spX
  refine xorL_lt fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact (spCst_place s (List.mem_range.mp hs) _ (hk s (List.mem_range.mp hs)) q hq).2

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

theorem spLastOkAll : ∀ q < 2, ∀ s < 39, spWrites q s = true → spLastOkB q s = true := by
  decide +kernel

theorem spLastOk_spec {q s : ℕ} (hq : q < 2) (hs : s < 39) (hw : spWrites q s = true) :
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
  have hok := spLastOk_spec hq hs hw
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

/-! ## The index and the FORS leaves from the fields -/

/-- **The digest's fields give the windows' index and the FORS trees' leaves** (`sp_md_nat` for a
digest read as bytes). -/
theorem sp_md_fields (D : List UInt8) (hlen : D.length = 32) {kv : ℕ → ℕ}
    (hf : ∀ s < 39, Sphincs.toNat (D.take 27) / 2 ^ spE s % 2 ^ spN s = kv s) :
    spMdOf D = (spIndexN kv, spIndicesN kv) := by
  generalize hT' : Sphincs.toNat (D.take 27) = T at hf
  have hsplit : D.take 27 = D.take 22 ++ ((D.drop 22).take 4 ++ [D.getD 26 0]) := by
    have e1 := List.take_succ_eq_append_getElem (l := D) (i := 26) (by omega)
    have e2 : D.take 26 = D.take 22 ++ (D.drop 22).take 4 := by show D.take (22 + 4) = _; exact List.take_add ..
    rw [show (27 : ℕ) = 26 + 1 from rfl, e1, e2, List.getD_eq_getElem _ _ (by omega), List.append_assoc]
  have hl4 : ((D.drop 22).take 4).length = 4 := by simp; omega
  have hb4 := toNat_lt ((D.drop 22).take 4)
  rw [hl4] at hb4
  have hd26 := (D.getD 26 0).toNat_lt
  have hTe : T = Sphincs.toNat (D.take 22) * 2 ^ 40 + (Sphincs.toNat ((D.drop 22).take 4) * 256 +
      (D.getD 26 0).toNat) := by
    rw [← hT', hsplit, toNat_append, toNat_append]
    simp [Sphincs.toNat, hl4]
  unfold spMdOf
  refine Prod.ext ?_ ?_
  · have f34 := hf 34 (by omega)
    have f35 := hf 35 (by omega)
    have f36 := hf 36 (by omega)
    have f37 := hf 37 (by omega)
    have f38 := hf 38 (by omega)
    simp only [spE, spN] at f34 f35 f36 f37 f38
    norm_num at f34 f35 f36 f37 f38
    show _ = spIndexN kv
    unfold spIndexN
    generalize (D.getD 26 0).toNat = b at hd26 hTe ⊢
    generalize Sphincs.toNat ((D.drop 22).take 4) = B at hb4 hTe ⊢
    generalize Sphincs.toNat (D.take 22) = X at hTe
    norm_num at hb4 hd26 ⊢
    omega
  · show _ = spIndicesN kv
    unfold spIndicesN
    refine List.map_congr_left fun c hc => ?_
    have hc : c < 17 := List.mem_range.mp hc
    have fl := hf (2 * c) (by omega)
    have fh := hf (2 * c + 1) (by omega)
    have el : spE (2 * c) = 206 - 10 * c := by unfold spE; rw [ite_eq_left (by omega)]; omega
    have eh : spE (2 * c + 1) = 206 - 10 * c + 5 := by unfold spE; rw [ite_eq_left (by omega)]; omega
    have nl : spN (2 * c) = 5 := by unfold spN; rw [ite_eq_left (by omega)]
    have nh : spN (2 * c + 1) = 5 := by unfold spN; rw [ite_eq_left (by omega)]
    rw [el, nl] at fl
    rw [eh, nh, pow_add, ← Nat.div_div_eq_div_mul] at fh
    have e : Sphincs.toNat (D.take 22) / 2 ^ (176 - Sphincs.forsTreeHeight * (c + 1)) =
        T / 2 ^ (206 - 10 * c) := by
      rw [show 206 - 10 * c = 40 + (176 - Sphincs.forsTreeHeight * (c + 1)) by
        simp only [Sphincs.forsTreeHeight]; omega, pow_add, ← Nat.div_div_eq_div_mul, hTe]
      congr 1
      omega
    rw [e, show Sphincs.forsTreeHeight = 10 from rfl]
    generalize T / 2 ^ (206 - 10 * c) = X at fl fh
    omega

/-! ## The honest digest -/

section Digest

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature}

/-- The digest's two cells and their numbers. -/
noncomputable def shDig (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) (j : ℕ) : E :=
  [(digestHalves (keccak256 (shInput pk m σ))).1, (digestHalves (keccak256 (shInput pk m σ))).2].getD j 0

noncomputable def shN (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) (q : ℕ) : ℕ :=
  cellNat (shDig pk m σ q)

theorem shDig_limb2 (q : ℕ) : (shDig pk m σ q).limb 2 = 0 := by
  rcases q with _ | _ | q
  · rfl
  · rfl
  · exact limb_zero 2

theorem eOfNat192_cellNat {x : E} (h : x.limb 2 = 0) : eOfNat192 (cellNat x) = x := by
  have h0 := kToNat_lt (x.limb 0)
  have h1 := kToNat_lt (x.limb 1)
  have e := eq_ofLimbs_of_limb2 h
  rw [cellNat, ← word_eq h0 h1, word, ofBits_kToNat, ofBits_kToNat]
  exact e.symm

theorem shDig_eq (q : ℕ) : shDig pk m σ q = eOfNat192 (shN pk m σ q) :=
  (eOfNat192_cellNat (shDig_limb2 q)).symm

theorem shN_lt (q : ℕ) : shN pk m σ q < 2 ^ 128 := cellNat_lt _

theorem shDigest_bytes : shDigest pk m σ = leBytes (shN pk m σ 0) 16 ++ leBytes (shN pk m σ 1) 16 := by
  rw [shDigest, digestBytes_eq]
  show cellBytes _ ++ cellBytes _ = _
  rw [cellBytes_eq_leBytes, cellBytes_eq_leBytes]
  rfl

theorem shDigest_length : (shDigest pk m σ).length = 32 := by
  rw [shDigest_bytes]; simp

theorem pow256 (n : ℕ) : (256 : ℕ) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

theorem spDigestBytes_eq : spDigestBytes (shN pk m σ 0) (shN pk m σ 1) = shDigest pk m σ := by
  rw [shDigest_bytes]
  refine List.ext_getElem (by simp [length_spDigestBytes]) fun k h1 h2 => ?_
  have hk32 : k < 32 := by simpa [length_spDigestBytes] using h1
  simp only [spDigestBytes, List.getElem_map, List.getElem_range]
  by_cases hk : k < 16
  · rw [List.getElem_append_left (by simp; omega), getElem_leBytes, ite_eq_left hk]
    apply (uint8_ofNat_eq_iff).mpr
    rw [pow256, Nat.mod_eq_of_lt hk, Nat.mod_mod]
  · rw [List.getElem_append_right (by simp; omega), getElem_leBytes, ite_eq_right hk]
    apply (uint8_ofNat_eq_iff).mpr
    rw [length_leBytes, pow256, show 8 * (k - 16) = 8 * (k % 16) by omega, Nat.mod_mod]

theorem shKv_eq (s : ℕ) : shKv pk m σ s = kvOf (shN pk m σ 0) (shN pk m σ 1) s := by
  unfold shKv kvOf shT spT
  rw [spDigestBytes_eq]

theorem shByte_eq {b : ℕ} (hb : b < 32) :
    shByte pk m σ b = (if b < 16 then shN pk m σ 0 else shN pk m σ 1) / 2 ^ (8 * (b % 16)) % 256 := by
  have e := spDigestBytes_eq (pk := pk) (m := m) (σ := σ)
  unfold shByte
  rw [← e, spDigestBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  simp only [Option.map_some, Option.getD_some, toNat_uint8_ofNat]
  omega

theorem shKv_lt : ∀ s < 39, shKv pk m σ s < 2 ^ spN s := fun s hs => by
  rw [shKv_eq]; exact kvOf_lt _ _ s hs

/-- **The index and the FORS leaves the digest spells** are the steps' values'. -/
theorem shMd : spMdOf (shDigest pk m σ) = (spIndexN (shKv pk m σ), spIndicesN (shKv pk m σ)) :=
  sp_md_fields _ shDigest_length fun _ _ => rfl

theorem shIndex_spec : shIndex pk m σ = spIndexN (shKv pk m σ) := by
  have := congrArg Prod.fst (shMd (pk := pk) (m := m) (σ := σ))
  exact this

theorem shIndices_spec : shIndices pk m σ = spIndicesN (shKv pk m σ) := by
  have := congrArg Prod.snd (shMd (pk := pk) (m := m) (σ := σ))
  exact this

/-- **The index windows are the steps' values.** -/
theorem shWin_kv {j : ℕ} (hj : j < 5) : shWin pk m σ j = shKv pk m σ (34 + j) := by
  have hk := shKv_lt (pk := pk) (m := m) (σ := σ)
  have h34 := hk 34 (by norm_num)
  have h35 := hk 35 (by norm_num)
  have h36 := hk 36 (by norm_num)
  have h37 := hk 37 (by norm_num)
  have h38 := hk 38 (by norm_num)
  simp only [spN] at h34 h35 h36 h37 h38
  norm_num at h34 h35 h36 h37 h38
  have hi := shIndex_spec (pk := pk) (m := m) (σ := σ)
  unfold spIndexN at hi
  unfold shWin shTop shL1 shL0
  rw [hi]
  interval_cases j <;> simp <;> omega

theorem shS_spec {c : ℕ} (hc : c < 17) :
    shS pk m σ c = 32 * shKv pk m σ (2 * c + 1) + shKv pk m σ (2 * c) := by
  simp only [shS, shIndices_spec, spIndicesN, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show c < Sphincs.forsTreeCount from hc), Option.map_some, Option.getD_some]

/-- **The FORS halves are the steps' values.** -/
theorem shFw_kv {i : ℕ} (hi : i < 34) : shFw pk m σ i = shKv pk m σ i := by
  have hk := shKv_lt (pk := pk) (m := m) (σ := σ)
  obtain ⟨c, rfl | rfl⟩ : ∃ c, i = 2 * c ∨ i = 2 * c + 1 := ⟨i / 2, by omega⟩
  · have h := hk (2 * c) (by omega)
    have h' := hk (2 * c + 1) (by omega)
    simp only [spN, show 2 * c < 34 by omega, show 2 * c + 1 < 34 by omega, ite_true] at h h'
    unfold shFw
    rw [ite_eq_left (by omega), show 2 * c / 2 = c by omega, shS_spec (by omega)]
    omega
  · have h := hk (2 * c) (by omega)
    have h' := hk (2 * c + 1) (by omega)
    simp only [spN, show 2 * c < 34 by omega, show 2 * c + 1 < 34 by omega, ite_true] at h h'
    unfold shFw
    rw [ite_eq_right (by omega), show (2 * c + 1) / 2 = c by omega, shS_spec (by omega)]
    omega

/-! ### The junk -/

theorem leBytes_drop (n : ℕ) {j k : ℕ} (_h : j ≤ k) : (leBytes n k).drop j = leBytes (n / 256 ^ j) (k - j) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_drop, getElem_leBytes]
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm]

/-- **The digest's bytes `27` to `30`** are the number `N1`'s bits `88` to `119`. -/
theorem shJunk0_num : leNat (((shDigest pk m σ).drop 27).take 4) = shN pk m σ 1 / 2 ^ 88 % 2 ^ 32 := by
  rw [shDigest_bytes, List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append, length_leBytes,
    leBytes_drop _ (by norm_num), show 16 - 11 = 5 from rfl, show 27 - 16 = 11 from rfl, leBytes_take (by norm_num),
    leNat_leBytes, pow256, pow256]

/-- **The junk's numbers** are slices of `N1`. -/
theorem shJunkN_eq :
    shJunkN pk m σ 1 = shN pk m σ 1 / 2 ^ 120 % 2 ^ 8 ∧ shJunkN pk m σ 2 = shN pk m σ 1 / 2 ^ 40 % 2 ^ 6 ∧
      shJunkN pk m σ 3 = shN pk m σ 1 / 2 ^ 49 % 2 ^ 7 ∧ shJunkN pk m σ 4 = shN pk m σ 1 / 2 ^ 85 % 2 ^ 3 := by
  have b31 := shByte_eq (pk := pk) (m := m) (σ := σ) (b := 31) (by norm_num)
  have b21 := shByte_eq (pk := pk) (m := m) (σ := σ) (b := 21) (by norm_num)
  have b22 := shByte_eq (pk := pk) (m := m) (σ := σ) (b := 22) (by norm_num)
  have b26 := shByte_eq (pk := pk) (m := m) (σ := σ) (b := 26) (by norm_num)
  norm_num at b31 b21 b22 b26
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [shJunkN, List.getD_cons_succ, List.getD_cons_zero] <;> omega

/-! ### The digest's commands -/

variable {rd : Reader} {bb p : E}

theorem shKv_funext : shKv pk m σ = kvOf (shN pk m σ 0) (shN pk m σ 1) := funext shKv_eq

theorem shAcc_eq (q s : ℕ) :
    shAcc pk m σ q s = wordN (xorL ((List.range (s + 1)).map fun s' => spCst s' (kvOf (shN pk m σ 0) (shN pk m σ 1) s') q)) := by
  unfold shAcc
  rw [shKv_funext]

theorem spWrites_late_zero : ∀ s < 39, 26 ≤ s → spWrites 0 s = false := by decide +kernel

/-- Cell `0`'s accumulator at step `25` is the cell. -/
theorem acc0_eq : shAcc pk m σ 0 25 = shDig pk m σ 0 := by
  have hc := (sp_cells_nat (shN_lt (pk := pk) (m := m) (σ := σ) 0) (shN_lt (pk := pk) (m := m) (σ := σ) 1)).1
  have hz := xorL_range_skip (fun j => spCst j (kvOf (shN pk m σ 0) (shN pk m σ 1) j) 0) 26 13
    fun j h1 h2 => spCst_zero j (by omega) _ (kvOf_lt _ _ j (by omega)) 0 (by norm_num) (spWrites_late_zero j (by omega) h1)
  have h26 : xorL ((List.range 26).map fun j => spCst j (kvOf (shN pk m σ 0) (shN pk m σ 1) j) 0) =
      shN pk m σ 0 := by
    calc _ = xorL ((List.range (26 + 13)).map fun j => spCst j (kvOf (shN pk m σ 0) (shN pk m σ 1) j) 0) := hz.symm
      _ = spX (kvOf (shN pk m σ 0) (shN pk m σ 1)) 0 := rfl
      _ = shN pk m σ 0 := hc.symm
  rw [shDig_eq, shAcc_eq, show 25 + 1 = 26 from rfl, h26, wordN_eq (shN_lt 0)]

/-- Cell `1`'s accumulator at step `38` is the constants' sum. -/
theorem acc1_eq : shAcc pk m σ 1 38 = eOfNat192 (spX (kvOf (shN pk m σ 0) (shN pk m σ 1)) 1) := by
  rw [shAcc_eq]
  exact wordN_eq (spX_lt (kvOf_lt _ _) (by norm_num))

theorem mul_word_pow {s v : ℕ} (h : 2 ^ s * v < 2 ^ 64) :
    word v 0 * word (2 ^ s) 0 = eOfNat192 (2 ^ s * v) := by
  rw [mul_comm, word_two_pow_mul h, word_eq0 h]

theorem d1_num {N1 X j0 j1 j2 j3 j4 : ℕ} (hN : N1 = X ^^^ spJ1 N1) (h1 : j1 = N1 / 2 ^ 120 % 2 ^ 8)
    (h2 : j2 = N1 / 2 ^ 40 % 2 ^ 6) (h3 : j3 = N1 / 2 ^ 49 % 2 ^ 7) (h4 : j4 = N1 / 2 ^ 85 % 2 ^ 3)
    (h0 : j0 = N1 / 2 ^ 88 % 2 ^ 32) :
    X ^^^ 2 ^ 40 * j2 ^^^ 2 ^ 49 * j3 ^^^ 2 ^ 64 * (2 ^ 21 * j4 ^^^ 2 ^ 24 * j0 ^^^ 2 ^ 56 * j1) = N1 := by
  rw [mul_two_pow_xor, mul_two_pow_xor]
  have e2 : 2 ^ 40 * j2 = N1 / 2 ^ 40 % 2 ^ 6 * 2 ^ 40 := by rw [h2, Nat.mul_comm]
  have e3 : 2 ^ 49 * j3 = N1 / 2 ^ 49 % 2 ^ 7 * 2 ^ 49 := by rw [h3, Nat.mul_comm]
  have e4 : 2 ^ 64 * (2 ^ 21 * j4) = N1 / 2 ^ 85 % 2 ^ 3 * 2 ^ 85 := by rw [h4]; ring
  have e0 : 2 ^ 64 * (2 ^ 24 * j0) = N1 / 2 ^ 88 % 2 ^ 32 * 2 ^ 88 := by rw [h0]; ring
  have e1 : 2 ^ 64 * (2 ^ 56 * j1) = N1 / 2 ^ 120 % 2 ^ 8 * 2 ^ 120 := by rw [h1]; ring
  rw [e2, e3, e4, e0, e1]
  conv_rhs => rw [hN]
  unfold spJ1
  ac_rfl

theorem sph_d1_eval {ρ : SphName → E} (hd : ρ (.d 1) = shDig pk m σ 1)
    (hacc : ρ (.acc 1 38) = eOfNat192 (spX (kvOf (shN pk m σ 0) (shN pk m σ 1)) 1))
    (ht : ∀ j, ρ (.tmp j) = word (shJunkN pk m σ j) 0) (hj : ρ (.junk 0) = shJunk pk m σ 0) :
    ρ (.d 1) = (Tm.add (Tm.add (Tm.add (sv (.acc 1 38)) (Tm.mul (sv (.tmp 2)) (kn (2 ^ 40))))
        (Tm.mul (sv (.tmp 3)) (kn (2 ^ 49)))) (Tm.mul yTm (Tm.add (Tm.add (Tm.mul (sv (.tmp 4)) (kn (2 ^ 21)))
          (Tm.mul (sv (.junk 0)) (kn (2 ^ 24)))) (Tm.mul (sv (.tmp 1)) (kn (2 ^ 56)))))).eval ρ := by
  have hc := (sp_cells_nat (shN_lt (pk := pk) (m := m) (σ := σ) 0) (shN_lt (pk := pk) (m := m) (σ := σ) 1)).2
  obtain ⟨b1, b2, b3, b4⟩ := shJunkN_eq (pk := pk) (m := m) (σ := σ)
  have b0 := shJunk0_num (pk := pk) (m := m) (σ := σ)
  have hlt0 : leNat (((shDigest pk m σ).drop 27).take 4) < 2 ^ 32 := by
    have := leNat_take_lt ((shDigest pk m σ).drop 27) 4
    simpa using this
  have hj0 : shJunk pk m σ 0 = word (shN pk m σ 1 / 2 ^ 88 % 2 ^ 32) 0 := by
    simp only [shJunk, ↓reduceIte]
    rw [sph_lowBytesWord_eq, List.take_of_length_le (by simp), b0]
  show ρ (.d 1) = ρ (.acc 1 38) + ρ (.tmp 2) * word (2 ^ 40) 0 + ρ (.tmp 3) * word (2 ^ 49) 0 +
    yW * (ρ (.tmp 4) * word (2 ^ 21) 0 + ρ (.junk 0) * word (2 ^ 24) 0 + ρ (.tmp 1) * word (2 ^ 56) 0)
  rw [hd, hacc, ht, ht, ht, ht, hj, hj0, shDig_eq]
  have bn := shN_lt (pk := pk) (m := m) (σ := σ) 1
  have l2 : shJunkN pk m σ 2 < 2 ^ 6 := by rw [b2]; exact Nat.mod_lt _ (by norm_num)
  have l3 : shJunkN pk m σ 3 < 2 ^ 7 := by rw [b3]; exact Nat.mod_lt _ (by norm_num)
  have l4 : shJunkN pk m σ 4 < 2 ^ 3 := by rw [b4]; exact Nat.mod_lt _ (by norm_num)
  have l1 : shJunkN pk m σ 1 < 2 ^ 8 := by rw [b1]; exact Nat.mod_lt _ (by norm_num)
  have l0 : shN pk m σ 1 / 2 ^ 88 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  rw [mul_word_pow (by omega), mul_word_pow (by omega), mul_word_pow (by omega), mul_word_pow (by omega),
    mul_word_pow (by omega), ← eOfNat192_xor, ← eOfNat192_xor, ← eOfNat192_xor, ← eOfNat192_xor, yW_eq,
    y_mul_eOfNat192 (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (by omega) (by omega)) (by omega)), ← eOfNat192_xor]
  congr 1
  exact (d1_num hc b1 b2 b3 b4 rfl).symm

theorem shJunkN_lt {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 4) : shJunkN pk m σ j < 256 := by
  have b := (shByte pk m σ 31)
  interval_cases j <;> simp only [shJunkN, List.getD_cons_succ, List.getD_cons_zero] <;>
    first
    | exact UInt8.toNat_lt _
    | (have := UInt8.toNat_lt ((shDigest pk m σ).getD 21 0); unfold shByte at *; omega)
    | (have := UInt8.toNat_lt ((shDigest pk m σ).getD 22 0); unfold shByte at *; omega)
    | (have := UInt8.toNat_lt ((shDigest pk m σ).getD 26 0); unfold shByte at *; omega)

/-- **The digest's commands hold**: the junk's bytes in the window table, the cells the sums. -/
theorem sph_digest (hbb : ∀ v < 256, LoadHolds rd bb v (word v 0)) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spDigest := by
  have hld : ∀ j, 1 ≤ j → j ≤ 4 →
      Cmd.Sat rd (sphHonest pk m σ rd bb p) (spJunkByte j) := by
    intro j h1 h2
    show LoadHolds rd (bb * shJunk pk m σ j) 0 (word (shJunkN pk m σ j) 0)
    have hj : shJunk pk m σ j = Prover.count (shJunkN pk m σ j) := by
      simp [shJunk, show j ≠ 0 by omega]
    rw [hj, count_eq]
    exact sh_loadHolds_mul_gen (hbb _ (shJunkN_lt h1 h2))
  unfold spDigest
  refine ⟨?_, hld 2 (by norm_num) (by norm_num), hld 3 (by norm_num) (by norm_num),
    hld 4 (by norm_num) (by norm_num), hld 1 (by norm_num) (by norm_num), ?_, trivial⟩
  · show shDig pk m σ 0 = shAcc pk m σ 0 25
    exact acc0_eq.symm
  · exact sph_d1_eval (pk := pk) (m := m) (σ := σ) rfl acc1_eq (fun _ => rfl) rfl

end Digest

end
end LeanVM.Guest.B1.Sig
