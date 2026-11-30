module

public import X86Bridge.WitXHash

/-!
# leanXMSS's codeword check: the x86 model's is `formal/`'s

The binary's `is_codeword` (`WotsCodeword.isCodeword`: no bit at 116 or above, and the digits' sum counted as the
low bits' population plus twice the high bits') is `formal/`'s `Codeword.Valid` (`isCodeword_iff`), and its digits
(`WotsCodeword.digit`) are `formal/`'s `digestDigits` (`digit_eq`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86.Pilot.WotsCodeword (isCodeword digit LOW)

/-! ## Digits -/

theorem div4_bits (n j : ℕ) :
    n / 2 ^ (2 * j) % 4 = (n.testBit (2 * j)).toNat + 2 * (n.testBit (2 * j + 1)).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  generalize n / 2 ^ (2 * j) = q
  by_cases h0 : q % 2 = 1 <;> by_cases h1 : q / 2 % 2 = 1 <;> simp [h0, h1] <;> omega

/-- Digit `i` from the bits `2 i` and `2 i + 1`. -/
theorem digit_bits (d : BitVec 128) (i : ℕ) :
    digit d i = (d.getLsbD (2 * i)).toNat + 2 * (d.getLsbD (2 * i + 1)).toNat := by
  unfold digit
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (BitVec.ofNat 128 3).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, div4_bits, BitVec.getLsbD, BitVec.getLsbD]

/-- **A digit is `formal/`'s**: `digestDigits`' digit `i` is the binary's. -/
theorem digit_eq (d : HashSig.Digest) (i : Fin 58) : (HashSig.digestDigits d i).val = digit d i.val := by
  refine Eq.trans ?_ (digit_bits d i.val).symm
  unfold HashSig.digestDigits
  rw [BitVec.val_toFin, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show HashSig.winternitzBits = 2 from rfl,
    div4_bits]
  rfl

/-! ## The population counts -/

theorem cpopNatRec_sum {w : ℕ} (x : BitVec w) :
    ∀ n, x.cpopNatRec n 0 = ∑ i ∈ Finset.range n, (x.getLsbD i).toNat
  | 0 => rfl
  | n + 1 => by
    rw [BitVec.cpopNatRec_succ, Nat.zero_add, show (x.getLsbD n).toNat = 0 + (x.getLsbD n).toNat from
      (Nat.zero_add _).symm, BitVec.cpopNatRec_add, cpopNatRec_sum x n, Finset.sum_range_succ]

theorem cpop_sum {w : ℕ} (x : BitVec w) : x.cpop.toNat = ∑ i ∈ Finset.range w, (x.getLsbD i).toNat := by
  rw [BitVec.toNat_cpop, cpopNatRec_sum]

theorem sum_pairs (f : ℕ → ℕ) :
    ∀ n, ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1))
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, sum_pairs f n,
      Finset.sum_range_succ, Nat.add_assoc]

theorem low_bit : ∀ i < 128, LOW.getLsbD i = decide (i % 2 = 0) := by decide +kernel

/-- The binary's two counts of a word with no bit at 116 or above. -/
theorem counts (d : BitVec 128) (h : d.toNat < 2 ^ 116) :
    (d &&& LOW).cpop.toNat = ∑ j ∈ Finset.range 58, (d.getLsbD (2 * j)).toNat ∧
      (d &&& ~~~LOW).cpop.toNat = ∑ j ∈ Finset.range 58, (d.getLsbD (2 * j + 1)).toNat := by
  have hz : ∀ i, 116 ≤ i → d.getLsbD i = false := fun i hi => by
    rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))]
  have tail : ∀ g : ℕ → ℕ, (∀ j, 58 ≤ j → g j = 0) →
      ∑ j ∈ Finset.range 64, g j = ∑ j ∈ Finset.range 58, g j := fun g hg => by
    have h6 : ∑ k ∈ Finset.range 6, g (58 + k) = 0 := Finset.sum_eq_zero fun k _ => hg _ (by omega)
    rw [show 64 = 58 + 6 from rfl, Finset.sum_range_add, h6, Nat.add_zero]
  refine ⟨?_, ?_⟩
  · rw [cpop_sum, show Finset.range 128 = Finset.range (2 * 64) from rfl, sum_pairs, ← tail]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, low_bit _ (by omega), low_bit _ (by omega)]
      simp
    · intro j hj
      rw [hz _ (by omega)]
      rfl
  · rw [cpop_sum, show Finset.range 128 = Finset.range (2 * 64) from rfl, sum_pairs, ← tail]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_not,
        low_bit _ (by omega), low_bit _ (by omega)]
      simp [show 2 * j < 128 by omega, show 2 * j + 1 < 128 by omega]
    · intro j hj
      rw [hz _ (by omega)]
      rfl

/-- The sum of the 58 digits. -/
theorem digitSum (d : BitVec 128) :
    LeanXmss.Codeword.sum (HashSig.digestDigits d) =
      ∑ j ∈ Finset.range 58, (d.getLsbD (2 * j)).toNat +
        2 * ∑ j ∈ Finset.range 58, (d.getLsbD (2 * j + 1)).toNat := by
  unfold LeanXmss.Codeword.sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun j => (d.getLsbD (2 * j)).toNat +
    2 * (d.getLsbD (2 * j + 1)).toNat) 58]
  exact Finset.sum_congr rfl fun i _ => (digit_eq d i).trans (digit_bits d i.val)

/-- **The binary's codeword check is `formal/`'s.** -/
theorem isCodeword_iff (d : BitVec 128) : LeanXmss.Codeword.Valid d ↔ isCodeword d = true := by
  unfold LeanXmss.Codeword.Valid isCodeword
  have hs : (d >>> 116 == 0) = decide (d.toNat / 2 ^ 116 = 0) := by
    by_cases h : d.toNat / 2 ^ 116 = 0
    · rw [decide_eq_true h, beq_iff_eq]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]; rfl)
    · rw [decide_eq_false h, beq_eq_false_iff_ne]
      intro h1
      apply h
      have := congrArg BitVec.toNat h1
      rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  rw [hs, show HashSig.winternitzBits * LeanXmss.chainCount = 116 from rfl, Bool.and_eq_true, decide_eq_true_iff,
    beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : d.toNat < 2 ^ 116 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 116)).mp h1
    obtain ⟨c1, c2⟩ := counts d hlt
    refine ⟨h1, ?_⟩
    rw [c1, c2, ← digitSum, h2]
    rfl
  · rintro ⟨h1, h2⟩
    have hlt : d.toNat < 2 ^ 116 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 116)).mp h1
    obtain ⟨c1, c2⟩ := counts d hlt
    refine ⟨h1, ?_⟩
    rw [digitSum, ← c1, ← c2, h2]
    rfl

/-- `Codeword.decode` succeeds exactly where the binary's check passes. -/
theorem decode_isSome (d : BitVec 128) : (LeanXmss.Codeword.decode d).isSome = isCodeword d := by
  unfold LeanXmss.Codeword.decode
  by_cases h : LeanXmss.Codeword.Valid d
  · rw [ite_eq_left h, (isCodeword_iff d).mp h]
    rfl
  · rw [ite_eq_right h]
    cases hc : isCodeword d
    · rfl
    · exact absurd ((isCodeword_iff d).mpr hc) h

end X86Bridge.Wit

end
