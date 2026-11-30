module

public import X86.Pilot.NC35FinDefs

/-!
# `Terms::project`'s pool task (`New_call_35`): the transposition's bits

`transpose_s_hat`'s inner loop takes the lowest set bit of the 128-bit value `lo`, `hi` (`TZCNT`, index `idx`) and
clears it (`x & (x - 1)` with the borrow into `hi`): the bits left are the old ones but `idx` (`xclr`), fewer as a
number (`clr_lt`); the table gains bit `n` at word `idx` (`tX_clr`); with no bit left the slice is done (`tX_done`).
-/

namespace X86.Pilot.NC35FinRingBits

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35FinDefs

@[expose] public section

/-- Bit `j ≥ i` of `m - 1`, `i` the lowest set bit of `m`. -/
theorem sub1_bit {m i j : Nat} (hz : m % 2 ^ i = 0) (hb : m.testBit i = true) (hj : i ≤ j) :
    (m - 1).testBit j = (m.testBit j != decide (j = i)) := by
  have h := Nat.div_add_mod m (2 ^ i)
  rw [hz, Nat.add_zero] at h
  generalize m / 2 ^ i = c at h
  subst h
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  have hc : (2 ^ i * c + 0).testBit i = true := hb
  rw [Nat.testBit_two_pow_mul_add c hp, ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl i)), Nat.sub_self,
    Nat.testBit_zero] at hc
  have hc1 : c % 2 = 1 := of_decide_eq_true hc
  generalize hP : 2 ^ i = p at hp
  have hpc : p * c = p * (c - 1) + p := by
    rw [← Nat.mul_succ]; congr 1; omega
  have e1 : p * c - 1 = p * (c - 1) + (p - 1) := by omega
  have e0 : p * c = p * c + 0 := rfl
  rw [e1, e0, ← hP, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ i - 1 < 2 ^ i),
    Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos i), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have ea : c - 1 = 2 ^ 1 * (c / 2) + 0 := by omega
  have eb : c = 2 ^ 1 * (c / 2) + 1 := by omega
  have L : (c - 1).testBit (j - i) = if j - i < 1 then false else (c / 2).testBit (j - i - 1) := by
    rw [ea, Nat.testBit_two_pow_mul_add _ (by decide)]
    split <;> simp
  have R : c.testBit (j - i) = if j - i < 1 then true else (c / 2).testBit (j - i - 1) := by
    conv => lhs; rw [eb]
    rw [Nat.testBit_two_pow_mul_add _ (by decide)]
    split
    · rename_i h; rw [show j - i = 0 by omega]; rfl
    · rfl
  rw [L, R]
  by_cases h : j = i
  · subst h; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp [h]

theorem dec_eq (x : BitVec 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) x = x - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h1, Width.bits, Nat.reducePow]
  all_goals omega

theorem addC_eq (x : BitVec 64) :
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) x = decide (x ≠ 0) := by
  by_cases h : x = 0
  · subst h; decide
  · have hx : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have hl := x.isLt
    simp only [CmpOp.apply, low_W64, BitVec.unsigned, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits,
      Nat.reducePow, ne_eq, h, not_false_eq_true, decide_true, bne_iff_ne]
    omega

theorem ctz_lt64 {x : BitVec 64} (h : x ≠ 0) : x.ctz.toNat < 64 := by
  have h' := BitVec.ctz_lt_iff_ne_zero.mpr h
  rw [BitVec.lt_def, show ((64 : Nat) : BitVec 64).toNat = 64 from rfl] at h'
  exact h'

/-- Bit `j` of `x - 1` at or above `x`'s lowest set bit. -/
theorem bit_dec {x : BitVec 64} (hx : x ≠ 0) {j : Nat} (hj : x.ctz.toNat ≤ j) :
    (x - 1).getLsbD j = (x.getLsbD j != decide (j = x.ctz.toNat)) := by
  have hx0 : x.toNat ≠ 0 := fun e => hx (BitVec.eq_of_toNat_eq e)
  have e : (x - 1).toNat = x.toNat - 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_sub, h1]; have := x.isLt; omega
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, e]
  refine sub1_bit ?_ ?_ hj
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hk : k < x.ctz.toNat
    · rw [BitVec.testBit_toNat, BitVec.getLsbD_false_of_lt_ctz hk]; simp
    · simp [hk]
  · rw [BitVec.testBit_toNat]; exact BitVec.getLsbD_true_ctz_of_ne_zero hx

/-- The lowest set bit's index of the 128-bit value `lo`, `hi`. -/
def idx (lo hi : BitVec 64) : Nat := if lo ≠ 0 then lo.ctz.toNat else 64 + hi.ctz.toNat

/-- The value with its lowest set bit cleared, as the binary computes it. -/
def clo (lo : BitVec 64) : BitVec 64 := lo &&& (lo - 1)
def chi (lo hi : BitVec 64) : BitVec 64 := if lo = 0 then hi &&& (hi - 1) else hi

theorem idx_lt {lo hi : BitVec 64} (hne : lo ≠ 0 ∨ hi ≠ 0) : idx lo hi < 128 := by
  unfold idx
  split
  · rename_i h; have := ctz_lt64 h; omega
  · rename_i h; have := ctz_lt64 (hne.resolve_left h); omega

theorem and_dec {x : BitVec 64} (hx : x ≠ 0) {j : Nat} :
    (x &&& (x - 1)).getLsbD j = (x.getLsbD j && decide (j ≠ x.ctz.toNat)) := by
  rw [BitVec.getLsbD_and]
  by_cases hj : j < x.ctz.toNat
  · rw [BitVec.getLsbD_false_of_lt_ctz hj]; simp
  · rw [bit_dec hx (by omega)]
    cases x.getLsbD j <;> by_cases h : j = x.ctz.toNat <;> simp [h]

/-- **The bits left**: the old ones but the lowest. -/
theorem xclr {lo hi : BitVec 64} (hne : lo ≠ 0 ∨ hi ≠ 0) {w : Nat} (hw : w < 128) :
    xbit (clo lo) (chi lo hi) w = (xbit lo hi w && decide (w ≠ idx lo hi)) := by
  unfold xbit clo chi idx
  by_cases hl : lo = 0
  · have hh := hne.resolve_left fun h' => h' hl
    subst hl
    by_cases h64 : w < 64
    · simp [h64]
    · simp only [h64, ↓reduceIte, ne_eq, not_true_eq_false]
      rw [and_dec hh]
      have := ctz_lt64 hh
      congr 1
      simp only [decide_eq_decide]
      omega
  · have hc := ctz_lt64 hl
    by_cases h64 : w < 64
    · simp only [h64, ↓reduceIte, ne_eq, hl, not_false_eq_true]
      rw [and_dec hl, Nat.mod_eq_of_lt h64]
    · simp only [h64, ↓reduceIte, ne_eq, hl, not_false_eq_true]
      rw [show decide (¬w = lo.ctz.toNat) = true by simp; omega, Bool.and_true]

theorem xbit_idx {lo hi : BitVec 64} (hne : lo ≠ 0 ∨ hi ≠ 0) : xbit lo hi (idx lo hi) = true := by
  unfold xbit idx
  by_cases hl : lo = 0
  · have hh := hne.resolve_left fun h' => h' hl
    have := ctz_lt64 hh
    simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, show ¬(64 + hi.ctz.toNat < 64) by omega]
    rw [show (64 + hi.ctz.toNat) % 64 = hi.ctz.toNat by omega]
    exact BitVec.getLsbD_true_ctz_of_ne_zero hh
  · have := ctz_lt64 hl
    simp only [hl, ne_eq, not_false_eq_true, ↓reduceIte, this, Nat.mod_eq_of_lt this]
    exact BitVec.getLsbD_true_ctz_of_ne_zero hl

theorem and_lt {x : BitVec 64} (hx : x ≠ 0) : (x &&& (x - 1)).toNat < x.toNat := by
  have hle : (x &&& (x - 1)).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  refine Nat.lt_of_le_of_ne hle fun e => ?_
  have h1 := and_dec hx (j := x.ctz.toNat)
  rw [BitVec.eq_of_toNat_eq e, BitVec.getLsbD_true_ctz_of_ne_zero hx] at h1
  simp at h1

/-- **Fewer bits** as a 128-bit number. -/
theorem clr_lt {lo hi : BitVec 64} (hne : lo ≠ 0 ∨ hi ≠ 0) :
    (chi lo hi).toNat * 2 ^ 64 + (clo lo).toNat < hi.toNat * 2 ^ 64 + lo.toNat := by
  unfold chi clo
  split
  · rename_i hl
    have := and_lt (hne.resolve_left fun h' => h' hl)
    subst hl
    have h0 : ((0 : BitVec 64) &&& ((0 : BitVec 64) - 1)).toNat = 0 := by decide
    rw [h0]
    omega
  · rename_i hl
    have := and_lt hl
    omega

/-- `bsum` of `n` bits is below `2 ^ n`. -/
theorem bsum_lt (f : Nat → Bool) (n : Nat) : bsum f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => unfold bsum; rw [Nat.pow_succ]; split <;> omega

/-- **The table gains bit `n` at word `idx`.** -/
theorem tX_clr {R : Run} {n : Nat} {lo hi : BitVec 64} (hne : lo ≠ 0 ∨ hi ≠ 0)
    (hsub : ∀ w < 128, xbit lo hi w = true → sbit R n w = true) {w : Nat} (hw : w < 128) :
    tX R n (clo lo) (chi lo hi) w = tX R n lo hi w ||| (if w = idx lo hi then BitVec.ofNat 64 (2 ^ n) else 0) := by
  unfold tX
  rw [xclr hne hw]
  by_cases h : w = idx lo hi
  · subst h
    have hx := xbit_idx hne
    rw [hsub _ hw hx, hx]
    simp
  · simp [h]

/-- **No bit left**: the slice done. -/
theorem tX_done {R : Run} {n w : Nat} (hn : n < 64) : tX R n 0 0 w = tT R (n + 1) w := by
  unfold tX tT xbit
  have hx : (if w < 64 then (0 : BitVec 64) else 0).getLsbD (w % 64) = false := by split <;> simp
  rw [hx]
  simp only [bsum, Bool.not_false, Bool.and_true]
  by_cases hs : sbit R n w = true
  · simp only [hs, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hb := bsum_lt (fun n' => sbit R n' w) n
    have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
    have hp' : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega), Nat.or_two_pow_eq_add_of_lt hb]
  · simp [hs]

end

end X86.Pilot.NC35FinRingBits
