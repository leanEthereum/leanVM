module

public import Elf.X64.Sym
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues

/-!
# The hint map's drop: the group mask's arithmetic

The drop keeps a group's mask of full buckets in BX: the complement of `VPMOVMSKB`'s 16 bits
(`nlo`). These lemmas give the values the blocks compute from it: the complement (`not32_lo`,
`mergeXor_lo`, `xorZero`), the test (`andZero`), the lowest bit cleared (`clr_lo`), its index
(`ctz32_lo`) times 32 (`ctzShl`), and the bits of a group's mask (`nlo_grp`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The complement of a value's low 16 bits. -/
def nlo (x : BitVec 64) : Nat := (~~~(x.setWidth 16)).toNat

end

public section

theorem nlo_testBit (x : BitVec 64) {j : Nat} (hj : j < 16) : (nlo x).testBit j = !x.getLsbD j := by
  unfold nlo
  rw [BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.getLsbD_setWidth]
  simp [hj]

theorem nlo_lt (x : BitVec 64) : nlo x < 2 ^ 16 := (~~~(x.setWidth 16)).isLt

theorem not32_lo (x : BitVec 64) : (UnOp.apply .not .W32 x).toNat % 2 ^ 16 = nlo x := by
  simp only [UnOp.apply, ext, low, nlo, Width.bits]
  bv_omega

theorem low_xor_ones (x : BitVec 64) :
    low .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)) = ~~~(x.setWidth 16) := by
  have hc : low .W16 (BitVec.ofNat 64 18446744073709551615) = BitVec.allOnes 16 := by decide
  simp only [BinOp.apply, hc, BitVec.xor_allOnes]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth]
  have := (~~~(x.setWidth 16)).isLt
  omega

theorem replaceLow_lo (y : BitVec 64) (v : BitVec 16) : (y.replaceLow v).toNat % 2 ^ 16 = v.toNat := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 16 (64 - 16) y) ++ v).toNat % 2 ^ 64 % 2 ^ 16 = v.toNat
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt, Nat.shiftLeft_eq]
  have := v.isLt
  omega

theorem mergeXor_lo (x y : BitVec 64) :
    (BinOp.apply .merge .W16 y (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615))).toNat % 2 ^ 16 =
      nlo x := by
  show (y.replaceLow (low .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)))).toNat % 2 ^ 16 = _
  rw [low_xor_ones, replaceLow_lo, nlo]

theorem xorZero (x : BitVec 64) :
    CmpOp.apply .eq .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 0) =
      decide (nlo x = 0) := by
  rw [CmpOp.apply, low_xor_ones, nlo, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
    ← BitVec.toNat_inj]
  simp [low, Width.bits]

theorem andZero (x : BitVec 64) :
    CmpOp.apply .eq .W16 (BinOp.apply .and .W16 x x) (BitVec.ofNat 64 0) = decide (x.toNat % 2 ^ 16 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, ext, low, Width.bits, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor <;> intro h <;> bv_omega

/-- **`tzcnt` on 32 bits** of a value whose low 16 bits are not zero: the lowest set bit of the low
16 bits. -/
theorem ctz32_lo (x : BitVec 64) (h0 : x.toNat % 2 ^ 16 ≠ 0) :
    (x.toNat % 2 ^ 16).testBit (UnOp.apply .ctz .W32 x).toNat = true ∧
      (∀ j < (UnOp.apply .ctz .W32 x).toNat, (x.toNat % 2 ^ 16).testBit j = false) ∧
      (UnOp.apply .ctz .W32 x).toNat < 16 := by
  have hc : (UnOp.apply .ctz .W32 x).toNat = (low .W32 x).ctz.toNat := toNat_ext _ _
  rw [hc]
  have hbit : ∀ j, (x.toNat % 2 ^ 16).testBit j = (decide (j < 16) && (low .W32 x).getLsbD j) := by
    intro j
    rw [Nat.testBit_mod_two_pow, low, BitVec.getLsbD_setWidth, ← BitVec.testBit_toNat]
    by_cases hj : j < 16
    · simp [hj, show j < Width.bits .W32 by simp [Width.bits]; omega]
    · simp [hj]
  obtain ⟨j0, hj0, hb0⟩ : ∃ j, j < 16 ∧ (x.toNat % 2 ^ 16).testBit j = true := by
    by_contra hc'
    simp only [not_exists, not_and, Bool.not_eq_true] at hc'
    exact h0 (Nat.eq_of_testBit_eq fun j ↦ by
      rcases Nat.lt_or_ge j 16 with h | h
      · simpa using hc' j h
      · rw [Nat.testBit_mod_two_pow]; simp [show ¬ j < 16 by omega])
  have hne : low .W32 x ≠ 0#32 := fun e ↦ by
    rw [hbit, e] at hb0
    simp at hb0
  have hlow := fun j (hj : j < (low .W32 x).ctz.toNat) ↦ BitVec.getLsbD_false_of_lt_ctz (x := low .W32 x) hj
  have hle : (low .W32 x).ctz.toNat ≤ j0 := by
    by_contra hlt
    rw [hbit, hlow j0 (by omega)] at hb0
    simp at hb0
  refine ⟨?_, fun j hj ↦ by rw [hbit, hlow j hj]; simp, by omega⟩
  rw [hbit, BitVec.getLsbD_true_ctz_of_ne_zero hne]
  simp only [Bool.and_true, decide_eq_true_eq]
  omega

/-- The index of the lowest bit times 32 (`shl $5` on 32 bits), the index below 16. -/
theorem ctzShl (v : BitVec 64) (hv : v.toNat < 16) :
    (BinOp.apply .shl .W32 v (BitVec.ofNat 64 5)).toNat = 32 * v.toNat := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, hs]
  rw [toNat_ext, BitVec.toNat_shiftLeft, toNat_low, Nat.shiftLeft_eq]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  omega

/-- Adding `2^64 - 1` subtracts one from a nonzero value. A `BitVec` subtraction, not `omega` over
`2^64`, whose kernel check runs out of memory. -/
theorem add_ones_toNat (x : BitVec 64) (hx : x.toNat ≠ 0) :
    (x + BitVec.ofNat 64 18446744073709551615).toNat = x.toNat - 1 := by
  have hc : BitVec.ofNat 64 18446744073709551615 = -1#64 := by decide
  have h1 : (1#64).toNat = 1 := rfl
  rw [hc, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, h1]; exact Nat.one_le_iff_ne_zero.mpr hx), h1]

/-- **The lowest set bit cleared** (`leal -1(%rbx), %eax; andl %ebx, %eax`), in the low 16 bits. -/
theorem clr_lo (x : BitVec 64) (h0 : x.toNat % 2 ^ 16 ≠ 0) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 x
      (BitVec.ofNat 64 18446744073709551615))) x).toNat % 2 ^ 16 =
      (x.toNat % 2 ^ 16) &&& (x.toNat % 2 ^ 16 - 1) := by
  have hx1 : (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615)).toNat = x.toNat - 1 := by
    show (ext .W64 (low .W64 x + low .W64 (BitVec.ofNat 64 18446744073709551615))).toNat = _
    rw [low_W64, low_W64, ext_W64]
    exact add_ones_toNat x fun h ↦ h0 (by rw [h, Nat.zero_mod])
  generalize BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615) = y at hx1 ⊢
  simp only [BinOp.apply, UnOp.apply]
  rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, toNat_ext, toNat_low, hx1]
  simp only [Width.bits]
  -- `x` only through `x.toNat`: `omega` sees no `2^64` bound.
  generalize x.toNat = n at h0 ⊢
  have hm1 : (n - 1) % 2 ^ 16 = n % 2 ^ 16 - 1 := by omega
  rw [← hm1]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
  by_cases hj : j < 16
  · simp [hj, show j < 32 by omega, Bool.and_comm]
  · simp [hj]

/-- Byte `q` of a region's two lanes. -/
theorem byteV_reg [Kraken.Labels] {env : Env} (r : Nat) {q : Nat} (hq : q < 16) :
    Pool.Fixups.byteV env [.load r 0 8, .load r 8 8] q =
      ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt [.load r 0 8, .load r 8 8] (q / 8) = .load r (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt]
  have hb := byteOf_load (env := env) (r := r) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [Pool.Fixups.byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- **A group's mask of full buckets**: bit `j` of the complement of `VPMOVMSKB` on region `r`'s 16
bytes is set exactly when byte `j` is below `0x80`. -/
theorem nlo_grp [Kraken.Labels] {env : Env} (r : Nat) {j : Nat} (hj : j < 16) :
    (nlo ((movmskB 16 [.load r 0 8, .load r 8 8]).eval env)).testBit j =
      decide (((env.mem0.get? (env.base r + BitVec.ofNat 64 j)).getD 0).toNat < 0x80) := by
  rw [nlo_testBit _ hj, Pool.Fixups.movmskB_getLsbD (by decide), byteV_reg r hj]
  have := ((env.mem0.get? (env.base r + BitVec.ofNat 64 j)).getD 0).toNat_lt
  generalize ((env.mem0.get? (env.base r + BitVec.ofNat 64 j)).getD 0).toNat = b at this ⊢
  simp only [hj, decide_true, Bool.true_and]
  by_cases hb : b < 128
  · rw [Nat.testBit_lt_two_pow (show b < 2 ^ 7 by omega)]
    simp [hb]
  · obtain ⟨c, rfl⟩ : ∃ c, b = 2 ^ 7 + c := ⟨b - 128, by omega⟩
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show c < 2 ^ 7 by omega)]
    simp

end

end ProverX64V3Clmul.Shim.Drop.Hints
