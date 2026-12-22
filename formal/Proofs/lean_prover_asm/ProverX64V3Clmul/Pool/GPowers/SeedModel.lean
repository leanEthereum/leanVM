module

public import ProverX64V3Clmul.Pool.GPowers.Model
public import ProverAsm.FieldE.F64
public import ProverAsm.Field.Reduce

/-!
# What the seed's loop computes

The seed's loop (`L12` to `L16`) is `F64::pow(g, x)` inlined: square-and-multiply on the exponent,
low bit first (`powAcc`), the product `mul64` and the square `square64` of
`ProverAsm.FieldE.F64`, so that it ends with `g^x`'s word (`gWord_eq_powAcc`, through `K`:
`kOf_powAcc`, `kOf_gWord`).

The assembly writes both operations its own way:
- the square (`sqAsm`): `pdep` spreads the two halves of the word on the even bits (Kraken's
  `BitVec.pdep`, `pdep_eq`), then shifts and `xor`s, where the high half's spill is an `or`, the
  same as `reduce`'s `xor` on a word with no odd bit (`sqAsm_eq`);
- the product (`mulAsm`): one carry-less product, a second of its high word by `27`, and the high
  word of that, below `16` (`tailHigh_lt`), looked up in the constant's bytes (`spillByte`)
  (`mulAsm_eq`).
-/

namespace ProverX64V3Clmul.Pool.GPowers

open ProverAsm.FieldE LeanVM.Parameters

@[expose] public section

/-- `F64::pow`'s loop on an exponent `e`: while `e > 0`, multiply `r` by `b` at a set low bit,
square `b`, halve `e`. -/
def powAcc (r b : BitVec 64) (e : Nat) : BitVec 64 :=
  if e = 0 then r else powAcc (if e % 2 = 1 then mul64 r b else r) (square64 b) (e / 2)
termination_by e
decreasing_by omega

/-- The half-word spill of the square's high half, `(hi >> 60 | hi >> 61) ^ hi`. -/
def sqV (hi : BitVec 64) : BitVec 64 := ((hi >>> 60) ||| (hi >>> 61)) ^^^ hi

/-- The square's reduction as the assembly writes it, on the spread halves `lo` and `hi`. -/
def sqAsm (lo hi : BitVec 64) : BitVec 64 :=
  (((sqV hi <<< 4) ^^^ (sqV hi * 8#64)) ^^^ ((sqV hi + sqV hi) ^^^ lo)) ^^^ sqV hi

/-- Byte `c` of the constant `.LCPI766_0`: `c · 27`'s low word, `K.tailLow c`. -/
def spillByte (c : Nat) : Nat := (K.tailLow (UInt64.ofNat c)).toNat

/-- The high word of `r · b`, and the product as the assembly reduces it. -/
def mulHi (r b : BitVec 64) : BitVec 64 := (BitVec.clmul r b >>> 64).setWidth 64

def mulAsm (r b : BitVec 64) : BitVec 64 :=
  (BitVec.clmul r b).setWidth 64 ^^^ (BitVec.clmul (mulHi r b) 27#64).setWidth 64 ^^^
    BitVec.ofNat 64 (spillByte ((BitVec.clmul (mulHi r b) 27#64 >>> 64).setWidth 64).toNat)

end

public section

/-! ## The power -/

theorem powAcc_zero (r b : BitVec 64) : powAcc r b 0 = r := by
  rw [powAcc, ite_eq_left rfl]

theorem powAcc_pos (r b : BitVec 64) {e : Nat} (he : e ≠ 0) :
    powAcc r b e = powAcc (if e % 2 = 1 then mul64 r b else r) (square64 b) (e / 2) := by
  rw [powAcc, ite_eq_right he]

/-- **The loop multiplies `r` by `b^e`.** -/
theorem kOf_powAcc (e : Nat) : ∀ r b : BitVec 64, kOf (powAcc r b e) = kOf r * kOf b ^ e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro r b
    by_cases h0 : e = 0
    · rw [h0, powAcc_zero, pow_zero, mul_one]
    rw [powAcc_pos r b h0, ih _ (by omega), kOf_square64]
    split
    · obtain ⟨m, hm⟩ : ∃ m, e = 2 * m + 1 := ⟨e / 2, by omega⟩
      rw [kOf_mul64, hm, show (2 * m + 1) / 2 = m by omega]
      ring
    · obtain ⟨m, hm⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
      rw [hm, show 2 * m / 2 = m by omega]
      ring

theorem mulByG_eq_fieldE (v : BitVec 64) : mulByG v = ProverAsm.FieldE.mulByG v := by
  rw [mulByG, ProverAsm.FieldE.mulByG]
  congr 1
  cases h : v.msb
  · have : v >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := BitVec.msb_eq_false_iff_two_mul_lt.mp h
      simp
      omega
    rw [this]
    rfl
  · have : v >>> 63 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := BitVec.msb_eq_true_iff_two_mul_ge.mp h
      have := v.isLt
      simp
      omega
    rw [this]
    rfl

theorem kOf_gWord (x : Nat) : kOf (gWord x) = kOf 2#64 ^ x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [gWord, mulByG_eq_fieldE, kOf_mulByG, ih, pow_succ]

theorem kOf_injective {a b : BitVec 64} (h : kOf a = kOf b) : a = b :=
  congrArg (fun k : K ↦ k.lane.toBitVec) h

/-- **`g^x`'s word is the loop's** from `1` and `g`. -/
theorem gWord_eq_powAcc (x : Nat) : gWord x = powAcc 1#64 2#64 x :=
  kOf_injective (by rw [kOf_gWord, kOf_powAcc, show kOf 1#64 = 1 from rfl, one_mul])

/-! ## The square -/

/-- Kraken's `pdep` is the model's. -/
theorem pdep_eq (src mask : BitVec 64) : BitVec.pdep src mask = ProverAsm.FieldE.pdep src mask := by
  rw [BitVec.pdep, ProverAsm.FieldE.pdep]
  congr 1

/-- On a word with no odd bit, the spill's `or` is `reduce`'s `xor`. -/
theorem sqV_eq {hi : BitVec 64} (h : ∀ j, j % 2 = 1 → hi.getLsbD j = false) :
    sqV hi = hi ^^^ ((hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [sqV, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  have h63 : hi.getLsbD (63 + j) = false := by
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact h 63 rfl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  rw [h63]
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · rw [h (61 + j) (by omega)]
    cases hi.getLsbD (60 + j) <;> cases hi.getLsbD j <;> rfl
  · rw [h (60 + j) (by omega)]
    cases hi.getLsbD (61 + j) <;> cases hi.getLsbD j <;> rfl

theorem mul8_eq (x : BitVec 64) : x * 8#64 = x <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- `reduce`'s body, on a high word with no odd bit, as the assembly writes it. -/
theorem sqAsm_eq_reduceHalves {lo hi : BitVec 64} (h : ∀ j, j % 2 = 1 → hi.getLsbD j = false) :
    sqAsm lo hi = ProverAsm.Field.reduceHalves lo hi := by
  rw [sqAsm, ProverAsm.Field.reduceHalves, sqV_eq h, mul8_eq, add_self_eq]
  ac_rfl

theorem setWidth_spread (b : BitVec 64) :
    (spread b).setWidth 64 = ProverAsm.FieldE.pdep b evenBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, getLsbD_spread, getLsbD_pdep_evenBits]
  simp [hj, show j < 128 by omega]

theorem setWidth_spread_hi (b : BitVec 64) :
    (spread b >>> 64).setWidth 64 = ProverAsm.FieldE.pdep (b >>> 32) evenBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_spread,
    getLsbD_pdep_evenBits, BitVec.getLsbD_ushiftRight]
  simp [hj, show 64 + j < 128 by omega, show (64 + j) % 2 = j % 2 by omega,
    show (64 + j) / 2 = 32 + j / 2 by omega]

/-- The assembly's square is `F64::square`. -/
theorem sqAsm_eq (b : BitVec 64) :
    sqAsm (BitVec.pdep b evenBits) (BitVec.pdep (b >>> 32) evenBits) = square64 b := by
  rw [pdep_eq, pdep_eq, square64, ProverAsm.Field.reduce, setWidth_spread, setWidth_spread_hi]
  refine sqAsm_eq_reduceHalves fun j hj ↦ ?_
  rw [getLsbD_pdep_evenBits]
  simp [hj]

/-! ## The product -/

/-- The high word of `h · 27`. -/
theorem clmul27_hi (h : BitVec 64) :
    (BitVec.clmul h 27#64 >>> 64).setWidth 64 = (K.tailHigh (UInt64.ofBitVec h)).toBitVec := by
  have := ProverAsm.Field.clmul_reductionConstant (UInt64.ofBitVec h)
  rw [UInt64.toBitVec_ofBitVec] at this
  rw [this, ProverAsm.Field.wide_shiftRight_64, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

/-- The low word of `h · 27`. -/
theorem clmul27_lo (h : BitVec 64) :
    (BitVec.clmul h 27#64).setWidth 64 = (K.tailLow (UInt64.ofBitVec h)).toBitVec := by
  have := ProverAsm.Field.clmul_reductionConstant (UInt64.ofBitVec h)
  rw [UInt64.toBitVec_ofBitVec] at this
  rw [this]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, LeanVM.Fast.Field.getLsbD_wide]
  simp [hj]

theorem mulHi_tailHigh_lt (r b : BitVec 64) :
    ((BitVec.clmul (mulHi r b) 27#64 >>> 64).setWidth 64).toNat < 16 := by
  rw [clmul27_hi]
  exact ProverAsm.Field.tailHigh_lt _

/-- The assembly's product is `x86_64::mul`. -/
theorem mulAsm_eq (r b : BitVec 64) : mulAsm r b = mul64 r b := by
  rw [mulAsm, clmul27_lo, clmul27_hi, mul64, setWidth_eq_pair, setWidth_eq_pair, clmulQwords_00,
    ProverAsm.Field.reduceClmul_eq, spillByte, UInt64.toNat_toBitVec, UInt64.ofNat_toNat]
  have e : ∀ u : UInt64, BitVec.ofNat 64 u.toNat = u.toBitVec := fun u ↦ by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  simp only [K.reduce, UInt64.toBitVec_xor, mulHi]

end

end ProverX64V3Clmul.Pool.GPowers
