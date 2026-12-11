module

public import Elf.Arm.Encoding
public import Elf.Binary.DecodeArm

/-!
# The decoder is sound for the A64 encoding

`decodeArmWord_sound`: an instruction that `decodeArmWord` returns for a word is one that
`Encodes` relates to that word. The decoder is a function of nested tests on the word; `Encodes`
(`Elf.Arm.Encoding`) is a relation with one constructor for each encoding, stated from the Arm
Architecture Reference Manual without reference to the decoder. The proof walks every path of the
decoder that returns an instruction and shows that the tests on the path give the fixed bits and
the field constraints of one constructor.

The value of a logical immediate is checked by running both sides: `logChk_all` compares the
decoder's `decodeLogicalImm` with `Encoding.bitmask` on all `2 * 64 * 64` values of the fields
`N`, `immr` and `imms`, at both operation widths, in the Lean kernel.
-/

namespace NativeRustcArm.Encoding

open NativeRustc.Binary.Arm

/-! ## Fields and registers -/

private theorem fld_lt (w : UInt32) (hi lo : Nat) : fld w hi lo < 2 ^ (hi - lo + 1) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem bits_eq (w : UInt32) (hi lo : Nat) : bits w hi lo = fld w hi lo := by
  simp only [bits, fld, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bit_eq (w : UInt32) (n : Nat) : bit w n = decide (fld w n n = 1) := by
  simp only [bit, fld, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.sub_self, Nat.zero_add,
    Nat.pow_one]
  rfl

private theorem xreg_eq (n : Nat) : decodeXReg n = gprs[n]? := by
  by_cases h : n < 31
  · have : ∀ k < 31, decodeXReg k = gprs[k]? := by decide
    exact this n h
  · unfold decodeXReg
    split <;> first | omega | skip
    symm
    apply List.getElem?_eq_none
    show 31 ≤ n
    omega

private theorem regZr_eq (W : RegWidth) (n : Nat) : decodeRegOrZr W n = zr W n := by
  simp only [decodeRegOrZr, zr, xreg_eq]
  split <;> simp_all

private theorem regSp_eq (W : RegWidth) (n : Nat) : decodeRegOrSp W n = sp W n := by
  simp only [decodeRegOrSp, sp, xreg_eq]
  split <;> simp_all

private theorem sfW_eq (w : UInt32) :
    (if bit w 31 = true then RegWidth.W64 else RegWidth.W32) = sfW w := by
  rw [bit_eq]
  simp only [decide_eq_true_eq]
  rfl

/-! ## Sign extension and targets -/

private theorem signExtend_eq {v n : Nat} (hv : v < 2 ^ n) :
    signExtend v n = Int64.ofInt (sext v n) := by
  unfold signExtend sext
  simp only [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  split
  · rename_i h
    simp only [Nat.not_lt.mpr h, ↓reduceIte, Int.natCast_pow]
    rfl
  · rename_i h
    simp only [Nat.lt_of_not_ge h, ↓reduceIte]
    rfl

private theorem sx26 (w : UInt32) :
    signExtend (fld w 25 0) 26 = Int64.ofInt (sext (fld w 25 0) 26) :=
  signExtend_eq (fld_lt w 25 0)

private theorem sx19 (w : UInt32) :
    signExtend (fld w 23 5) 19 = Int64.ofInt (sext (fld w 23 5) 19) :=
  signExtend_eq (fld_lt w 23 5)

private theorem sx14 (w : UInt32) :
    signExtend (fld w 18 5) 14 = Int64.ofInt (sext (fld w 18 5) 14) :=
  signExtend_eq (fld_lt w 18 5)

private theorem sx9 (w : UInt32) :
    signExtend (fld w 20 12) 9 = Int64.ofInt (sext (fld w 20 12) 9) :=
  signExtend_eq (fld_lt w 20 12)

private theorem sx7 (w : UInt32) :
    signExtend (fld w 21 15) 7 = Int64.ofInt (sext (fld w 21 15) 7) :=
  signExtend_eq (fld_lt w 21 15)

private theorem sx21 (w : UInt32) : signExtend (fld w 23 5 * 4 + fld w 30 29) 21 =
    Int64.ofInt (sext (fld w 23 5 * 4 + fld w 30 29) 21) := by
  have := fld_lt w 23 5
  have := fld_lt w 30 29
  exact signExtend_eq (by omega)

private theorem shl_ofInt2 (s : Int) :
    Int64.ofBitVec ((Int64.ofInt s).toBitVec <<< 2) = Int64.ofInt (s * 4) := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.ofInt_mul]
  rfl

private theorem shl_ofInt12 (s : Int) :
    Int64.ofBitVec ((Int64.ofInt s).toBitVec <<< 12) = Int64.ofInt (s * 4096) := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.ofInt_mul]
  rfl

private theorem toInt_sext7 (w : UInt32) :
    (Int64.ofInt (sext (fld w 21 15) 7)).toInt = sext (fld w 21 15) 7 := by
  have := fld_lt w 21 15
  apply Int64.toInt_ofInt_of_le <;> (unfold sext; split <;> omega)

private theorem adr_imm (w : UInt32) :
    fld w 23 5 <<< 2 ||| fld w 30 29 = fld w 23 5 * 4 + fld w 30 29 := by
  have := fld_lt w 30 29
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

private theorem tb_bit (w : UInt32) :
    (if fld w 31 31 = 1 then 1 else 0) <<< 5 ||| fld w 23 19 =
      fld w 31 31 * 32 + fld w 23 19 := by
  have := fld_lt w 23 19
  have := fld_lt w 31 31
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  split <;> omega

private theorem page (pc : Nat) : pc >>> 12 <<< 12 = pc / 4096 * 4096 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

/-! ## The top-level tests on bits 28:25 -/

private theorem and5 (w : UInt32) : (fld w 28 25 &&& 5 == 4) =
    decide (fld w 28 25 / 4 % 2 = 1 ∧ fld w 28 25 % 2 = 0) := by
  have h := fld_lt w 28 25
  have : ∀ x < 16, (x &&& 5 == 4) = decide (x / 4 % 2 = 1 ∧ x % 2 = 0) := by decide
  exact this _ h

private theorem and7 (w : UInt32) : (fld w 28 25 &&& 7 == 5) = decide (fld w 28 25 % 8 = 5) := by
  have h := fld_lt w 28 25
  have : ∀ x < 16, (x &&& 7 == 5) = decide (x % 8 = 5) := by decide
  exact this _ h

/-! ## The decoder's tables give the codes of `Encoding` -/

private theorem cond_inv {n : Nat} {c : CondCode} (h : decodeCond n = some c) :
    n = condCode c := by
  unfold decodeCond at h
  split at h <;> first | (cases h; rfl) | cases h

private theorem shift_inv {n : Nat} {c : ShiftType} (h : decodeShift n = some c) :
    n = shiftCode c := by
  unfold decodeShift at h
  split at h <;> first | (cases h; rfl) | cases h

private theorem shift_ne_ror {n : Nat} {c : ShiftType} (h : decodeShift n = some c)
    (hn : n ≠ 3) : c ≠ .ROR := by
  intro hc
  rw [hc] at h
  exact hn (shift_inv h)

private theorem ext_inv {n : Nat} {c : ExtendType} (h : decodeExtendType n = some c) :
    n = extendCode c := by
  unfold decodeExtendType at h
  split at h <;> first | (cases h; rfl) | cases h

private theorem extAmt_inv {n : Nat} {c : ExtendAmount} (h : decodeExtendAmount n = some c) :
    n = extAmountCode c := by
  unfold decodeExtendAmount at h
  split at h <;> first | (cases h; rfl) | cases h

private theorem memExt_inv {n : Nat} {c : MemExtendType} (h : decodeMemExtendType n = some c) :
    n = memExtendCode c := by
  unfold decodeMemExtendType at h
  split at h <;> first | (cases h; rfl) | cases h

private theorem movShift_inv {W : RegWidth} {n : Nat} {c : MovShift W}
    (h : decodeMovShift W n = some c) : n = movShiftCode c := by
  unfold decodeMovShift at h
  split at h <;> first | (cases h; rfl) | cases h

/-! ## Logical immediates -/

/-- The decoder's value of a logical immediate, where it gives one, meets `LogicalImm`. -/
private def logChk (W : RegWidth) (n r s : Nat) : Bool :=
  match decodeLogicalImm W (decide (n = 1)) r s with
  | none => true
  | some v =>
    decide (2 ≤ 2 ^ Nat.log2 (n * 64 + (63 - s))) &&
    decide (2 ^ Nat.log2 (n * 64 + (63 - s)) ≤ W.bits) &&
    decide (s % 2 ^ Nat.log2 (n * 64 + (63 - s)) ≠ 2 ^ Nat.log2 (n * 64 + (63 - s)) - 1) &&
    decide (v = Int64.ofNat (bitmask W.bits (2 ^ Nat.log2 (n * 64 + (63 - s)))
      (r % 2 ^ Nat.log2 (n * 64 + (63 - s))) (s % 2 ^ Nat.log2 (n * 64 + (63 - s)))))

/-- `logChk` on every value of the fields `N`, `immr` and `imms`, at both widths. -/
private theorem logChk_all : ∀ n < 2, ∀ r < 64, ∀ s < 64,
    (logChk .W32 n r s && logChk .W64 n r s) = true := by
  decide +kernel

private theorem logicalImm_sound {W : RegWidth} {n r s : Nat} {v : Int64} (hn : n < 2)
    (hr : r < 64) (hs : s < 64) (h : decodeLogicalImm W (decide (n = 1)) r s = some v) :
    LogicalImm W n r s v := by
  have hc := logChk_all n hn r hr s hs
  simp only [Bool.and_eq_true] at hc
  have hW : logChk W n r s = true := by
    cases W
    · exact hc.1
    · exact hc.2
  simp only [logChk, h, Bool.and_eq_true, decide_eq_true_eq] at hW
  exact ⟨hW.1.1.1, hW.1.1.2, hW.1.2, hW.2⟩

private theorem logicalImm_fld {w : UInt32} {v : Int64}
    (h : decodeLogicalImm (sfW w) (decide (fld w 22 22 = 1)) (fld w 21 16) (fld w 15 10) =
      some v) :
    LogicalImm (sfW w) (fld w 22 22) (fld w 21 16) (fld w 15 10) v :=
  logicalImm_sound (fld_lt w 22 22) (fld_lt w 21 16) (fld_lt w 15 10) h

/-! ## The walk over the decoder -/

private theorem ite_ok {ε α : Type} {c : Prop} [Decidable c] {a b : Except ε α} {P : α → Prop}
    (ha : c → ∀ i, a = .ok i → P i) (hb : ¬ c → ∀ i, b = .ok i → P i) :
    ∀ i, (if c then a else b) = .ok i → P i := by
  intro i h
  split at h
  · exact ha ‹_› i h
  · exact hb ‹_› i h

private theorem err_ok {ε α : Type} {e : ε} {P : α → Prop} :
    ∀ i, (Except.error e : Except ε α) = .ok i → P i := by
  intro i h
  cases h

private theorem ok_ok {ε α : Type} {x : α} {P : α → Prop} (h : P x) :
    ∀ i, (Except.ok x : Except ε α) = .ok i → P i := by
  intro i h'
  cases h'
  exact h

/-- A side condition that is arithmetic on the fields of the word: the tests of the path, as
equations and inequalities on `w.toNat`, give it by `omega`. -/
local macro "enc_arith" : tactic => `(tactic| (
  try simp only [beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, not_or,
    not_and, and5, and7, immShiftCode, pairModeCode, memAmountCode, Option.isSome, ge_iff_le,
    reduceCtorEq, false_or, true_or, not_true_eq_false, not_false_eq_true, false_and, and_false,
    true_and, and_true] at *
  simp only [fld, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow] at *
  omega))

/-- A side condition of a constructor of `Encodes`, on a path of the decoder. -/
local macro "enc_side" : tactic => `(tactic| first
  | rfl
  | exact cond_inv ‹_›
  | exact shift_inv ‹_›
  | exact ext_inv ‹_›
  | exact extAmt_inv ‹_›
  | exact memExt_inv ‹_›
  | exact movShift_inv ‹_›
  | exact logicalImm_fld ‹_›
  | exact Or.inl rfl
  | exact shift_ne_ror ‹_› (by enc_arith)
  | enc_arith
  | (split <;> enc_arith)
  | (simp only [beq_iff_eq] at *; subst_vars; rfl))

set_option maxHeartbeats 4000000 in
/-- **Decoder soundness.** An instruction that `decodeArmWord` returns for the word `w` at `pc` is
one that `w` encodes at `pc`. -/
public theorem decodeArmWord_sound (pc : Nat) (w : UInt32) :
    ∀ i, decodeArmWord pc w = .ok i → Encodes pc w i := by
  unfold decodeArmWord
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  rw [sfW_eq]
  simp only [bits_eq, bit_eq, regZr_eq, regSp_eq, decide_eq_true_eq, adr_imm, tb_bit, page,
    sx26, sx19, sx14, sx9, sx7, sx21, shl_ofInt2, shl_ofInt12, toInt_sext7]
  repeat' first
    | exact err_ok
    | (apply ite_ok <;> intro _)
    | (apply ok_ok
       try simp only [‹fld w 31 30 = _›, Nat.reduceShiftLeft, Nat.mul_one]
       try simp only [‹fld w 11 10 = _›, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
       constructor <;> enc_side)
    | split

end NativeRustcArm.Encoding
