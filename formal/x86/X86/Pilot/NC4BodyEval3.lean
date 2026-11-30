module

public import X86.Pilot.NC4BodyModel6

/-!
# `skip::sums`' fold body (`New_call_4`), stage 5: the product's templates

A slot's word after the product (`prS`) is the word before XOR `F128::mul_unreduced`'s word (`pr_eval`): the binary
forms `e2 << 1` by an `ADD` and a `SHLD`, `e1` as `a1 b0 ^ a0 b1`.
-/

namespace X86.Pilot.NC4BodyEval3

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem lo_shl1 (x : BitVec 128) : (x <<< 1).extractLsb' 0 64 = x.extractLsb' 0 64 <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 1
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, Bool.true_and, show i < 128 by omega, decide_true]
    simp [show i - 1 < 64 by omega]

theorem hi_shl1 (x : BitVec 128) :
    (x <<< 1).extractLsb' 64 64 = x.extractLsb' 64 64 <<< 1 ||| x.extractLsb' 0 64 >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases h : i < 1
  · obtain rfl : i = 0 := by omega
    simp
  · simp only [h, decide_false, Bool.not_false, Bool.true_and, show 64 + i < 128 by omega, decide_true,
      show 64 + i - 1 = 64 + (i - 1) by omega, show i - 1 < 64 by omega]
    simp [show ¬(64 + i < 1) by omega, show ¬(63 + i < 64) by omega]

theorem shld_one (x y : BitVec 64) :
    TernOp.apply .shld .W64 x y (BitVec.ofNat 64 1) = x <<< 1 ||| y >>> 63 := by
  simp only [TernOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 1) = 1 from rfl]
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, BitVec.drop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Width.bits] at hi ⊢
  by_cases h : i < 1
  · obtain rfl : i = 0 := by omega
    simp
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
    rfl
  · simp [hi, h]
    simp only [show 64 + i < 128 by omega, decide_true, Bool.true_and, BitVec.getLsbD_of_ge y (63 + i) (by omega),
      Bool.or_false]
    rw [BitVec.getLsbD_append, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show 63 + i - 64 = i - 1 by omega]
    exact BitVec.getLsbD_eq_getElem (by omega)

section
variable [Labels]

/-- A carry-less product's lane. -/
theorem clV_lane (E : Env) (r : Reg64) (o : Nat) {k : Nat} (hk : k < 2) :
    (Sym.vlane (clV r o) k).eval E = (BitVec.clmul (E.regs r) (E.load 2 o 8)).extractLsb' (64 * k) 64 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [clV, Sym.eval, VSym.eval, VBin.apply]
  all_goals lane_simp
  all_goals rfl

theorem clV_lo (E : Env) (r : Reg64) (o : Nat) :
    (VSym.eval E (clV r o)).extractLsb' 0 64 = (BitVec.clmul (E.regs r) (E.load 2 o 8)).extractLsb' 0 64 :=
  clV_lane E r o (k := 0) (by decide)

theorem clV_hi (E : Env) (r : Reg64) (o : Nat) :
    (VSym.eval E (clV r o)).extractLsb' 64 64 = (BitVec.clmul (E.regs r) (E.load 2 o 8)).extractLsb' 64 64 :=
  clV_lane E r o (k := 1) (by decide)

/-- **A slot's word after the product.** -/
theorem pr_eval (E : Env) (o : Nat) {e : Nat} (he : e < 4) :
    (prS o e).eval E = E.load 0 (o + 8 * e) 8 ^^^
      mulW (E.regs .r11) (E.regs .r10) (E.load 2 0 8) (E.load 2 8 8) e := by
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals simp only [prS, mulW, midV, show (0 : Nat) < 2 from by decide, show (1 : Nat) < 2 from by decide,
    show ¬(2 : Nat) < 2 from by decide, show ¬(3 : Nat) < 2 from by decide, show ¬(3 : Nat) = 2 from by decide,
    ↓reduceIte, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BinOp.apply, low_W64, ext_W64]
  all_goals lane_simp
  all_goals simp only [clV_lo, clV_hi, shld_one, lo_shl1, hi_shl1]
  all_goals ac_rfl

end

end

end X86.Pilot.NC4BodyEval3
