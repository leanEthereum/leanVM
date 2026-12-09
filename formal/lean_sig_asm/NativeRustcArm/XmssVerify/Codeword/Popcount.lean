module

public import NativeRustcArm.XmssVerify.Codeword.Exec
public import NativeRustc.Xmss.Swar

/-!
# `b5`'s test is `is_codeword`

The executor's `ubfm x, k, 63` and `lsr #k` are `x >>> k` (`ubfm_lsr`, `shift_lsr`), its
`ubfm x, 16, 15` is `x <<< 48` (`ubfm_lsl48`); the counts `countSym lowSym (maskedSym …)` and
`countSym highSym (maskedSym …)` are the sums of `Swar.popLowLo`, `Swar.popHighLo` and
`Swar.popMasked` of the three lanes (`eval_countSym`, `fromNibbles_lowSym`, `fromNibbles_highSym`,
`fromNibbles_maskedSym`); the 32-bit `a + (b << 1)` compared with 147 is that of the numbers
(`cmp_sum`), so `b5`'s branch is taken exactly when the lanes are not a codeword (`eval_testSym`,
by `Swar.digitSum_pop`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustcArm.Sym NativeRustc.Xmss NativeRustc.Xmss.Swar

public section

theorem toNat_take {w : Nat} (x : BitVec w) (n : Nat) : (x.take n).toNat = x.toNat % 2 ^ n := by
  simp [BitVec.take, BitVec.extractLsb'_toNat]

/-- `ubfm x, k, 63` (`lsr x, #k`). -/
theorem ubfm_lsr (x : BitVec 64) {k : Nat} (hk : k < 64) :
    UnOp.apply (.ubfm k 63) .W64 x = x >>> k := by
  have hb : RegWidth.W64.bits = 64 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext_W64, low_W64, evalUBFM, hb, Nat.mod_eq_of_lt hk,
    show 63 % 64 = 63 from rfl, show 63 ≥ k from by omega, ↓reduceIte, BitVec.toNat_setWidth,
    toNat_take, BitVec.toNat_ushiftRight]
  have h1 : x.toNat >>> k < 2 ^ (63 - k + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show 63 - k + 1 + k = 64 by omega]
    exact x.isLt
  have h2 : 2 ^ (63 - k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

/-- A register operand shifted right by `k`. -/
theorem shift_lsr (x : BitVec 64) (k : Nat) : UnOp.apply (.shift .LSR k) .W64 x = x >>> k := by
  simp only [UnOp.apply, shiftW, ext_W64, low_W64]
  rfl

/-- `ubfm x, 16, 15` (`lsl x, #48`). -/
theorem ubfm_lsl48 (x : BitVec 64) : UnOp.apply (.ubfm 16 15) .W64 x = x <<< 48 := by
  simp only [UnOp.apply, ext_W64, low_W64]
  unfold evalUBFM BitVec.take
  apply BitVec.eq_of_toNat_eq
  simp [RegWidth.bits, MemWidth.bits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- **The 32-bit test** `a + (b << 1) = 147` of two small counts. -/
theorem cmp_sum (a b : BitVec 64) (ha : a.toNat ≤ 192) (hb : b.toNat ≤ 192) :
    CmpOp.apply .eq .W32 (BinOp.apply .add .W32 a (UnOp.apply (.shift .LSL 1) .W32 b))
      (BitVec.ofNat 64 147) = (a.toNat + 2 * b.toNat == 147) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, shiftW, low_W32, ext_W32]
  have e : ∀ x y : BitVec 32, (x == y) = (x.toNat == y.toNat) := fun x y ↦ by
    by_cases h : x = y
    · subst h; simp
    · rw [beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr (fun h' ↦ h (BitVec.eq_of_toNat_eq h'))]
  rw [e]
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [Labels]

theorem eval_sumSym (env : Env) (s : Sym) :
    (sumSym s).eval env = ((s.eval env + (s.eval env >>> 4)) &&& m0f) * m01 := by
  simp only [sumSym, Sym.eval, BinOp.apply, shift_lsr, ext_W64, low_W64]
  rfl

theorem eval_top (env : Env) (s : Sym) :
    (Sym.un (.ubfm 56 63) .W64 (sumSym s)).eval env = fromNibbles (s.eval env) := by
  rw [Sym.eval, ubfm_lsr _ (by decide), eval_sumSym]
  rfl

theorem eval_top' (env : Env) (s : Sym) :
    (Sym.un (.shift .LSR 56) .W64 (sumSym s)).eval env = fromNibbles (s.eval env) := by
  rw [Sym.eval, shift_lsr, eval_sumSym]
  rfl

/-- The even bits' count of a word, as `b5` computes it for `A` and `B`. -/
theorem fromNibbles_lowSym (env : Env) (x : Sym) :
    fromNibbles ((lowSym x).eval env) = popLowLo (x.eval env) := by
  simp only [lowSym, Sym.eval, BinOp.apply, ubfm_lsr _ (show 2 < 64 by decide), ext_W64, low_W64]
  rfl

/-- The odd bits' count of a word, as `b5` computes it for `A` and `B`. -/
theorem fromNibbles_highSym (env : Env) (x : Sym) :
    fromNibbles ((highSym x).eval env) = popHighLo (x.eval env) := by
  simp only [highSym, pairsSym, Sym.eval, BinOp.apply, ubfm_lsr _ (show 2 < 64 by decide),
    shift_lsr, ext_W64, low_W64]
  rfl

/-- The count of a word's bits under a mask, as `b5` computes it for the third lane. -/
theorem fromNibbles_maskedSym (env : Env) (c : Nat) (x : Sym) :
    fromNibbles ((maskedSym c x).eval env) = popMasked (BitVec.ofNat 64 c) (x.eval env) := by
  simp only [maskedSym, pairsSym, Sym.eval, BinOp.apply, ubfm_lsr _ (show 2 < 64 by decide),
    ubfm_lsr _ (show 1 < 64 by decide), ext_W64, low_W64]
  rfl

/-- A count of the three lanes: the sum of the lanes'. -/
theorem eval_countSym (env : Env) (f g : Sym → Sym) :
    (countSym f g).eval env =
      fromNibbles ((f (.load 0 5088 8)).eval env) + fromNibbles ((f (.load 0 5080 8)).eval env) +
        fromNibbles ((g laneC).eval env) := by
  rw [countSym, Sym.eval, BinOp.apply, Sym.eval, BinOp.apply, eval_top, eval_top', eval_top',
    low_W64, low_W64, low_W64, low_W64, ext_W64, ext_W64]

/-- **`b5`'s branch**: taken exactly when the lanes `A`, `B` and the 16 bits at `5096` are not a
codeword. -/
theorem eval_testSym (env : Env) : testSym.eval env =
    !isCodeword [.ofBitVec (env.load 0 5080 8), .ofBitVec (env.load 0 5088 8),
      .ofBitVec (env.load 0 5096 2)] := by
  have hl := eval_countSym env lowSym (maskedSym 0x5555555555555555)
  have hh := eval_countSym env highSym (maskedSym 0xaaaaaaaaaaaaaaaa)
  rw [fromNibbles_lowSym, fromNibbles_lowSym, fromNibbles_maskedSym] at hl
  rw [fromNibbles_highSym, fromNibbles_highSym, fromNibbles_maskedSym] at hh
  have hC : laneC.eval env = env.load 0 5096 2 <<< 48 := by
    rw [laneC, Sym.eval, ubfm_lsl48]
    rfl
  simp only [Sym.eval, hC] at hl hh
  set a := env.load 0 5080 8
  set b := env.load 0 5088 8
  set c := env.load 0 5096 2 <<< 48
  have hc : ((UInt64.ofBitVec (env.load 0 5096 2)) <<< 48).toNat = c.toNat := by
    simp [c, UInt64.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  have b1 := pop_le (a.toNat &&& 0x5555555555555555) 64
  have b2 := pop_le (b.toNat &&& 0x5555555555555555) 64
  have b3 := pop_le (c.toNat &&& 0x5555555555555555) 64
  have b4 := pop_le (a.toNat &&& 0xaaaaaaaaaaaaaaaa) 64
  have b5 := pop_le (b.toNat &&& 0xaaaaaaaaaaaaaaaa) 64
  have b6 := pop_le (c.toNat &&& 0xaaaaaaaaaaaaaaaa) 64
  have s1 : (popLowLo b + popLowLo a + popMasked (BitVec.ofNat 64 0x5555555555555555) c).toNat =
      pop (b.toNat &&& 0x5555555555555555) 64 + pop (a.toNat &&& 0x5555555555555555) 64 +
        pop (c.toNat &&& 0x5555555555555555) 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, popLowLo_toNat, popLowLo_toNat,
      show BitVec.ofNat 64 0x5555555555555555 = m55 from rfl, popMasked_low,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have s2 : (popHighLo b + popHighLo a + popMasked (BitVec.ofNat 64 0xaaaaaaaaaaaaaaaa) c).toNat =
      pop (b.toNat &&& 0xaaaaaaaaaaaaaaaa) 64 + pop (a.toNat &&& 0xaaaaaaaaaaaaaaaa) 64 +
        pop (c.toNat &&& 0xaaaaaaaaaaaaaaaa) 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, popHighLo_toNat, popHighLo_toNat,
      show BitVec.ofNat 64 0xaaaaaaaaaaaaaaaa = maa from rfl, popMasked_high,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [testSym, SBool.eval, SBool.eval, Sym.eval, Sym.eval, Sym.eval, hl, hh,
    cmp_sum _ _ (by omega) (by omega), s1, s2, isCodeword, digitSum_pop, digitSum_pop,
    digitSum_pop, hc, UInt64.toNat_ofBitVec, UInt64.toNat_ofBitVec,
    show ∀ p q r s t u : Nat, q + p + r + 2 * (t + s + u) = p + 2 * s + (q + 2 * t) + (r + 2 * u)
      from fun _ _ _ _ _ _ ↦ by ring]

end

end NativeRustcArm.XmssVerifyProof.Codeword
