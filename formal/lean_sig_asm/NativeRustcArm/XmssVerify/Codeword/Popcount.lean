module

public import NativeRustcArm.XmssVerify.Codeword.Exec
public import NativeRustc.Xmss.Swar

/-!
# `b11`'s test is `is_codeword`

The executor's `ubfm x, k, 63` and `lsr #k` are `x >>> k` (`ubfm_lsr`, `shift_lsr`); the counts
`countSym lowSym` and `countSym highSym` are `Swar.popLowLo` and `Swar.popHighLo` of the digest's
two words summed (`eval_countSym`, `fromNibbles_lowSym`, `fromNibbles_highSym`); the 32-bit
`a + (b << 1)` compared with 133 is that of the numbers (`cmp_sum`), so `b11`'s branch is taken
exactly when the digest is not a codeword (`eval_testSym`, by `Swar.isCodeword_pop`).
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

/-- **The 32-bit test** `a + (b << 1) = 133` of two small counts. -/
theorem cmp_sum (a b : BitVec 64) (ha : a.toNat ≤ 128) (hb : b.toNat ≤ 128) :
    CmpOp.apply .eq .W32 (BinOp.apply .add .W32 a (UnOp.apply (.shift .LSL 1) .W32 b))
      (BitVec.ofNat 64 133) = (a.toNat + 2 * b.toNat == 133) := by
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

/-- The even bits' count of a word, as `b11` computes it. -/
theorem fromNibbles_lowSym (env : Env) (x : Sym) :
    fromNibbles ((lowSym x).eval env) = popLowLo (x.eval env) := by
  simp only [lowSym, Sym.eval, BinOp.apply, ubfm_lsr _ (show 2 < 64 by decide), ext_W64, low_W64]
  rfl

/-- The odd bits' count of a word, as `b11` computes it. -/
theorem fromNibbles_highSym (env : Env) (x : Sym) :
    fromNibbles ((highSym x).eval env) = popHighLo (x.eval env) := by
  simp only [highSym, Sym.eval, BinOp.apply, ubfm_lsr _ (show 2 < 64 by decide), shift_lsr,
    ext_W64, low_W64]
  rfl

/-- A count of the digest's two words: the sum of the words'. -/
theorem eval_countSym (env : Env) (f : Sym → Sym) :
    (countSym f).eval env =
      fromNibbles ((f (.load 0 2704 8)).eval env) + fromNibbles ((f (.load 0 2712 8)).eval env) := by
  rw [countSym, Sym.eval, BinOp.apply, eval_top, eval_top', low_W64, low_W64, ext_W64]

/-- **`b11`'s branch**: taken exactly when the digest `2⁶⁴ hi + lo` is not a codeword. -/
theorem eval_testSym (env : Env) : testSym.eval env =
    !isCodeword (2 ^ 64 * (env.load 0 2712 8).toNat + (env.load 0 2704 8).toNat) := by
  have hl := eval_countSym env lowSym
  have hh := eval_countSym env highSym
  rw [fromNibbles_lowSym, fromNibbles_lowSym] at hl
  rw [fromNibbles_highSym, fromNibbles_highSym] at hh
  simp only [Sym.eval] at hl hh
  set lo := env.load 0 2704 8
  set hi := env.load 0 2712 8
  have b1 := pop_le (lo.toNat &&& 0x5555555555555555) 64
  have b2 := pop_le (hi.toNat &&& 0x5555555555555555) 64
  have b3 := pop_le (lo.toNat &&& 0xaaaaaaaaaaaaaaaa) 64
  have b4 := pop_le (hi.toNat &&& 0xaaaaaaaaaaaaaaaa) 64
  have s1 : (popLowLo lo + popLowLo hi).toNat =
      pop (lo.toNat &&& 0x5555555555555555) 64 + pop (hi.toNat &&& 0x5555555555555555) 64 := by
    rw [BitVec.toNat_add, popLowLo_toNat, popLowLo_toNat, Nat.mod_eq_of_lt (by omega)]
  have s2 : (popHighLo lo + popHighLo hi).toNat =
      pop (lo.toNat &&& 0xaaaaaaaaaaaaaaaa) 64 + pop (hi.toNat &&& 0xaaaaaaaaaaaaaaaa) 64 := by
    rw [BitVec.toNat_add, popHighLo_toNat, popHighLo_toNat, Nat.mod_eq_of_lt (by omega)]
  rw [isCodeword_pop, testSym, SBool.eval, SBool.eval, Sym.eval, Sym.eval, Sym.eval, hl, hh,
    cmp_sum _ _ (by omega) (by omega), s1, s2]

end

end NativeRustcArm.XmssVerifyProof.Codeword
