module

public import ProverAsm.Commit.X64.Merkle.Eval
public import ProverAsm.Commit.X64.Merkle.Facts

/-!
# The leaf hasher's arithmetic in `MerkleBuilder::new`

The symbolic values the walks from `cA` and `cK` compute from the word counts, as numbers: the bytes `8 x`
(`shl3S`), the zero blocks `(leaf - data) / 136` (`zbS`, a multiply-high), the image
`leaf - 136 zb` (`imgS`); and what the asserts' conditions say (`args_of`).
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `8 x`. -/
def shl3S (a : Sym) : Sym := .bin .shl .W64 a (.lit 3)

/-- The zero blocks of the bytes `x` past the data: `x / 136` by a multiply-high. -/
def zbS (x : Sym) : Sym := .bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) x) (.lit 7)

/-- The image, `leaf - 136 zb`. -/
def imgS (leaf zb : Sym) : Sym := .bin .add .W64 leaf (.bin .mul .W64 zb (.lit 18446744073709551480))

/-- The bytes past the data, `8 lw - 8 dw`. -/
def diffS : Sym := .bin .sub .W64 (shl3S (.var 8)) (shl3S (.var 2))

/-- The assert `data_bytes - 1 < row_bytes` (`data ≥ 1`, `data ≤ row`) fails. -/
def c5S : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (shl3S (.var 2)) (.lit 18446744073709551615))
  (shl3S (.var 3)))

/-- The assert `row_bytes ≤ leaf_bytes` fails. -/
def c4S : SBool := .and (.not (.cmp .ult .W64 (shl3S (.var 3)) (shl3S (.var 8))))
  (.not (.cmp .eq .W64 (shl3S (.var 3)) (shl3S (.var 8))))

/-- No zero block. -/
def c3S : SBool := .cmp .ult .W64 diffS (.lit 136)

/-- The image is not the row (`Staged`), from `cA`. -/
def c2S : SBool := .not (.cmp .eq .W64 (imgS (shl3S (.var 8)) (zbS diffS)) (shl3S (.var 3)))

/-- The image is not the row (`Staged`), from `cK`. -/
def c2KS : SBool := .not (.cmp .eq .W64 (imgS (.var 29) (.var 27)) (.var 28))

end

public section

variable [Kraken.Labels] {env : Env}

theorem eval_shl3 (a : Sym) : (shl3S a).eval env = a.eval env <<< 3 := by
  simp only [shl3S, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

omit [Kraken.Labels] in
theorem toNat_shl3 {x : BitVec 64} (h : 8 * x.toNat < 2 ^ 64) : (x <<< 3).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem toNat_zbS (x : Sym) : ((zbS x).eval env).toNat = (x.eval env).toNat / 136 := by
  have hx := (x.eval env).isLt
  have hm : (Sym.eval env (.bin .mulhi .W64 (.lit 17361641481138401521) x)).toNat =
      17361641481138401521 * (x.eval env).toNat / 2 ^ 64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
    rw [show ((BitVec.ofNat 64 17361641481138401521).toNat : Int) * ((x.eval env).toNat : Int) =
      ((17361641481138401521 * (x.eval env).toNat : Nat) : Int) by simp,
      ← Int.natCast_shiftRight, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
      exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.le_of_lt hx) (by omega))
  have e : (zbS x).eval env = (Sym.eval env (.bin .mulhi .W64 (.lit 17361641481138401521) x)) >>> 7 := by
    simp only [zbS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm, Nat.mul_comm, div136 hx]

theorem toNat_imgS {l z : Sym} (h : 136 * (z.eval env).toNat ≤ (l.eval env).toNat) :
    ((imgS l z).eval env).toNat = (l.eval env).toNat - 136 * (z.eval env).toNat := by
  have hl := (l.eval env).isLt
  simp only [imgS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, show 18446744073709551480 % 2 ^ 64 = 18446744073709551480 by omega]
  have e : (l.eval env).toNat + (z.eval env).toNat * 18446744073709551480 =
      ((l.eval env).toNat - 136 * (z.eval env).toNat) + (z.eval env).toNat * 2 ^ 64 := by omega
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The word counts, as the cuts' ghosts `2`, `3`, `8` hold them. -/
structure Words (env : Env) (rw dw lw : Nat) : Prop where
  d : ((Sym.var 2).eval env).toNat = dw
  r : ((Sym.var 3).eval env).toNat = rw
  l : ((Sym.var 8).eval env).toNat = lw
  d8 : 8 * dw < 2 ^ 64
  r8 : 8 * rw < 2 ^ 64
  l8 : 8 * lw < 2 ^ 64

variable {rw dw lw : Nat}

theorem Words.shl (h : Words env rw dw lw) :
    ((shl3S (.var 2)).eval env).toNat = 8 * dw ∧ ((shl3S (.var 3)).eval env).toNat = 8 * rw ∧
      ((shl3S (.var 8)).eval env).toNat = 8 * lw := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [eval_shl3, toNat_shl3]
  all_goals first | rw [h.d] | rw [h.r] | rw [h.l]
  all_goals first | exact h.d8 | exact h.r8 | exact h.l8

/-- **The asserts on the word counts.** -/
theorem args_of (h : Words env rw dw lw) (h5 : c5S.eval env = false) (h4 : c4S.eval env = false) :
    Args rw dw lw := by
  obtain ⟨hd, hr, hl⟩ := h.shl
  have d8 := h.d8
  have r8 := h.r8
  simp only [c5S, c4S, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false',
    decide_eq_true_eq, Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq] at h5 h4
  have h5' : ((Sym.eval env (.bin .add .W64 (shl3S (.var 2)) (.lit 18446744073709551615))).toNat) < 8 * rw := by
    rw [← hr]; exact h5
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h5'
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h5'
  have hd' : (Sym.eval env (shl3S (.var 2))).toNat = 8 * dw := hd
  rw [hd'] at h5'
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos dw with h0 | h0
    · subst h0; simp at h5'; omega
    · exact h0
  · rcases Nat.eq_zero_or_pos dw with h0 | h0
    · subst h0; simp at h5'; omega
    · omega
  · rcases h4 with h4 | h4
    · rw [hr, hl] at h4; omega
    · have := congrArg BitVec.toNat h4; rw [hr, hl] at this; omega

/-- The zero blocks. -/
theorem zb_val (h : Words env rw dw lw) (ha : Args rw dw lw) :
    ((zbS diffS).eval env).toNat = zbOf dw lw ∧ (diffS.eval env).toNat = 8 * lw - 8 * dw := by
  obtain ⟨hd, -, hl⟩ := h.shl
  have hdiff : (diffS.eval env).toNat = 8 * lw - 8 * dw := by
    show (BinOp.apply .sub .W64 _ _).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hd, hl]; have := ha.2.2; have := ha.2.1; omega), hd, hl]
  exact ⟨by rw [toNat_zbS, hdiff]; rfl, hdiff⟩

/-- The image. -/
theorem img_val (h : Words env rw dw lw) (ha : Args rw dw lw) :
    ((imgS (shl3S (.var 8)) (zbS diffS)).eval env).toNat = 8 * lw - 136 * zbOf dw lw := by
  obtain ⟨hz, hdiff⟩ := zb_val h ha
  obtain ⟨-, -, hl⟩ := h.shl
  rw [toNat_imgS (by rw [hz, hl]; unfold zbOf; omega), hz, hl]

end

end ProverAsm.Commit.X64.Merkle
