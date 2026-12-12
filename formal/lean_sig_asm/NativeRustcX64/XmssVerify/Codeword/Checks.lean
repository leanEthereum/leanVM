module

public import NativeRustcX64.XmssVerify.Blocks
public import NativeRustc.Xmss.Swar

/-!
# The codeword's test, `b6`

`b6` loads the digest's lanes, the first two as words (`lo` at `1648`, `mid` at `1656`) and the
third as the 4 bytes at `1664` shifted left by 48 (`top`), and counts, for each, its even bits in
`popLowLo`'s form and its odd bits in `popHighLo`'s. On the first two lanes the counts are
`popLowLo`'s and `popHighLo`'s up to the order of the operands (`eval_lowS`, `eval_lowS'`,
`eval_highS`); on the third rustc has folded the shift into the masks (`0x1111 << 48`,
`0xaaaa << 48`, `0x3333 << 48`, and `0x4444 << 46` for the even bits moved down two places), which
are the full masks on a value whose low 48 bits are zero (`lowTop_and`, `lowTop_shr`,
`highTop_and`, `highTop_shr`, `highTop_m33`, `highTop_m33'`). It compares the 32-bit sum of the even
counts and twice the odd counts with `147` (`cwCond`): that condition is `!isCodeword` of the
lanes (`eval_cwCond`), and on a codeword the sum is `147` (`eval_cwVal`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustc.Xmss.Swar NativeRustcX64.Sym

@[expose] public section

/-- The end of a popcount from per-byte nibble counts `s` (`fromNibbles`). -/
def nibS (s : Sym) : Sym :=
  .bin .shr .W64 (.bin .mul .W64 (.bin .and .W64 (.bin .add .W64 s (.bin .shr .W64 s (.lit 4)))
    (.lit 0x0f0f0f0f0f0f0f0f)) (.lit 0x0101010101010101)) (.lit 56)

/-- The count of the first lane's even bits: `((x >> 2) & m) + (x & m)`. -/
def lowS (x : Sym) : Sym :=
  nibS (.bin .add .W64 (.bin .and .W64 (.bin .shr .W64 x (.lit 2)) (.lit 0x1111111111111111))
    (.bin .and .W64 x (.lit 0x1111111111111111)))

/-- The count of the second lane's even bits: `((x >> 2) & m) + (m & x)`. -/
def lowS' (x : Sym) : Sym :=
  nibS (.bin .add .W64 (.bin .and .W64 (.bin .shr .W64 x (.lit 2)) (.lit 0x1111111111111111))
    (.bin .and .W64 (.lit 0x1111111111111111) x))

/-- The count of the even bits of `L << 48`, the masks shifted: `(0x1111 << 48) & (L << 48)` plus
`(L & 0x4444) << 46`. -/
def lowTopS (L : Sym) : Sym :=
  nibS (.bin .add .W64 (.bin .and .W64 (.lit 0x1111000000000000) (.bin .shl .W64 L (.lit 48)))
    (.bin .shl .W64 (.bin .and .W32 L (.lit 0x4444)) (.lit 46)))

/-- `(d & c) + ((d >> 2) & c)`: pair counts summed to nibbles. -/
def pairS (d : Sym) (c : Nat) : Sym :=
  .bin .add .W64 (.bin .and .W64 d (.lit c)) (.bin .and .W64 (.bin .shr .W64 d (.lit 2)) (.lit c))

/-- `a - (a >> 1)`: the odd bits `a` moved to pair counts. -/
def oddS (a : Sym) : Sym := .bin .sub .W64 a (.bin .shr .W64 a (.lit 1))

/-- The count of a lane's odd bits (`popHighLo`). -/
def highS (x : Sym) : Sym :=
  nibS (pairS (oddS (.bin .and .W64 x (.lit 0xaaaaaaaaaaaaaaaa))) 0x3333333333333333)

/-- The count of the odd bits of `L << 48`, the masks shifted. -/
def highTopS (L : Sym) : Sym :=
  nibS (pairS (oddS (.bin .and .W64 (.lit 0xaaaa000000000000) (.bin .shl .W64 L (.lit 48))))
    0x3333000000000000)

/-- `b6`'s sum over the lanes `lo`, `mid` and the 4 bytes `L` of the third: the even counts plus
twice the odd counts. -/
def cwSum (lo mid L : Sym) : Sym :=
  .bin .add .W64 (.bin .add .W32 (lowTopS L) (.bin .add .W32 (lowS lo) (lowS' mid)))
    (.bin .mul .W64 (.bin .add .W32 (highTopS L) (.bin .add .W32 (highS lo) (highS mid))) (.lit 2))

/-- `b6`'s condition: the 32-bit sum is not `147`. -/
def cwCond (lo mid L : Sym) : SBool :=
  .not (.cmp .eq .W32 (.un .trunc .W32 (cwSum lo mid L)) (.lit 147))

end

public section

/-! ## The third lane's masks -/

/-- A bit identity of 64-bit values, checked bit by bit. -/
local macro "bits_tac" : tactic => `(tactic| (
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, m11, m33, maa]
    interval_cases i <;> simp [Nat.testBit]))

theorem lowTop_and (L : BitVec 64) :
    0x1111000000000000#64 &&& (L <<< 48) = (L <<< 48) &&& m11 := by
  bits_tac

theorem lowTop_shr (L : BitVec 64) :
    ((L.setWidth 32 &&& 0x4444#32).setWidth 64) <<< 46 = ((L <<< 48) >>> 2) &&& m11 := by
  bits_tac

theorem highTop_and (L : BitVec 64) :
    0xaaaa000000000000#64 &&& (L <<< 48) = (L &&& maa) <<< 48 := by
  bits_tac

theorem highTop_shr (L : BitVec 64) : ((L &&& maa) <<< 48) >>> 1 = ((L &&& maa) >>> 1) <<< 48 := by
  bits_tac

theorem highTop_m33 (E : BitVec 64) :
    (E <<< 48) &&& 0x3333000000000000#64 = (E <<< 48) &&& m33 := by
  bits_tac

theorem highTop_m33' (E : BitVec 64) :
    ((E <<< 48) >>> 2) &&& 0x3333000000000000#64 = ((E <<< 48) >>> 2) &&& m33 := by
  bits_tac

theorem sub_shl48 (A B : BitVec 64) : (A <<< 48) - (B <<< 48) = (A - B) <<< 48 := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow]
  ring

theorem and_maa_shl48 (L : BitVec 64) : (L <<< 48) &&& maa = (L &&& maa) <<< 48 := by
  bits_tac

/-! ## The counts -/

theorem shiftCount_W64 {n : Nat} (h : n < 64) : shiftCount .W64 (BitVec.ofNat 64 n) = n :=
  shiftCount_lit .W64 n h

section
variable [Labels]

theorem eval_nibS (env : Env) (s : Sym) : (nibS s).eval env = fromNibbles (s.eval env) := by
  simp only [nibS, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_W64 (n := 4) (by decide),
    shiftCount_W64 (n := 56) (by decide)]
  rfl

theorem eval_lowS (env : Env) (x : Sym) : (lowS x).eval env = popLowLo (x.eval env) := by
  simp only [lowS, eval_nibS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    shiftCount_W64 (n := 2) (by decide), popLowLo]
  rw [BitVec.add_comm]
  rfl

theorem eval_lowS' (env : Env) (x : Sym) : (lowS' x).eval env = popLowLo (x.eval env) := by
  simp only [lowS', eval_nibS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    shiftCount_W64 (n := 2) (by decide), popLowLo]
  rw [BitVec.add_comm, BitVec.and_comm (BitVec.ofNat 64 _)]
  rfl

theorem eval_lowTopS (env : Env) (L : Sym) :
    (lowTopS L).eval env = popLowLo (L.eval env <<< 48) := by
  simp only [lowTopS, eval_nibS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    shiftCount_W64 (n := 48) (by decide), shiftCount_W64 (n := 46) (by decide), popLowLo]
  have h1 := lowTop_and (L.eval env)
  have h2 := lowTop_shr (L.eval env)
  simp only [Sym.low, ext, Width.bits] at h1 h2 ⊢
  rw [← h1, ← h2]
  rfl

theorem eval_highS (env : Env) (x : Sym) : (highS x).eval env = popHighLo (x.eval env) := by
  simp only [highS, pairS, oddS, eval_nibS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    shiftCount_W64 (n := 1) (by decide), shiftCount_W64 (n := 2) (by decide), popHighLo,
    fromPairs]
  rfl

theorem eval_highTopS (env : Env) (L : Sym) :
    (highTopS L).eval env = popHighLo (L.eval env <<< 48) := by
  simp only [highTopS, pairS, oddS, eval_nibS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    shiftCount_W64 (n := 1) (by decide), shiftCount_W64 (n := 2) (by decide),
    shiftCount_W64 (n := 48) (by decide), popHighLo, fromPairs, BitVec.ushiftRight_eq]
  rw [highTop_and, and_maa_shl48, highTop_shr, sub_shl48, highTop_m33, highTop_m33']

end

/-- The 32-bit sums of six counts up to 64, the odd ones doubled. -/
theorem toNat_cwSum (a b c d e f : BitVec 64) (ha : a.toNat ≤ 64) (hb : b.toNat ≤ 64)
    (hc : c.toNat ≤ 64) (hd : d.toNat ≤ 64) (he : e.toNat ≤ 64) (hf : f.toNat ≤ 64) :
    (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      (BinOp.apply .add .W32 a (BinOp.apply .add .W32 b c))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W32 d (BinOp.apply .add .W32 e f))
        (BitVec.ofNat 64 2)))).toNat =
      a.toNat + b.toNat + c.toNat + 2 * (d.toNat + e.toNat + f.toNat) := by
  simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64, low_ext, toNat_ext, toNat_low,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  generalize c.toNat = C at *
  generalize d.toNat = D at *
  generalize e.toNat = E at *
  generalize f.toNat = F at *
  omega

/-- **`b6`'s sum**: the lanes' digit sums. -/
theorem eval_cwSum [Labels] (env : Env) (lo mid L : Sym) {a b c : UInt64}
    (ha : a.toBitVec = lo.eval env) (hb : b.toBitVec = mid.eval env)
    (hc : (c <<< 48).toBitVec = L.eval env <<< 48) :
    ((Sym.un .trunc .W32 (cwSum lo mid L)).eval env).toNat =
      digitSum a + digitSum b + digitSum (c <<< 48) := by
  have hl : ∀ x : BitVec 64, (popLowLo x).toNat ≤ 64 := fun x ↦ by
    rw [popLowLo_toNat]; exact pop_le _ _
  have hh : ∀ x : BitVec 64, (popHighLo x).toNat ≤ 64 := fun x ↦ by
    rw [popHighLo_toNat]; exact pop_le _ _
  simp only [cwSum, Sym.eval, eval_lowS, eval_lowS', eval_lowTopS, eval_highS, eval_highTopS]
  rw [toNat_cwSum _ _ _ _ _ _ (hl _) (hl _) (hl _) (hh _) (hh _) (hh _), digitSum_pop,
    digitSum_pop, digitSum_pop, popLowLo_toNat, popLowLo_toNat, popLowLo_toNat, popHighLo_toNat,
    popHighLo_toNat, popHighLo_toNat, ← UInt64.toNat_toBitVec a, ← UInt64.toNat_toBitVec b,
    ← UInt64.toNat_toBitVec (c <<< 48), ha, hb, hc]
  ring

/-- **`b6`'s condition**: the lanes are not a codeword. -/
theorem eval_cwCond [Labels] (env : Env) (lo mid L : Sym) {a b c : UInt64}
    (ha : a.toBitVec = lo.eval env) (hb : b.toBitVec = mid.eval env)
    (hc : (c <<< 48).toBitVec = L.eval env <<< 48) :
    (cwCond lo mid L).eval env = !isCodeword [a, b, c] := by
  have h := eval_cwSum env lo mid L ha hb hc
  have hlt : ((Sym.un .trunc .W32 (cwSum lo mid L)).eval env).toNat < 2 ^ 32 := by
    rw [Sym.eval, UnOp.apply, toNat_ext]
    exact BitVec.isLt _
  rw [cwCond, SBool.eval, SBool.eval, isCodeword]
  generalize Sym.eval env (.un .trunc .W32 (cwSum lo mid L)) = v at h hlt ⊢
  simp only [CmpOp.apply, Sym.eval]
  refine congrArg Bool.not ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← h]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp only [toNat_low, Width.bits, BitVec.toNat_ofNat] at this
    omega
  · intro he
    apply BitVec.eq_of_toNat_eq
    simp only [toNat_low, Width.bits, BitVec.toNat_ofNat]
    omega

/-- **`b6`'s sum on a codeword** is `147`. -/
theorem eval_cwVal [Labels] (env : Env) (lo mid L : Sym) {a b c : UInt64}
    (ha : a.toBitVec = lo.eval env) (hb : b.toBitVec = mid.eval env)
    (hc : (c <<< 48).toBitVec = L.eval env <<< 48) (hcw : isCodeword [a, b, c] = true) :
    (Sym.un .trunc .W32 (cwSum lo mid L)).eval env = BitVec.ofNat 64 147 := by
  have h := eval_cwSum env lo mid L ha hb hc
  simp only [isCodeword, beq_iff_eq] at hcw
  apply BitVec.eq_of_toNat_eq
  rw [h, hcw]
  rfl

end

end NativeRustcX64.XmssVerifyProof.Codeword
