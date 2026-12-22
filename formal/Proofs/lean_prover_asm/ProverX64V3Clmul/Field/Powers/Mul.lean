module

public import ProverX64V3Clmul.Field.Powers.Exec
public import ProverAsm.FieldE.Equiv
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The loop body's product, as the symbolic executor writes it

`powers`' loop multiplies its accumulator `p` (ghosts 25, 26, 27) by `x` (ghosts 22, 23, 24) with
`F192`'s product inlined (`x86_64::mul_unreduced`, then `x86_64::reduce`):

- the unreduced coefficients' qwords (`dT`): `loT`, `hiT` (`d0`, `d1`, `y^0` and `y^1`) and `eT`
  (`d2`), each `xor` of carry-less products, are the qwords of `mulUnreduced p x` (`eval_dT…`);
- the reduction of `d0`, `d1` (`cT`), with `vpshufb`'s lookup of the top nibbles in `G_SPILL`
  (`sp`), and of `d2` (`c2T`, the lookup `tq`), is `gf2_64::reduce` (`eval_cT`, `eval_c2T`).

So the limbs the loop stores are `mul p x`'s (`FieldE.toE_mul`).
-/

namespace ProverX64V3Clmul.Field.Powers

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE LeanVM.Parameters

public section

/-! ## The unreduced coefficients -/

/-- The low qword of a 128-bit value. -/
abbrev lo64 (p : BitVec 128) : BitVec 64 := p.setWidth 64
/-- The high qword. -/
abbrev hi64 (p : BitVec 128) : BitVec 64 := (p >>> 64).setWidth 64

theorem lo64_xor (p q : BitVec 128) : lo64 (p ^^^ q) = lo64 p ^^^ lo64 q := BitVec.setWidth_xor
theorem hi64_xor (p q : BitVec 128) : hi64 (p ^^^ q) = hi64 p ^^^ hi64 q := by
  simp only [hi64, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

variable [Kraken.Labels] (env : Env)

theorem eval_cl_lo (a b : Sym) :
    (cl .clmul a b).eval env = lo64 (BitVec.clmul (a.eval env) (b.eval env)) := by
  simp only [cl, Sym.eval, BinOp.apply, ext_W64]

theorem eval_cl_hi (a b : Sym) :
    (cl .clmulhi a b).eval env = hi64 (BitVec.clmul (a.eval env) (b.eval env)) := by
  simp only [cl, Sym.eval, BinOp.apply, ext_W64]

theorem eval_xr (a b : Sym) : (xr a b).eval env = a.eval env ^^^ b.eval env := by
  simp only [xr, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- The F192 of three ghosts. -/
@[expose] def f192Of (g : Nat → BitVec 64) (a b c : Nat) : F192 := ⟨g a, g b, g c⟩

omit [Kraken.Labels] in
theorem f192Of_eq (g : Nat → BitVec 64) (a b c : Nat) : f192Of g a b c = ⟨g a, g b, g c⟩ := rfl

/-- The accumulator and `x` of an environment. -/
abbrev pOf : F192 := f192Of env.vars 25 26 27
abbrev xOf : F192 := f192Of env.vars 22 23 24

theorem eval_d0T_lo : (d0T .clmul).eval env = lo64 (mulUnreduced (pOf env) (xOf env)).d0 := by
  simp only [d0T, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d0T_hi : (d0T .clmulhi).eval env = hi64 (mulUnreduced (pOf env) (xOf env)).d0 := by
  simp only [d0T, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d1T_lo : (d1T .clmul).eval env = lo64 (mulUnreduced (pOf env) (xOf env)).d1 := by
  simp only [d1T, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d1T_hi : (d1T .clmulhi).eval env = hi64 (mulUnreduced (pOf env) (xOf env)).d1 := by
  simp only [d1T, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d2T_lo : (d2T .clmul).eval env = lo64 (mulUnreduced (pOf env) (xOf env)).d2 := by
  simp only [d2T, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d2T_hi : (d2T .clmulhi).eval env = hi64 (mulUnreduced (pOf env) (xOf env)).d2 := by
  simp only [d2T, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f192Of]
  ac_rfl

/-! ## The reduction -/

omit [Kraken.Labels] in
/-- Shifts compose. -/
theorem ushiftRight_ushiftRight (x : BitVec 64) (a b : ℕ) : x >>> a >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

omit [Kraken.Labels] in
theorem toNat_shr60_lt (h : BitVec 64) : (h >>> 60).toNat < 16 := by
  have := h.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

omit [Kraken.Labels] in
/-- The code's reduction of one qword pair is `gf2_64::reduce`'s. -/
theorem reduce_asm (l h : BitVec 64) :
    l ^^^ gSpillOf (h >>> 60) ^^^ (h + h ^^^ h) <<< 3 ^^^ (h + h ^^^ h) =
      ProverAsm.Field.reduceHalves l h := by
  have h2 : h + h = h <<< 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 1) = 2#64 from rfl]
    bv_omega
  rw [h2]
  simp only [gSpillOf, ProverAsm.Field.reduceHalves, ushiftRight_ushiftRight,
    BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

omit [Kraken.Labels] in
theorem mul8_eq (x : BitVec 64) : x * 8#64 = x <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem vecOk_table : VecOk env tableLanes (n := 128) gSpill := by
  intro j hj
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, hj => omega

omit [Kraken.Labels] in
theorem lane64_pair_zero (a b : BitVec 64) : lane64 (pair a b) 0 = a := lane_pair_zero a b
omit [Kraken.Labels] in
theorem lane64_pair_one (a b : BitVec 64) : lane64 (pair a b) 1 = b := lane_pair_one a b

theorem eval_shr60 (i : Nat) :
    (Sym.bin .shr .W64 (.var i) (.lit 60)).eval env = env.vars i >>> 60 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

/-- **The lookup of `d0`'s and `d1`'s top nibbles.** -/
theorem eval_sp {j : Nat} (hj : j < 2) :
    (sp j).eval env = gSpillOf (env.vars (33 + j) >>> 60) := by
  have hM : VecOk env [.bin .shr .W64 (.var 33) (.lit 60), .bin .shr .W64 (.var 34) (.lit 60)]
      (n := 128) (pair (env.vars 33 >>> 60) (env.vars 34 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_shr60 env 33).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_shr60 env 34).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at h
  rw [sp, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

theorem eval_maskB : maskB.eval env = env.vars 36 >>> 60 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [maskB, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 92 + (i - 32) = 60 + i by omega]

/-- **The lookup of `d2`'s high top nibble.** -/
theorem eval_tq : (tq 0).eval env = gSpillOf (env.vars 36 >>> 60) := by
  have hM : VecOk env [maskB, maskB] (n := 128) (pair (env.vars 36 >>> 60) (env.vars 36 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_maskB env).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_maskB env).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at h
  rw [tq, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

theorem eval_zS (h : Sym) : (zS h).eval env = h.eval env + h.eval env ^^^ h.eval env := by
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- **`d0`'s and `d1`'s limbs reduced**: `gf2_64::reduce`. -/
theorem eval_cT {j : Nat} (hj : j < 2) :
    (cT j (.var (31 + j)) (.var (33 + j))).eval env =
      ProverAsm.Field.reduceHalves (env.vars (31 + j)) (env.vars (33 + j)) := by
  rw [← reduce_asm]
  simp only [cT, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_sp env hj]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- **`d2` reduced.** -/
theorem eval_c2T : c2T.eval env = ProverAsm.Field.reduceHalves (env.vars 35) (env.vars 36) := by
  rw [← reduce_asm]
  simp only [c2T, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_tq, mul8_eq]
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

end ProverX64V3Clmul.Field.Powers
