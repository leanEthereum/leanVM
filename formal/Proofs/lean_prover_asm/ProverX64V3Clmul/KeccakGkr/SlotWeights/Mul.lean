module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Exec
import all ProverX64V3Clmul.KeccakGkr.SlotWeights.Exec
public import ProverX64V3Clmul.Field.Powers.Mul
public meta import ProverX64V3Clmul.KeccakGkr.SlotWeights.Exec

/-!
# `slot_weights`' product, as the symbolic executor writes it

The inner loop's body multiplies `eq[segment]` (region 6) by `weights[j]` (region 7) with `F192`'s
product inlined. At the weights' head the factors are loads (`ldP`, `ldX`); the edge to `aC` names
their limbs (ghosts 38 to 43), the products `p_0 x_0` and `p_1 x_1` (44 to 47), `d_2`'s qwords (48,
49) and the lookup's operand (56) (`σA_eq`); the edge to `bC` names `c_2` reduced (50) and `d_0`'s,
`d_1`'s qwords (51 to 54) (`σB_eq`); the walk to the weights' next head stores `c_0`, `c_1` and `c_2`
(`wB_store`).

`eval_*`: each is the qword of `mulUnreduced p x`, or the limb of `mul p x`, that it stands for, by
`mulUnreduced_eq` and `Powers.reduce_asm`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (cl xr lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi eval_xr
  reduce_asm mul8_eq vecOk_table lane64_pair_zero lane64_pair_one toNat_shr60_lt eval_shr60 tableLanes)

@[expose] public section

/-- `eq[segment]`'s limb at `o`. -/
def ldP (o : Nat) : Sym := .load 6 o 8
/-- `weights[j]`'s limb at `o`. -/
def ldX (o : Nat) : Sym := .load 7 o 8

/-- `d_2`'s qword (`op`) from the loads. -/
def d2L (op : BinOp) : Sym :=
  xr (xr (cl op (ldP 0) (ldX 0)) (cl op (ldP 8) (ldX 8))) (cl op (xr (ldP 16) (ldP 0)) (xr (ldX 16) (ldX 0)))

/-- The lookup's operand: `d_2`'s high qword's top nibble, as `vpsrlq` then `vpshufd` leave it. -/
def maskOf (h : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 (.bin .shr .W64 h (.lit 60)))
    (.bin .shl .W64 (.bin .shr .W64 (.bin .shr .W64 h (.lit 60)) (.lit 32)) (.lit 32))

def σAx : List (Nat × Sym) :=
  [(38, ldP 0), (39, ldP 8), (40, ldP 16), (41, ldX 0), (42, ldX 8), (43, ldX 16),
    (44, cl .clmul (ldP 0) (ldX 0)), (45, cl .clmulhi (ldP 0) (ldX 0)),
    (46, cl .clmul (ldP 8) (ldX 8)), (47, cl .clmulhi (ldP 8) (ldX 8)),
    (48, d2L .clmul), (49, d2L .clmulhi), (56, maskOf (d2L .clmulhi))]

/-- `z = h + h ^ h`, `h · (x + 1)`. -/
abbrev zS' (h : Sym) : Sym := zS h

/-- `c_2`: `d_2` reduced. -/
def c2S : Sym :=
  xr (xr (.bin .mul .W64 (zS (.var 49)) (.lit 8)) (xr (shufLaneSym tableLanes [.var 56, .var 56] 0) (.var 48)))
    (zS (.var 49))

/-- `d_0`'s (`j = 0`) and `d_1`'s (`j = 1`) qwords (`op`) at `aC`. -/
def d0A (op : BinOp) (lo hi : Nat) : Sym :=
  xr (cl op (.var 40) (.var 43)) (xr (.var lo) (xr (cl op (xr (.var 40) (.var 39)) (xr (.var 43) (.var 42))) (.var hi)))
def d1A (op : BinOp) (q : Nat) : Sym :=
  xr (cl op (xr (.var 39) (ldP 0)) (xr (ldX 0) (.var 42)))
    (xr (cl op (xr (.var 40) (.var 39)) (xr (.var 43) (.var 42))) (.var q))

def σBx : List (Nat × Sym) :=
  [(50, c2S), (51, d0A .clmul 46 44), (52, d1A .clmul 44), (53, d0A .clmulhi 47 45), (54, d1A .clmulhi 45)]

/-- `vpshufb`'s lookup of `d_0`'s and `d_1`'s top nibbles. -/
def spB (j : Nat) : Sym :=
  shufLaneSym tableLanes [.bin .shr .W64 (.var 53) (.lit 60), .bin .shr .W64 (.var 54) (.lit 60)] j

/-- Limb `j < 2` reduced. -/
def cB (j : Nat) : Sym :=
  xr (xr (xr (.var (51 + j)) (spB j)) (.bin .shl .W64 (zS (.var (53 + j))) (.lit 3))) (zS (.var (53 + j)))

end

public section

theorem σA_eq : σA = σAx := by heavy_decide

theorem σB_eq : σB = σBx := by heavy_decide

/-- **The product's stores**: the output's entry (region 8), its limbs `cB 0`, `cB 1`, `c_2`. -/
theorem wB_store : ∀ o < 24,
    findWrite 8 o wB.S0.mem = some ([cB 0, cB 1, .var 50].getD (o / 8) (.lit 0), o % 8) ∧
      findWrite 8 o wB.S1.mem = some ([cB 0, cB 1, .var 50].getD (o / 8) (.lit 0), o % 8) := by
  heavy_decide

end

/-! ## The values -/

public section
variable [Kraken.Labels] (env : Env)

/-- The factors at the weights' head, from the loads. -/
@[expose] def pL : F192 := ⟨(ldP 0).eval env, (ldP 8).eval env, (ldP 16).eval env⟩
@[expose] def xL : F192 := ⟨(ldX 0).eval env, (ldX 8).eval env, (ldX 16).eval env⟩

/-- The factors from the ghosts. -/
@[expose] def pV : F192 := ⟨env.vars 38, env.vars 39, env.vars 40⟩
@[expose] def xV : F192 := ⟨env.vars 41, env.vars 42, env.vars 43⟩

theorem eval_d2L_lo : (d2L .clmul).eval env = lo64 (mulUnreduced (pL env) (xL env)).d2 := by
  simp only [d2L, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, pL, xL]
  ac_rfl

theorem eval_d2L_hi : (d2L .clmulhi).eval env = hi64 (mulUnreduced (pL env) (xL env)).d2 := by
  simp only [d2L, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, pL, xL]
  ac_rfl

/-- The ghosts at `aC`: the limbs, the products, `d_2`'s qwords and the lookup's operand. -/
structure AVals : Prop where
  p0 : (ldP 0).eval env = env.vars 38
  x0 : (ldX 0).eval env = env.vars 41
  g44 : env.vars 44 = lo64 (BitVec.clmul (env.vars 38) (env.vars 41))
  g45 : env.vars 45 = hi64 (BitVec.clmul (env.vars 38) (env.vars 41))
  g46 : env.vars 46 = lo64 (BitVec.clmul (env.vars 39) (env.vars 42))
  g47 : env.vars 47 = hi64 (BitVec.clmul (env.vars 39) (env.vars 42))
  g48 : env.vars 48 = lo64 (mulUnreduced (pV env) (xV env)).d2
  g49 : env.vars 49 = hi64 (mulUnreduced (pV env) (xV env)).d2
  g56 : env.vars 56 = env.vars 49 >>> 60

variable {env}

theorem eval_d0A_lo (h : AVals env) :
    (d0A .clmul 46 44).eval env = lo64 (mulUnreduced (pV env) (xV env)).d0 := by
  simp only [d0A, eval_xr, eval_cl_lo, Sym.eval, h.g44, h.g46, mulUnreduced_eq, lo64_xor, pV, xV]
  ac_rfl

theorem eval_d0A_hi (h : AVals env) :
    (d0A .clmulhi 47 45).eval env = hi64 (mulUnreduced (pV env) (xV env)).d0 := by
  simp only [d0A, eval_xr, eval_cl_hi, Sym.eval, h.g45, h.g47, mulUnreduced_eq, hi64_xor, pV, xV]
  ac_rfl

theorem eval_d1A_lo (h : AVals env) :
    (d1A .clmul 44).eval env = lo64 (mulUnreduced (pV env) (xV env)).d1 := by
  simp only [d1A, eval_xr, eval_cl_lo, Sym.eval, h.g44, h.p0, h.x0, mulUnreduced_eq, lo64_xor, pV, xV]
  ac_rfl

theorem eval_d1A_hi (h : AVals env) :
    (d1A .clmulhi 45).eval env = hi64 (mulUnreduced (pV env) (xV env)).d1 := by
  simp only [d1A, eval_xr, eval_cl_hi, Sym.eval, h.g45, h.p0, h.x0, mulUnreduced_eq, hi64_xor, pV, xV]
  ac_rfl

/-- The lookup of `d_2`'s high qword's top nibble. -/
theorem eval_tq (h : AVals env) :
    (shufLaneSym tableLanes [.var 56, .var 56] 0).eval env = gSpillOf (env.vars 49 >>> 60) := by
  have hM : VecOk env [.var 56, .var 56] (n := 128) (pair (env.vars 49 >>> 60) (env.vars 49 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (h.g56).symm
    | 1, _ => rw [lane64_pair_one]; exact (h.g56).symm
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at hv
  rw [← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

/-- The lookup's operand: the top nibble. -/
theorem eval_maskOf (h : Sym) : (maskOf h).eval env = h.eval env >>> 60 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [maskOf, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 92 + (i - 32) = 60 + i by omega]

theorem eval_zS (x : Sym) : (zS x).eval env = x.eval env + x.eval env ^^^ x.eval env := by
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- **`c_2`**: `d_2` reduced. -/
theorem eval_c2S (h : AVals env) :
    c2S.eval env = ProverAsm.Field.reduceHalves (env.vars 48) (env.vars 49) := by
  rw [← reduce_asm]
  simp only [c2S, eval_xr, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_tq h, eval_zS, mul8_eq]
  ac_rfl

/-- The ghosts at `bC`: `d_0`'s, `d_1`'s qwords. -/
structure BVals (env : Env) : Prop where
  g51 : env.vars 51 = lo64 (mulUnreduced (pV env) (xV env)).d0
  g52 : env.vars 52 = lo64 (mulUnreduced (pV env) (xV env)).d1
  g53 : env.vars 53 = hi64 (mulUnreduced (pV env) (xV env)).d0
  g54 : env.vars 54 = hi64 (mulUnreduced (pV env) (xV env)).d1

/-- The lookup of `d_0`'s and `d_1`'s top nibbles. -/
theorem eval_spB {j : Nat} (hj : j < 2) :
    (spB j).eval env = gSpillOf (env.vars (53 + j) >>> 60) := by
  have hM : VecOk env [.bin .shr .W64 (.var 53) (.lit 60), .bin .shr .W64 (.var 54) (.lit 60)]
      (n := 128) (pair (env.vars 53 >>> 60) (env.vars 54 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_shr60 env 53).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_shr60 env 54).symm
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at hv
  rw [spB, ← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

/-- **`c_0`, `c_1`**: `d_0`, `d_1` reduced. -/
theorem eval_cB {j : Nat} (hj : j < 2) :
    (cB j).eval env = ProverAsm.Field.reduceHalves (env.vars (51 + j)) (env.vars (53 + j)) := by
  rw [← reduce_asm]
  simp only [cB, eval_xr, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_spB hj, eval_zS]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]

/-- **The stored element is the product.** -/
theorem stored_mul (hb : BVals env) (h48 : env.vars 48 = lo64 (mulUnreduced (pV env) (xV env)).d2)
    (h49 : env.vars 49 = hi64 (mulUnreduced (pV env) (xV env)).d2) (c2 : BitVec 64)
    (hc2 : c2 = ProverAsm.Field.reduceHalves (env.vars 48) (env.vars 49)) :
    (⟨(cB 0).eval env, (cB 1).eval env, c2⟩ : F192) = mul (pV env) (xV env) := by
  rw [eval_cB (by decide), eval_cB (by decide), hc2, mul, F192Unreduced.reduce_eq]
  simp only [ProverAsm.Field.reduce, Nat.add_zero, Nat.reduceAdd, hb.g51, hb.g53, hb.g52, hb.g54,
    h48, h49]

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
