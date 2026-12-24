module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddValue
public import ProverX64V3Clmul.Field.Powers.Mul

/-!
# `add_scalar`'s inlined reduction, as the symbolic executor writes it (x86-64)

From `.LBB220_291` (directives `1614`–`1639`) the code reduces the accumulators' XOR, `d0` in RBX,
R15 (ghosts `116`, `117`), `d1` and `d2` in YMM4's lanes (`118` to `121`), with `vpshufb`'s lookup
of the top nibbles in the table `.LCPI220_0` (`tableLanes`):

- `cA j`, `j < 2`: `c_0`, `c_1`, `d_j`'s qwords reduced; `vpblendd` and `vmovq` leave the high
  qword as its two halves joined (`joinQ`);
- `c2A`: `c_2`, `d_2` reduced, the lookup's operand `vmovd`'s (`maskA`);
- `cntA`: the sponge's count plus one.

`eval_cA`, `eval_c2A`: each is `gf2_64::reduce` of its qwords (`Powers.reduce_asm`), so the three
are the limbs of `(accOf g).reduce` (`reduce_accOf`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (zS tableLanes reduce_asm mul8_eq vecOk_table lane64_pair_zero
  lane64_pair_one toNat_shr60_lt)

@[expose] public section

/-- `v`'s low and high halves joined, as `vpblendd` and `vmovq` leave a qword. -/
def joinQ (v : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 v) (.bin .shl .W64 (.bin .shr .W64 v (.lit 32)) (.lit 32))

/-- A joined qword's top nibble, `vpsrlq`'s. -/
def nibS (v : Sym) : Sym := .bin .shr .W64 (joinQ v) (.lit 60)

/-- `vpshufb`'s lookup of `d_0`'s and `d_1`'s top nibbles, lane `j`. -/
def spA (j : Nat) : Sym := shufLaneSym tableLanes [nibS (.var 117), nibS (.var 119)] j

/-- `c_j`, `j < 2`: `d_j`'s qwords (ghosts `116 + 2 j`, `117 + 2 j`) reduced. -/
def cA (j : Nat) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64
      (.bin .xor .W64 (.var (116 + 2 * j))
        (.bin .shl .W64 (zS (joinQ (.var (117 + 2 * j)))) (.lit 3)))
      (zS (joinQ (.var (117 + 2 * j)))))
    (spA j)

/-- The lookup's operand for `d_2`: its high qword's top nibble, `vmovd`'s. -/
def maskA : Sym := .un .trunc .W32 (.bin .shr .W64 (.var 121) (.lit 60))

/-- `c_2`: `d_2`'s qwords (ghosts `120`, `121`) reduced. -/
def c2A : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .xor .W64 (.var 120) (.bin .mul .W64 (zS (.var 121)) (.lit 8)))
      (zS (.var 121)))
    (shufLaneSym tableLanes [maskA, maskA] 0)

/-- The sponge's count plus one. -/
def cntA : Sym := .bin .add .W64 (.load 3 232 8) (.lit 1)

end

/-! ## The values -/

public section

variable [Kraken.Labels] (env : Env)

theorem eval_zS' (x : Sym) : (zS x).eval env = x.eval env + x.eval env ^^^ x.eval env := by
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- A joined qword is the qword. -/
theorem eval_joinS (v : Sym) : (joinQ v).eval env = v.eval env := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [joinQ, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 32 + (i - 32) = i by omega, hi]

theorem eval_nibS (v : Sym) : (nibS v).eval env = v.eval env >>> 60 := by
  simp only [nibS, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_joinS]
  rfl

/-- **The lookup of `d_0`'s and `d_1`'s top nibbles.** -/
theorem eval_spA {j : Nat} (hj : j < 2) :
    (spA j).eval env = gSpillOf (env.vars (117 + 2 * j) >>> 60) := by
  have hM : VecOk env [nibS (.var 117), nibS (.var 119)] (n := 128)
      (pair (env.vars 117 >>> 60) (env.vars 119 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_nibS env (.var 117)).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_nibS env (.var 119)).symm
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j
    (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at hv
  rw [spA, ← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

/-- **`c_0`, `c_1`**: `d_0`, `d_1` reduced. -/
theorem eval_cA {j : Nat} (hj : j < 2) :
    (cA j).eval env =
      ProverAsm.Field.reduceHalves (env.vars (116 + 2 * j)) (env.vars (117 + 2 * j)) := by
  rw [← reduce_asm]
  simp only [cA, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_spA env hj, eval_zS', eval_joinS]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  ac_rfl

/-- The lookup's operand: the top nibble. -/
theorem eval_maskA : maskA.eval env = env.vars 121 >>> 60 := by
  simp only [maskA, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi, decide_false, decide_true, Bool.false_and, Bool.and_false]
    exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

/-- **`c_2`**: `d_2` reduced. -/
theorem eval_c2A :
    c2A.eval env = ProverAsm.Field.reduceHalves (env.vars 120) (env.vars 121) := by
  have hM : VecOk env [maskA, maskA] (n := 128)
      (pair (env.vars 121 >>> 60) (env.vars 121 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_maskA env).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_maskA env).symm
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at hv
  have hq : (shufLaneSym tableLanes [maskA, maskA] 0).eval env =
      gSpillOf (env.vars 121 >>> 60) := by
    rw [← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
    exact lane64_pair_zero _ _
  rw [← reduce_asm]
  simp only [c2A, Sym.eval, BinOp.apply, low_W64, ext_W64, hq, eval_zS', mul8_eq]
  ac_rfl

end

/-! ## The limbs -/

public section

/-- **The accumulators' reduction**, limb by limb: each coefficient's qwords reduced. -/
theorem reduce_accOf (g : Nat → BitVec 64) :
    (accOf g).reduce = ⟨ProverAsm.Field.reduceHalves (g 116) (g 117),
      ProverAsm.Field.reduceHalves (g 118) (g 119),
      ProverAsm.Field.reduceHalves (g 120) (g 121)⟩ := by
  have hp : ∀ a b : BitVec 64, b ++ a = pair a b := fun _ _ ↦ rfl
  rw [F192Unreduced.reduce_eq]
  simp only [accOf, reduce_eq_lanes, hp, lane_pair_zero, lane_pair_one]

/-- A limb of an element read back from `F192.toE`. -/
theorem toE_c0 (f : F192) : f.toE.c0.lane.toNat = f.c0.toNat := rfl
theorem toE_c1 (f : F192) : f.toE.c1.lane.toNat = f.c1.toNat := rfl
theorem toE_c2 (f : F192) : f.toE.c2.lane.toNat = f.c2.toNat := rfl

end

end ProverX64V3Clmul.KeccakGkr.Prove
