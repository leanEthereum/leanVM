module

public import ProverX64V3Clmul.Pool.GPowers.SeedModel
public meta import ProverX64V3Clmul.Pool.GPowers.SeedModel
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Kraken.X64.SIMD
public import Elf.X64.Sym

/-!
# `standard`'s inlined product, as the symbolic executor writes it

The rows' loop (`b32`) multiplies two words as `F64::inv` and `g_powers`'s seed do (`mulAsm`): one carry-less
product, a second of its high word by `27` (from the frame), and the lookup of that one's high word in the 16 bytes
of `.LCPI615_15` (`nibbleReduceBytes`, as two literal lanes `lutLanes`) by `vpshufb`, the index broadcast to both
lanes by `vpshufd $238` (`maskT`). `mulT a b` is the executor's value; `eval_mulT`: it is `mul64`.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE ProverX64V3Clmul.Pool.GPowers

@[expose] public section

/-- The lookup's 16 bytes, `.LCPI615_15`, as two words. -/
def lutLo : Nat := 4709207666867968768
def lutHi : Nat := 11061596826530399192
def lutLanes : List Sym := [.lit lutLo, .lit lutHi]

/-- The lookup's index: the high word of the high word of `a · b` times `27`. -/
def idxT (a b : Sym) : Sym := .bin .clmulhi .W64 (.bin .clmulhi .W64 a b) (.lit 27)

/-- A lane of `vpshufd $238` of a vector whose high lane is `h`: `h` rebuilt from its dwords. -/
def maskT (h : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 h) (.bin .shl .W64 (.bin .shr .W64 h (.lit 32)) (.lit 32))

/-- **The product** of `a` and `b` as the executor writes it. -/
def mulT (a b : Sym) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .clmul .W64 a b) (.bin .clmul .W64 (.bin .clmulhi .W64 a b) (.lit 27)))
    (shufLaneSym lutLanes [maskT (idxT a b), maskT (idxT a b)] 0)

/-- The lookup as a 128-bit vector. -/
def lutVec : BitVec 128 := BitVec.ofNat 128 (lutLo + 2 ^ 64 * lutHi)

end

public section

/-- **Byte `c < 16` of the lookup**, picked by `vpshufb` with `c` in both lanes. -/
theorem shuffle_lut : ∀ c : Fin 16,
    lane64 (@BitVec.shuffleBytes .W128 lutVec (BitVec.ofNat 64 c.val ++ BitVec.ofNat 64 c.val)) 0 =
      BitVec.ofNat 64 (spillByte c.val) := by
  heavy_decide

variable [Kraken.Labels] (env : Env)

/-- A lane of `vpshufd $238` is the high lane. -/
theorem eval_maskT (h : Sym) : (maskT h).eval env = h.eval env := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [maskT, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

/-- The lookup's value: `spillByte` of the index. -/
theorem eval_lookup (a b : Sym) :
    (shufLaneSym lutLanes [maskT (idxT a b), maskT (idxT a b)] 0).eval env =
      BitVec.ofNat 64 (spillByte ((idxT a b).eval env).toNat) := by
  have hlt : ((idxT a b).eval env).toNat < 16 := by
    have := mulHi_tailHigh_lt (a.eval env) (b.eval env)
    simpa [idxT, Sym.eval, BinOp.apply, ext_W64, mulHi] using this
  set e := (idxT a b).eval env with he
  have hX : VecOk env lutLanes (n := 128) lutVec := by
    intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | j + 2, hj => omega
  have hM : VecOk env [maskT (idxT a b), maskT (idxT a b)] (n := 128) (e ++ e) := by
    intro j hj
    match j, hj with
    | 0, _ =>
      simp only [vlaneAt, List.getD_cons_zero, eval_maskT, ← he, lane64]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi]
    | 1, _ =>
      simp only [vlaneAt, List.getD_cons_succ, List.getD_cons_zero, eval_maskT, ← he, lane64]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi]
    | j + 2, hj => omega
  have h := vecOk_shuffleBytesSym (w := .W128) hX hM 0 (by decide)
  rw [vlaneAt_mkLanes, ite_eq_left (by decide)] at h
  rw [← h]
  have hc := shuffle_lut ⟨e.toNat, hlt⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hc
  exact hc

/-- **The product's value** is `mul64`. -/
theorem eval_mulT (a b : Sym) : (mulT a b).eval env = mul64 (a.eval env) (b.eval env) := by
  rw [← mulAsm_eq, mulAsm]
  simp only [mulT, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [eval_lookup]
  simp only [idxT, Sym.eval, BinOp.apply, ext_W64, mulHi]

end

end ProverAsm.Commit.X64.Standard
