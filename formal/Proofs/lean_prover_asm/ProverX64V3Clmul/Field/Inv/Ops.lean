module

public import ProverX64V3Clmul.Field.Inv.Asm
public meta import ProverX64V3Clmul.Pool.GPowers.SeedModel
public meta import Kraken.X64.SIMD
public import ProverAsm.Runtime.GPowersSite
public import Elf.X64.Sym

/-!
# `F64::inv`'s square and product, as the symbolic executor writes them

The executor's values of one inlined square (`sqT x`) and one inlined product (`mulT a b`) of
`F64::inv`, as `Sym` templates over their inputs, and their values (`eval_sqT`, `eval_mulT`):
`sqP`, the code's square (`F64::square`, `sqP_eq`), and `mul64`.

The product's lookup is `vpshufb` of the 16 bytes of `.LCPI747_0` (`spillLanes`, literal) by the
high word `idxT a b` of the second carry-less product, broadcast to both lanes by `vpshufd $238`
(`maskT`). That word is below 16 (`mulHi_tailHigh_lt`), and byte `c < 16` of the lookup is
`spillByte c` (`shuffle_spill`, checked on the 16 values).
-/

namespace ProverX64V3Clmul.Field.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE ProverX64V3Clmul.Pool.GPowers

@[expose] public section

/-- `pdep`'s mask, the even bits, as R14 holds it. -/
def evenLit : Sym := .lit 6148914691236517205

/-- The square's high half, spread: `pdep(x >> 32, even)`. -/
def hiS (x : Sym) : Sym := .bin .pdep .W64 (.bin .shr .W64 x (.lit 32)) evenLit

/-- The high half's spill, `(hi >> 60 | hi >> 61) ^ hi`. -/
def vS (x : Sym) : Sym :=
  .bin .xor .W64 (.bin .or .W64 (.bin .shr .W64 (hiS x) (.lit 60)) (.bin .shr .W64 (hiS x) (.lit 61)))
    (hiS x)

/-- **The square** of `x` as the executor writes it. -/
def sqT (x : Sym) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vS x) (.lit 4)) (.bin .mul .W64 (vS x) (.lit 8)))
      (.bin .xor .W64 (.bin .add .W64 (vS x) (vS x)) (.bin .pdep .W64 x evenLit)))
    (vS x)

/-- The lookup's 16 bytes, `.LCPI747_0`, as two lanes. -/
def spillLo : Nat := ProverAsm.Runtime.gPowersConstWord % 2 ^ 64
def spillHi : Nat := ProverAsm.Runtime.gPowersConstWord / 2 ^ 64
def spillLanes : List Sym := [.lit spillLo, .lit spillHi]

/-- The lookup's index: the high word of the high word of `a · b` times `27`. -/
def idxT (a b : Sym) : Sym := .bin .clmulhi .W64 (.bin .clmulhi .W64 a b) (.lit 27)

/-- A lane of `vpshufd $238` of a vector whose high lane is `h`: `h` rebuilt from its dwords. -/
def maskT (h : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 h) (.bin .shl .W64 (.bin .shr .W64 h (.lit 32)) (.lit 32))

/-- **The product** of `a` and `b` as the executor writes it. -/
def mulT (a b : Sym) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .clmul .W64 a b) (.bin .clmul .W64 (.bin .clmulhi .W64 a b) (.lit 27)))
    (shufLaneSym spillLanes [maskT (idxT a b), maskT (idxT a b)] 0)

/-- The lookup as a 128-bit vector. -/
def spillVec : BitVec 128 := BitVec.ofNat 128 ProverAsm.Runtime.gPowersConstWord

end

public section

/-- **Byte `c < 16` of the lookup**, picked by `vpshufb` with `c` in both lanes. -/
theorem shuffle_spill : ∀ c : Fin 16,
    lane64 (@BitVec.shuffleBytes .W128 spillVec (BitVec.ofNat 64 c.val ++ BitVec.ofNat 64 c.val)) 0 =
      BitVec.ofNat 64 (spillByte c.val) := by
  decide +kernel

variable [Kraken.Labels] (env : Env)

/-- **The square's value** is the code's square. -/
theorem eval_sqT (x : Sym) : (sqT x).eval env = sqP (x.eval env) := by
  have h32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  have h60 : shiftCount .W64 (BitVec.ofNat 64 60) = 60 := rfl
  have h61 : shiftCount .W64 (BitVec.ofNat 64 61) = 61 := rfl
  have h4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [sqT, vS, hiS, evenLit, Sym.eval, BinOp.apply, low_W64, ext_W64, h32, h60, h61, h4]
  rfl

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

/-- **A lookup of the 16 bytes** in the lanes `la` by an index `i` below 16 in both mask lanes:
`spillByte` of the index. -/
theorem eval_shufLookup {la : List Sym} (hX : VecOk env la (n := 128) spillVec) (i : Sym)
    (hlt : (i.eval env).toNat < 16) :
    (shufLaneSym la [maskT i, maskT i] 0).eval env = BitVec.ofNat 64 (spillByte (i.eval env).toNat) := by
  set e := i.eval env with he
  have hM : VecOk env [maskT i, maskT i] (n := 128) (e ++ e) := by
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
  have hc := shuffle_spill ⟨e.toNat, hlt⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hc
  exact hc

/-- The lookup's value: `spillByte` of the index. -/
theorem eval_lookup (a b : Sym) :
    (shufLaneSym spillLanes [maskT (idxT a b), maskT (idxT a b)] 0).eval env =
      BitVec.ofNat 64 (spillByte ((idxT a b).eval env).toNat) := by
  refine eval_shufLookup env (fun j hj ↦ ?_) _ ?_
  · match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | j + 2, hj => omega
  · have := mulHi_tailHigh_lt (a.eval env) (b.eval env)
    simpa [idxT, Sym.eval, BinOp.apply, ext_W64, mulHi] using this

/-- **The product's value** is `mul64`. -/
theorem eval_mulT (a b : Sym) : (mulT a b).eval env = mul64 (a.eval env) (b.eval env) := by
  rw [← mulAsm_eq, mulAsm]
  simp only [mulT, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [eval_lookup]
  simp only [idxT, Sym.eval, BinOp.apply, ext_W64, mulHi]

end

end ProverX64V3Clmul.Field.Inv
