/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Bits

  **`Subspace::at`'s inlined field arithmetic in the words the code computes.** The image inlines `K`'s product
  after each `clmul` call and `K::square` without a call: a product's reduction drops the `>>> 63` term of the
  spill (a carry-less product's high word has its top bit clear), and the square spreads each 32-bit half of the
  basis (`Model.lo128_spread`, `Model.hi128_spread`) and, knowing its high word's bits are the even ones, drops the
  same term and replaces a `^^^` of disjoint shifts by `|||`. The identities on bits are proved bit by bit.

  ## Main definitions

  * `redW`: `Model.reduce` of a carry-less product, on its two words, as the code computes it
  * `sqH`, `sqL`: the high and low words of the basis' spread, as the code computes them

  ## Main results

  * `baseMul_redW`: `Model.baseMul` through `redW`
  * `kSquare_code`: `Model.kSquare` in the code's form
-/

import Rv64mc.Proof.Field.U128
import Rv64mc.Model.Extra.Field
import Rv64mc.Proof.Whir.SubspaceAtW.Model

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Rv64mc.Spec.Field LeanVM.Parameters

/-- **A carry-less product's reduction, as the code computes it** from its low word `l` and high word `h`. -/
def redW (l h : Word) : Word :=
  let v := (h >>> 61 ^^^ h >>> 60) ^^^ h
  l ^^^ v ^^^ v <<< 1 ^^^ v <<< 3 ^^^ v <<< 4

/-- A carry-less product's high word has its top bit clear. -/
theorem hi_clmul_shr63 (a b : Word) : hi128 (Model.clmul a b) >>> 63 = 0#64 := by
  rw [Model.clmul, hi128_join, ← BitVec.shiftRight_add]
  exact BitVec.ushiftRight_eq_zero (by decide)

/-- **`Model.baseMul` through `redW`.** -/
theorem baseMul_redW (a b : Word) :
    Model.baseMul a b = redW (lo128 (Model.clmul a b)) (hi128 (Model.clmul a b)) := by
  show Model.reduce _ = _
  unfold Model.reduce redW
  simp only [lo128, hi128] at *
  rw [show (Model.clmul a b >>> 64).setWidth 64 >>> 63 = 0#64 from hi_clmul_shr63 a b, BitVec.zero_xor,
    BitVec.xor_comm ((Model.clmul a b >>> 64).setWidth 64)]

/-- The even bits' mask clears the top bit. -/
theorem shr63_m5 (x : Word) : (x &&& 0x5555555555555555#64) >>> 63 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ 1 ≤ i by omega) with h | h
  · subst h; simp
  · simp [BitVec.getLsbD_of_ge (x &&& 0x5555555555555555#64) (63 + i) (by omega)]

/-- An even-bit word's two shifts of the spill have disjoint bits. -/
theorem or_even (x : Word) :
    (x &&& 0x5555555555555555#64) >>> 61 ||| (x &&& 0x5555555555555555#64) >>> 60 =
      (x &&& 0x5555555555555555#64) >>> 61 ^^^ (x &&& 0x5555555555555555#64) >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i < 4 ∨ 4 ≤ i by omega) with h | h
  · interval_cases i <;> simp
  · simp [BitVec.getLsbD_of_ge (x &&& 0x5555555555555555#64) (61 + i) (by omega),
      BitVec.getLsbD_of_ge (x &&& 0x5555555555555555#64) (60 + i) (by omega)]

/-- **The basis' spread's high word**, as the code computes it. -/
def sqH (b : Word) : Word := Model.spreadTail ((b >>> 32 <<< 16 ||| b >>> 32) &&& 0x0000FFFF0000FFFF#64)

/-- **The basis' spread's low word**, as the code computes it. -/
def sqL (b : Word) : Word := Model.spreadTail ((b <<< 16 ||| b <<< 48 >>> 48) &&& 0x0000FFFF0000FFFF#64)

theorem spreadTail_m5 (x : Word) :
    Model.spreadTail x = (Model.spreadStep 2 0x3333333333333333#64 (Model.spreadStep 4 0x0F0F0F0F0F0F0F0F#64
      (Model.spreadStep 8 0x00FF00FF00FF00FF#64 x)) <<< 1 ||| Model.spreadStep 2 0x3333333333333333#64
        (Model.spreadStep 4 0x0F0F0F0F0F0F0F0F#64 (Model.spreadStep 8 0x00FF00FF00FF00FF#64 x))) &&&
      0x5555555555555555#64 := rfl

/-- **`Model.kSquare` in the code's form**: the spill `(H >>> 61 ||| H >>> 60) ^^^ H` of the spread's high word
`H`, folded into its low word `L`. -/
theorem kSquare_code (b : Word) :
    Model.kSquare b =
      let v := (sqH b >>> 61 ||| sqH b >>> 60) ^^^ sqH b
      sqL b ^^^ v ^^^ v <<< 1 ^^^ v <<< 3 ^^^ v <<< 4 := by
  have h63 : sqH b >>> 63 = 0#64 := by unfold sqH; rw [spreadTail_m5]; exact shr63_m5 _
  have hor : sqH b >>> 61 ||| sqH b >>> 60 = sqH b >>> 61 ^^^ sqH b >>> 60 := by
    unfold sqH; rw [spreadTail_m5]; exact or_even _
  show Model.reduce _ = _
  unfold Model.reduce
  simp only []
  rw [show (Model.spread b).setWidth 64 = sqL b from Model.lo128_spread b,
    show (Model.spread b >>> 64).setWidth 64 = sqH b from Model.hi128_spread b, h63, BitVec.zero_xor, hor,
    BitVec.xor_comm (sqH b) (sqH b >>> 61 ^^^ sqH b >>> 60)]

/-- **The square's spill-folded high word**, as the code computes it. -/
def sqV (b : Word) : Word := (sqH b >>> 61 ||| sqH b >>> 60) ^^^ sqH b

/-- **`Model.kSquare` through `sqL` and `sqV`.** -/
theorem kSquare_sqV (b : Word) :
    Model.kSquare b = sqL b ^^^ sqV b ^^^ sqV b <<< 1 ^^^ sqV b <<< 3 ^^^ sqV b <<< 4 :=
  kSquare_code b

/-- **One step of the basis in the code's words**: the product `root * basis` reduced, plus the square. -/
theorem step_code (r b : K) :
    redW (lo128 (Model.clmul r.toBitVec b.toBitVec)) (hi128 (Model.clmul r.toBitVec b.toBitVec)) ^^^
      (sqL b.toBitVec ^^^ sqV b.toBitVec ^^^ sqV b.toBitVec <<< 1 ^^^ sqV b.toBitVec <<< 3 ^^^
        sqV b.toBitVec <<< 4) = (Rv64mc.Proof.Whir.SubspaceAtW.step r b).toBitVec := by
  rw [← Rv64mc.Proof.Whir.SubspaceAtW.step_bits, baseMul_redW, ← kSquare_sqV, Model.kSquare]

end Rv64mc.ProofF.Whir.SubspaceAt
