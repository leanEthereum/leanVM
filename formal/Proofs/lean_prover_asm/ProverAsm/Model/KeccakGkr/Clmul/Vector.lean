module

public import ProverAsm.Model.KeccakGkr.Clmul.Words

/-!
# `clmul::Vector` on `ymm` registers

The pinned tier (`x86v3clmul`: AVX2 with `vpclmulqdq`, no AVX-512) takes `clmul::V = __m256i`
(`clmul.rs:94`): a register of two 128-bit lanes, four `u64` words. `Ymm` is such a register as
its four words, lowest first, so that 128-bit lane `b` holds words `2b` and `2b + 1`. Each method of
`Vector for __m256i` is a function on `Ymm`: `xor`, `clmul` (`vpclmulqdq`, lane by lane), `high`
(`vpsrldq` by 8), `unpacklo` (`vpunpcklqdq`), `sum` (the lanes' XOR as a `u128`), `load`, `splat`
and `zero`.

The kernels use `clmul` only at `IMM = 0x00` and `0x11`, the even and the odd words' products
(`clmul_00`, `clmul_11`), and they always add the two (`sum_clmul_pair`): the sum of the four
words' products.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field

@[expose] public section

/-- A `ymm` register as its four `u64` words, lowest first. -/
abbrev Ymm := Fin 4 → BitVec 64

namespace Ymm

/-- The register whose 128-bit lanes are `p` and `q`. -/
def ofLanes (p q : BitVec 128) : Ymm := ![lo p, hi p, lo q, hi q]

/-- `Vector::zero`: `vpxor` of a register with itself. -/
def zero : Ymm := fun _ ↦ 0#64

/-- `Vector::splat`: `vpbroadcastq`. -/
def splat (x : BitVec 64) : Ymm := fun _ ↦ x

/-- `Vector::load` (`vmovdqu`): four words from `p` on. -/
def load (mem : ℕ → BitVec 64) (p : ℕ) : Ymm := fun i ↦ mem (p + i)

/-- `Vector::load_packs` (`vpmovzxdq`): four `u32` packs from `p` on, each widened to a word. -/
def loadPacks (mem : ℕ → BitVec 32) (p : ℕ) : Ymm := fun i ↦ (mem (p + i)).setWidth 64

/-- `Vector::xor`: `vpxor`. -/
def xor (a b : Ymm) : Ymm := fun i ↦ a i ^^^ b i

/-- `Vector::clmul::<IMM>`: `vpclmulqdq`. In each 128-bit lane, the product of `a`'s word that
bit 0 of `imm` picks and `b`'s word that bit 4 picks. -/
def clmul (imm : ℕ) (a b : Ymm) : Ymm :=
  let i : Fin 4 := if imm.testBit 0 then 1 else 0
  let j : Fin 4 := if imm.testBit 4 then 1 else 0
  ofLanes (BitVec.clmul (a i) (b j)) (BitVec.clmul (a (2 + i)) (b (2 + j)))

/-- `Vector::high`: `vpsrldq` by 8 bytes, each lane's high word moved to its low one. -/
def high (a : Ymm) : Ymm := ![a 1, 0#64, a 3, 0#64]

/-- `Vector::unpacklo`: `vpunpcklqdq`, in each lane the low word of `a`, then that of `b`. -/
def unpacklo (a b : Ymm) : Ymm := ![a 0, b 0, a 2, b 2]

/-- `Vector::sum`: the two 128-bit lanes' XOR. -/
def sum (a : Ymm) : BitVec 128 := (a 1 ++ a 0) ^^^ (a 3 ++ a 2)

theorem clmul_00 (a b : Ymm) :
    clmul 0x00 a b = ofLanes (BitVec.clmul (a 0) (b 0)) (BitVec.clmul (a 2) (b 2)) := rfl

theorem clmul_11 (a b : Ymm) :
    clmul 0x11 a b = ofLanes (BitVec.clmul (a 1) (b 1)) (BitVec.clmul (a 3) (b 3)) := rfl

@[simp] theorem xor_apply (a b : Ymm) (i : Fin 4) : xor a b i = a i ^^^ b i := rfl

@[simp] theorem zero_apply (i : Fin 4) : zero i = 0#64 := rfl

theorem sum_ofLanes (p q : BitVec 128) : sum (ofLanes p q) = p ^^^ q := by
  simp [sum, ofLanes, hi_append_lo]

theorem sum_xor (a b : Ymm) : sum (xor a b) = sum a ^^^ sum b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [sum, xor_apply, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  split_ifs <;> simp only [Bool.xor_assoc, Bool.xor_left_comm]

theorem sum_zero : sum zero = 0#128 := by simp [sum]

/-- **The even and the odd words' products, added and summed: the four words' products.** -/
theorem toPoly_sum_clmul_pair (a b : Ymm) :
    toPoly (sum (xor (clmul 0x00 a b) (clmul 0x11 a b))) =
      ∑ s : Fin 4, toPoly (a s) * toPoly (b s) := by
  rw [sum_xor, clmul_00, clmul_11, sum_ofLanes, sum_ofLanes, toPoly_xor', toPoly_xor', toPoly_xor',
    toPoly_clmul, toPoly_clmul, toPoly_clmul, toPoly_clmul, Fin.sum_univ_four]
  ring

end Ymm

end

end ProverAsm.Model.KeccakGkr.Clmul
