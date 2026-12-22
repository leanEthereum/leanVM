module

public import Elf.X64.Sym
public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public import ProverAsm.Model.KeccakGkr.Clmul.Skip

/-!
# `SkipBlock::get`'s sums and carry, run by the symbolic executor (x86-64)

`skip_sums`' reduction (`skip_clmul.rs:176`, inlined in `b130` and `b133` of the closure) reads
slot `i`'s sums `acc[i][k]`, `k < 4`, from `R15 + 128 i`, and adds each register's two 128-bit
lanes: the even words' `xor` is the low word of `Ymm.sum`, the odd words' the high word.
`b130`'s instructions `5` to `18` (`gsum`) leave them in R11, R10 (word offset `0`), R8, RBX
(`1`), RSI, R12 (`2`) and R9 (`3`, its high word dropped: `get` keeps four words). The carry is
then three `xor`s (`b130`'s `xorq %r10, %r8`, `xorq %rbx, %rsi`, `xorq %r12, %r9`):
`get_words` says that R11, R8 ⊕ R10, RSI ⊕ RBX, R9 ⊕ R12 are `SkipBlock.get`'s four words.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (slice)

@[expose] public section

/-- `R15 + R14`: the slot's sums, `R14` the slot times `128`. -/
def accIdxS : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .r14) (.lit 1))

/-- At `b130`'s sixth instruction: region 0 the slot's sums `acc[i]`, read-only. -/
def getS : SState := initRo [0] [128] [] [] [] [(accIdxS, 0, 0)]

end

set_option Elab.async false

sym_part gsum := exec (slice b130 5 14) getS

@[expose] public section

/-- The `xor` of words `h` and `h + 2` of the register at word offset `k`: the low (`h = 0`) or
high (`h = 1`) word of its lanes' sum. -/
def halfS (k h : Nat) : Sym :=
  .bin .xor .W64 (.load 0 (32 * k + 8 * h) 8) (.load 0 (32 * k + 8 * h + 16) 8)

end

public section

theorem gsum_out : gsum.exit = .fall ∧ gsum.out.mem = [] ∧
    gsum.out.reg .r11 = some (halfS 0 0) ∧ gsum.out.reg .r10 = some (halfS 0 1) ∧
    gsum.out.reg .r8 = some (halfS 1 0) ∧ gsum.out.reg .rbx = some (halfS 1 1) ∧
    gsum.out.reg .rsi = some (halfS 2 0) ∧ gsum.out.reg .r12 = some (halfS 2 1) ∧
    gsum.out.reg .r9 = some (halfS 3 0) := by
  decide +kernel

open ProverAsm.Model.KeccakGkr.Clmul

theorem lo_sum (a : Ymm) : lo (Ymm.sum a) = a 0 ^^^ a 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ymm.sum, lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and, ite_true]

theorem hi_sum (a : Ymm) : hi (Ymm.sum a) = a 1 ^^^ a 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [Ymm.sum, hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_append, hi', decide_true, Bool.true_and, show ¬ (64 + i < 64) by omega,
    ite_false, Nat.add_sub_cancel_left]

/-- **`SkipBlock::get`'s words**: word `t` is the low word of the sum at word offset `t` and the
high word of the one below. -/
theorem get_words (sb : SkipBlock) (i : Nat) :
    sb.get i 0 = lo (Ymm.sum (sb.acc i 0)) ∧
    sb.get i 1 = lo (Ymm.sum (sb.acc i 1)) ^^^ hi (Ymm.sum (sb.acc i 0)) ∧
    sb.get i 2 = lo (Ymm.sum (sb.acc i 2)) ^^^ hi (Ymm.sum (sb.acc i 1)) ∧
    sb.get i 3 = lo (Ymm.sum (sb.acc i 3)) ^^^ hi (Ymm.sum (sb.acc i 2)) := by
  simp [SkipBlock.get, carry_eq]

/-- **The run's halves are the slot's sums' words**, for the slot's sums `acc` at region 0. -/
theorem halfS_eval [Kraken.Labels] {env : Env} {acc : Nat → Ymm}
    (hld : ∀ k < 4, ∀ j : Fin 4, env.load 0 (32 * k + 8 * j) 8 = acc k j) {k : Nat} (hk : k < 4) :
    (halfS k 0).eval env = lo (Ymm.sum (acc k)) ∧ (halfS k 1).eval env = hi (Ymm.sum (acc k)) := by
  have h0 := hld k hk 0
  have h1 := hld k hk 1
  have h2 := hld k hk 2
  have h3 : env.load 0 (32 * k + 8 * 3) 8 = acc k 3 := hld k hk 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, Nat.add_zero] at h0 h1 h2
  rw [lo_sum, hi_sum]
  constructor
  · simp only [halfS, Sym.eval, BinOp.apply, low_W64, ext_W64, Nat.mul_zero, Nat.add_zero, h0,
      show 32 * k + 16 = 32 * k + 8 * 2 by omega, h2]
  · simp only [halfS, Sym.eval, BinOp.apply, low_W64, ext_W64, Nat.mul_one, h1,
      show 32 * k + 8 + 16 = 32 * k + 8 * 3 by omega, h3]

/-- **`SkipBlock::get`, as the run computes it**: with slot `i`'s sums at region 0, R11,
R8 ⊕ R10, RSI ⊕ RBX and R9 ⊕ R12 after `gsum` (`gsum_out`) are `get`'s four words. -/
theorem get_eval [Kraken.Labels] {env : Env} (sb : SkipBlock) (i : Nat)
    (hld : ∀ k < 4, ∀ j : Fin 4, env.load 0 (32 * k + 8 * j) 8 = sb.acc i k j) :
    (halfS 0 0).eval env = sb.get i 0 ∧
    (halfS 1 0).eval env ^^^ (halfS 0 1).eval env = sb.get i 1 ∧
    (halfS 2 0).eval env ^^^ (halfS 1 1).eval env = sb.get i 2 ∧
    (halfS 3 0).eval env ^^^ (halfS 2 1).eval env = sb.get i 3 := by
  obtain ⟨g0, g1, g2, g3⟩ := get_words sb i
  obtain ⟨l0, h0⟩ := halfS_eval hld (k := 0) (by omega)
  obtain ⟨l1, h1⟩ := halfS_eval hld (k := 1) (by omega)
  obtain ⟨l2, h2⟩ := halfS_eval hld (k := 2) (by omega)
  obtain ⟨l3, -⟩ := halfS_eval hld (k := 3) (by omega)
  rw [g0, g1, g2, g3, l0, h0, l1, h1, l2, h2, l3]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end ProverX64V3Clmul.KeccakGkr.Skip
