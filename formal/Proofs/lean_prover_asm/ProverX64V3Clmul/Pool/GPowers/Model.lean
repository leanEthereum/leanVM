module

public import Elf.X64.Sym

/-!
# `g_powers`'s words, and what the trampoline's arithmetic computes

`mulByG x`: `x` times the generator `g` in `GF(2^64)` as `primitives::field::gf2_64`'s `mul_by_g`
writes it, a shift left by one and, when the top bit was set, an XOR with `27` (the reduction
polynomial's low terms). `gWord k`: `g^k`'s word, `mulByG` applied `k` times to `1`.

The trampoline computes `mul_by_g` as `(x + x) ^ (sar(x, 63) & 27)` (`eval_stepS`), and in its
unrolled loop with the mask of an earlier word, whose top bit is the same (`msb_mulByG`). Its
task count is `⌈n / w⌉` from the quotient and the remainder (`ceilQ`), its chunk the slots from
`w t`, at most `w` of them.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `mul_by_g`: a shift left by one, then an XOR with `27` when the top bit was set. -/
def mulByG (x : BitVec 64) : BitVec 64 := (x <<< 1) ^^^ (if x.msb then 27#64 else 0#64)

/-- `g^k`'s word: `mulByG` applied `k` times to `1`. -/
def gWord : Nat → BitVec 64
  | 0 => 1
  | k + 1 => mulByG (gWord k)

/-- `x` stepped `i` times by `mulByG`. -/
def gIter (x : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | i + 1 => mulByG (gIter x i)

/-- The mask `sar(x, 63) & 27` at width 32: `27` if the top bit is set. -/
def maskS (x : Sym) : Sym := .bin .and .W32 (.bin .sar .W64 x (.lit 63)) (.lit 27)

/-- One `mul_by_g` step as the loop writes it: `(x + x) ^ mask(x)`. -/
def stepS (x : Sym) : Sym := .bin .xor .W64 (maskS x) (.bin .add .W64 x x)

end

public section

theorem gWord_add (k i : Nat) : gWord (k + i) = gIter (gWord k) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, gWord, ih, gIter]

theorem gIter_succ' (x : BitVec 64) (i : Nat) : gIter x (i + 1) = gIter (mulByG x) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [gIter, ih, gIter]

theorem add_self_eq (x : BitVec 64) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem mask_apply (x : BitVec 64) :
    BinOp.apply .and .W32 (BinOp.apply .sar .W64 x (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27) =
      if x.msb then 27#64 else 0#64 := by
  have h63 : (63 &&& shiftMask Width.W64) = 63 := rfl
  simp only [BinOp.apply, low, ext, shiftCount]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hm : x.msb <;>
    simp [BitVec.getLsbD_sshiftRight, h63, hm] <;>
    by_cases h0 : i = 0 <;> simp_all
  · simpa [BitVec.msb_eq_getLsbD_last] using hm
  · intro _ h
    omega
  · simpa [BitVec.msb_eq_getLsbD_last] using hm
  · intro h
    refine ⟨Nat.lt_of_not_le fun hc ↦ ?_, Or.inl (by omega)⟩
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 27 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega)))] at h
    simp at h

/-- The top bit of `x <<< 1 ^^^ c` for `c` below `2 ^ 63` is that of `x <<< 1`. -/
theorem msb_xor_small (y c : BitVec 64) (hc : c.toNat < 2 ^ 63) : (y ^^^ c).msb = y.msb := by
  have h : c.msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    exact hc
  rw [BitVec.msb_xor, h, Bool.xor_false]

theorem msb_mulByG (x : BitVec 64) : (mulByG x).msb = (x <<< 1).msb :=
  msb_xor_small _ _ (by split <;> decide)

variable [Kraken.Labels] (env : Env)

theorem eval_maskS (x : Sym) : (maskS x).eval env = if (x.eval env).msb then 27#64 else 0#64 := by
  simp only [maskS, Sym.eval]
  exact mask_apply _

theorem eval_stepS (x : Sym) : (stepS x).eval env = mulByG (x.eval env) := by
  simp only [stepS, Sym.eval, eval_maskS, BinOp.apply, low_W64, ext_W64, add_self_eq, mulByG]
  exact BitVec.xor_comm _ _

end

end ProverX64V3Clmul.Pool.GPowers
