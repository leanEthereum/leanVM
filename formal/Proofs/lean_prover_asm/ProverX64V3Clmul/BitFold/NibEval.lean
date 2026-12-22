module

public import ProverX64V3Clmul.BitFold.NibGen
public import Elf.X64.Sym.Smart
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The values of `BitFold::new`'s nibble bytes

The low byte of RDI after the four tests of byte `i` (`nibRdi`) is the `xor` of the low bytes of the
terms `termSym (t0 + t)` over the set bits `t < 4` of `i` (`lo_nibRdi`); a term is limb `o / 8` of the
weight shifted right by `8 (o % 8)` (`eval_termSym`), and a lane assembled from the stored bytes holds
them little-endian (`byte_laneSym`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The low byte of a 64-bit value. -/
abbrev lo (x : BitVec 64) : BitVec 8 := x.setWidth 8

theorem lo_merge8 (x y : BitVec 64) : lo (BinOp.apply .merge .W8 x y) = lo y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply, low, Width.bits, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := x.drop 8) (y := y.setWidth 8) (i := i)
  simp only [hi, ite_true, BitVec.getLsbD_setWidth, decide_true, Bool.true_and] at h
  simp only [show i < 64 by omega, decide_true, Bool.true_and]
  exact h

theorem lo_xor8 (x y : BitVec 64) : lo (BinOp.apply .xor .W8 x y) = lo x ^^^ lo y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BinOp.apply, low, ext, Width.bits, hi, show i < 64 by omega]

theorem lo_trunc (w : Width) (hw : w ≠ .W16 → True) (x : BitVec 64) : lo (ext w (low w x)) = lo x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases w <;> simp [low, ext, Width.bits, hi, show i < 64 by omega]

theorem lo_lit0 : lo (BitVec.ofNat 64 0) = 0 := rfl

section
variable [Kraken.Labels] {env : Env}

/-- The four tests' `xor`, in the model's order: bit `t` of `i` adds the low byte of `f t`. -/
def xor4 (f : Nat → BitVec 8) (i : Nat) : BitVec 8 :=
  let a0 : BitVec 8 := if i.testBit 0 then 0 ^^^ f 0 else 0
  let a1 := if i.testBit 1 then a0 ^^^ f 1 else a0
  let a2 := if i.testBit 2 then a1 ^^^ f 2 else a1
  if i.testBit 3 then a2 ^^^ f 3 else a2

set_option linter.unusedSimpArgs false in
/-- **The low byte of RDI after byte `i`'s tests**: the `xor` of the terms of its set bits. -/
theorem lo_nibRdi (t0 i : Nat) :
    lo ((nibRdi t0 i).eval env) = xor4 (fun t ↦ lo ((termSym (t0 + t)).eval env)) i := by
  have e0 := lo_trunc .W32 (fun _ ↦ trivial) ((termSym t0).eval env)
  unfold nibRdi nibStep0 xor4
  cases h0 : i.testBit 0 <;> cases h1 : i.testBit 1 <;> cases h2 : i.testBit 2 <;>
    cases h3 : i.testBit 3 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, eval_mkBin, eval_truncTo, lo_merge8,
      lo_xor8, e0, lo_trunc .W32 (fun _ ↦ trivial), Sym.eval, lo_lit0, BitVec.zero_xor,
      BitVec.xor_zero, Nat.add_zero] <;>
    ac_rfl

/-- **A term**: limb `o / 8` of weight `t` shifted right by `8 (o % 8)`, for `o < 24`. -/
theorem eval_termSym {o : Nat} (ho : o < 24) (h30 : env.vars 30 = BitVec.ofNat 64 o) (t : Nat) :
    (termSym t).eval env = env.load 5 (24 * t + 8 * (o / 8)) 8 >>> (8 * (o % 8)) := by
  have hk : ((BitVec.ofNat 64 o) >>> 3).toNat = o / 8 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
  have hw : (wordSym t).eval env = env.load 5 (24 * t + 8 * (o / 8)) 8 := by
    unfold wordSym limbIdx
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h30]
    have hs : ∀ j, j < 2 ^ 64 → (BitVec.ofNat 64 o >>> (shiftCount .W64 (BitVec.ofNat 64 3)) ==
        BitVec.ofNat 64 j) = decide (o / 8 = j) := fun j hj => by
      rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
      by_cases e : o / 8 = j
      · subst e; simp only [decide_true, beq_iff_eq]
        apply BitVec.eq_of_toNat_eq; rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
      · simp only [e, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h; apply e; have := congrArg BitVec.toNat h
        rwa [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at this
    show (if (BinOp.apply .shr .W64 (BitVec.ofNat 64 o) (BitVec.ofNat 64 3) ==
      BitVec.ofNat 64 0) = true then _ else _) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ushiftRight_eq]
    rw [hs 0 (by decide), hs 1 (by decide)]
    rcases (show o / 8 = 0 ∨ o / 8 = 1 ∨ o / 8 = 2 by omega) with e | e | e <;> simp [e]
  have hsh : shiftCount .W64 (shiftSym.eval env) = 8 * (o % 8) := by
    unfold shiftSym
    simp only [eval_mkBin, eval_truncTo, Sym.eval, BinOp.apply, h30, shiftCount, shiftMask,
      toNat_low, toNat_ext, BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits,
      low_W64, ext_W64]
    interval_cases o <;> rfl
  unfold termSym
  rw [eval_mkBin]
  show ext .W64 ((low .W64 ((wordSym t).eval env)).ushiftRight (shiftCount .W64 (shiftSym.eval env))) = _
  rw [low_W64, ext_W64, hw, hsh]
  rfl

end

/-! ## Lanes -/

section
variable [Kraken.Labels] {env : Env}

/-- `n` bytes `f i, f (i + 1), ...`, little-endian. -/
def asmVal (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => f i + asmVal f (i + 1) n * 256

omit [Kraken.Labels] in
theorem asmVal_lt {f : Nat → Nat} (hf : ∀ j, f j < 256) : ∀ n i, asmVal f i n < 256 ^ n
  | 0, _ => by simp [asmVal]
  | n + 1, i => by
    have := asmVal_lt hf n (i + 1)
    have := hf i
    rw [asmVal, pow_succ]
    nlinarith

omit [Kraken.Labels] in
/-- Byte `k < n` of `asmVal f i n` is `f (i + k)`. -/
theorem asmVal_byte {f : Nat → Nat} (hf : ∀ j, f j < 256) :
    ∀ n i k, k < n → asmVal f i n / 256 ^ k % 256 = f (i + k)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, 0, _ => by
    have := hf i
    simp only [asmVal, pow_zero, Nat.div_one, Nat.add_zero]
    omega
  | n + 1, i, k + 1, h => by
    have ih := asmVal_byte hf n (i + 1) k (by omega)
    have := hf i
    rw [asmVal, pow_succ', ← Nat.div_div_eq_div_mul,
      show (f i + asmVal f (i + 1) n * 256) / 256 = asmVal f (i + 1) n by omega, ih]
    congr 1
    omega

theorem toNat_nibAsm (t0 : Nat) : ∀ (n i : Nat), n ≤ 8 →
    ((nibAsm t0 i n).eval env).toNat = asmVal (fun j ↦ (lo ((nibByte t0 j).eval env)).toNat) i n
  | 0, _, _ => by simp [nibAsm, asmVal, Sym.eval]
  | n + 1, i, hn => by
    have ih := toNat_nibAsm t0 n (i + 1) (by omega)
    have hf : ∀ j, (lo ((nibByte t0 j).eval env)).toNat < 256 := fun j => (lo _).isLt
    have hl := asmVal_lt hf n (i + 1)
    have h256 : 256 ^ n * 256 ≤ 2 ^ 64 := by
      calc 256 ^ n * 256 ≤ 256 ^ 7 * 256 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ 64 := by norm_num
    have hRb : asmVal (fun j ↦ (lo ((nibByte t0 j).eval env)).toNat) (i + 1) n * 256 < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl (by decide)) h256
    have hb : (bytesOf ((nibByte t0 i).eval env) 0 1).toNat = (lo ((nibByte t0 i).eval env)).toNat := by
      simp only [bytesOf, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mul_zero, pow_zero,
        Nat.div_one]
      omega
    have e8 : (low .W8 ((Sym.lit 8).eval env)).toNat &&& 63 = 8 := by
      simp only [Sym.eval, toNat_low, BitVec.toNat_ofNat, Width.bits]
      decide
    have hbi := hf i
    simp only [nibAsm, eval_mkBin, eval_mkBytes, BinOp.apply, low_W64, ext_W64, shiftCount,
      shiftMask, BitVec.toNat_add, BitVec.toNat_shiftLeft, hb, ih, e8, asmVal, Nat.shiftLeft_eq]
    omega

end

end

end ProverX64V3Clmul.BitFold
