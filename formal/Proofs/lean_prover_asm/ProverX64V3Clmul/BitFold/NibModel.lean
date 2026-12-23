module

public import ProverX64V3Clmul.BitFold.NibEval
public import ProverAsm.Mle.BitFold
import Mathlib.Tactic.IntervalCases

/-!
# `BitFold::new`'s nibble bytes are the model's

With the output byte `o < 24` in ghost 30 and the chunk's weights `w t` in region 5 (limb `k` of weight
`t` at `24 t + 8 k`), the byte the walk stores for byte `i` of table `h` is the model's
`nibbleEntry w o h i` (`nibByte_model`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle LeanVM.Parameters

public section

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem toNat_lo_shift (x : BitVec 64) (s : Nat) : (lo (x >>> s)).toNat = x.toNat >>> s % 256 := by
  simp [lo, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

/-- **A term's low byte is byte `o` of the weight.** -/
theorem term_byteOf {w : Nat → E} {o : Nat} (ho : o < 24) (h30 : env.vars 30 = BitVec.ofNat 64 o)
    {t : Nat} (hld : ∀ k < 3, env.load 5 (24 * t + 8 * k) 8 = (limbOf (w t) k).lane.toBitVec) :
    UInt8.ofBitVec (lo ((termSym t).eval env)) = ProverAsm.Mle.byteOf (w t) o := by
  rw [eval_termSym ho h30, hld _ (by omega)]
  apply UInt8.toNat_inj.mp
  have hs : (UInt64.ofNat (8 * (o % 8))).toNat % 64 = 8 * (o % 8) := by
    rw [UInt64.toNat_ofNat']
    omega
  rw [UInt8.toNat_ofBitVec, toNat_lo_shift, ProverAsm.Mle.byteOf, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, hs]
  rfl

/-- **The stored byte is the model's nibble entry.** -/
theorem nibByte_model {w : Nat → E} {o h i : Nat} (ho : o < 24) (hh : h < 2)
    (h30 : env.vars 30 = BitVec.ofNat 64 o)
    (hld : ∀ t < 8, ∀ k < 3, env.load 5 (24 * t + 8 * k) 8 = (limbOf (w t) k).lane.toBitVec) :
    UInt8.ofBitVec (lo ((nibByte (4 * h) i).eval env)) = nibbleEntry w o h i := by
  have ht : ∀ t < 4, UInt8.ofBitVec (lo ((termSym (4 * h + t)).eval env)) =
      ProverAsm.Mle.byteOf (w (4 * h + t)) o := fun t htl =>
    term_byteOf ho h30 (hld _ (by omega))
  have e : ∀ t, t < 4 → ((i % 16) >>> t &&& 1 = 1 ↔ i.testBit t = true) := fun t h => by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_iff]
    interval_cases t <;> omega
  rw [nibByte, eval_truncTo, lo_trunc .W8 (fun _ ↦ trivial), lo_nibRdi]
  unfold xor4 nibbleEntry
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
    List.foldl_append]
  rw [← ht 0 (by decide), ← ht 1 (by decide), ← ht 2 (by decide), ← ht 3 (by decide)]
  simp only [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), Nat.add_zero]
  cases i.testBit 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;> cases i.testBit 3 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl

end

end ProverX64V3Clmul.BitFold
