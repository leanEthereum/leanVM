module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Cuts
public import ProverAsm.Bus.X64.Coarsen.Facts

/-!
# `driftsort_main`: the scratch's size

The code sizes `drift::sort`'s scratch from `len` (the entry's RSI, ghost 4): `rS`, the words it
needs, `max(min(len, 1000000), len - len / 2)` (`rN`), and `kS`, the words it allocates above 512,
`max(rS, 48)`. `rS_eval`, `kS_eval`: their values, `len` below `2^61`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Coarsen (sub64 shr1 ult64 eq64)

@[expose] public section

/-- `min(len, 1000000)`. -/
def minS : Sym := .ite (.cmp .ult .W64 (.var 4) (.lit 1000000)) (.var 4) (.lit 1000000)

/-- `len - len / 2`. -/
def halfS : Sym := .bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))

/-- The scratch's words: `max(min(len, 1000000), len - len / 2)`. -/
def rS : Sym := .ite (.or (.cmp .ult .W64 minS halfS) (.cmp .eq .W64 minS halfS)) halfS minS

/-- The words allocated: `max(rS, 48)`. -/
def kS : Sym := .ite (.not (.cmp .ult .W64 rS (.lit 49))) rS (.lit 48)

/-- The scratch's bytes are at most `2^63 - 8` and do not overflow: the code's test before `malloc`. -/
def fitS : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8
    (.bin .merge .W8 (.bin .shr .W64 halfS (.lit 61))
      (.ite (.cmp .eq .W64 (.bin .shr .W64 halfS (.lit 61)) (.lit 0)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 9223372036854775801)
      (.ite (.cmp .ult .W64 (.bin .mul .W64 kS (.lit 8)) (.lit 9223372036854775801)) (.lit 1) (.lit 0))))
    (.lit 0))

/-- The scratch's words, as a number. -/
def rN (n : Nat) : Nat := max (min n 1000000) (n - n / 2)

theorem rN_le (n : Nat) : rN n ≤ max n 1000000 := by unfold rN; omega

theorem rN_half (n : Nat) : n - n / 2 ≤ rN n := by unfold rN; omega

variable [Kraken.Labels]

theorem minS_eval (env : Env) : (minS.eval env).toNat = min (env.vars 4).toNat 1000000 := by
  have h1 : (BitVec.ofNat 64 1000000).toNat = 1000000 := by decide
  simp only [minS, Sym.eval, SBool.eval, ult64, h1]
  split
  · simp_all; omega
  · simp_all

theorem halfS_eval (env : Env) : (halfS.eval env).toNat = (env.vars 4).toNat - (env.vars 4).toNat / 2 := by
  simp only [halfS, Sym.eval, sub64]
  rw [show BitVec.ofNat 64 1 = 1#64 from rfl, shr1]
  have hs : (env.vars 4 >>> 1).toNat = (env.vars 4).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_one]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]

theorem rS_eval (env : Env) : (rS.eval env).toNat = rN (env.vars 4).toNat := by
  have hm := minS_eval env
  have hh := halfS_eval env
  simp only [rS, Sym.eval, SBool.eval, ult64, eq64, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  unfold rN
  split <;> rename_i h
  · rcases h with h | h
    · omega
    · rw [h] at hm; omega
  · have : ¬ (minS.eval env = halfS.eval env) := fun e => h (.inr e)
    have h' : ¬ (minS.eval env).toNat < (halfS.eval env).toNat := fun e => h (.inl e)
    omega

theorem kS_eval (env : Env) : (kS.eval env).toNat = max (rN (env.vars 4).toNat) 48 := by
  have hr := rS_eval env
  have h49 : (BitVec.ofNat 64 49).toNat = 49 := by decide
  have h48 : (BitVec.ofNat 64 48).toNat = 48 := by decide
  simp only [kS, Sym.eval, SBool.eval, ult64, h49]
  split <;> simp_all <;> omega

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
