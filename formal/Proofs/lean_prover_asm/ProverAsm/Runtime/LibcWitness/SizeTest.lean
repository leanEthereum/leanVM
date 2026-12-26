module

public import ProverAsm.Runtime.LibcWitness.AllocBlocks
public import ProverAsm.Runtime.LibcWitness.Memmove

/-! # `malloc`'s size test

`size_bv`: the 64-bit comparison of block `mb1`, on numbers. -/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem

public section

theorem size_bv (x : BitVec 64) : (x + 18446744073709551599#64).toNat < 8 ↔ 17 ≤ x.toNat ∧ x.toNat ≤ 24 := by
  have := x.isLt
  rw [BitVec.toNat_add, show (18446744073709551599#64).toNat = 18446744073709551599 from rfl,
    show 2 ^ 64 = 18446744073709551616 from rfl]
  omega

theorem below216 (v : Nat) : BitVec.ofNat 64 v = BitVec.ofNat 64 (v + 216) + BitVec.ofInt 64 (-216) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 216 + BitVec.ofInt 64 (-216) = 0#64 by decide, BitVec.add_zero]

theorem below328 (v : Nat) : BitVec.ofNat 64 v = BitVec.ofNat 64 (v + 328) + BitVec.ofInt 64 (-328) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 328 + BitVec.ofInt 64 (-328) = 0#64 by decide, BitVec.add_zero]

/-- **The size test**: block `mb1` branches to `ma0` unless the size in RDI is 17 to 24. -/
theorem size_cond [Kraken.Labels] (env : Env) {x : BitVec 64} (hx : env.regs .rdi = x) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rdi) (.lit 18446744073709551599)) (.lit 8)).not.eval env =
      decide (¬ (17 ≤ x.toNat ∧ x.toNat ≤ 24)) := by
  have e : (Sym.bin .add .W64 (.reg .rdi) (.lit 18446744073709551599)).eval env = x + 18446744073709551599#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  have e8 : (Sym.lit 8).eval env = 8#64 := rfl
  have h : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rdi) (.lit 18446744073709551599)) (.lit 8)).eval env =
      decide (17 ≤ x.toNat ∧ x.toNat ≤ 24) := by
    unfold SBool.eval
    rw [e, e8]
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_decide]
    exact size_bv x
  rw [decide_not, ← h]
  rfl

end

end ProverAsm.Runtime.LibcWitness
