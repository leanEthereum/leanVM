module

public import ProverAsm.Layout.TableFill.Set.Steps
public import ProverAsm.Layout.TableFill.FillDisp

/-!
# `SetTable::fill`: the facts at `__tls_get_addr`'s return the dispatch kit asks

`tasks_eval`: the tasks' count `tasksS` computes is `⌈height / 32⌉`.
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverX64V3Clmul.Witness.TableFill (code)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The tasks' count** of a height `h`: `⌈h / 32⌉`. -/
theorem tasks_eval {env : Env} {h : Nat} (hh : h < 2 ^ 64) (hv : env.vars 60 = BitVec.ofNat 64 h) :
    tasksS.eval env = BitVec.ofNat 64 ((h + runRows - 1) / runRows) := by
  have hs : (Sym.bin .shr .W64 (.var 60) (.lit 5)).eval env = BitVec.ofNat 64 (h / 2 ^ 5) := by
    show BinOp.apply .shr .W64 (env.vars 60) (BitVec.ofNat 64 5) = _
    rw [hv, ProverX64V3Clmul.Trace.shr_apply hh 5 (by decide)]
  have hm : (Sym.bin .and .W32 (.un .trunc .W32 (.var 60)) (.lit 31)).eval env = BitVec.ofNat 64 (h % 32) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 60)) (BitVec.ofNat 64 31) = _
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
      Width.bits]
    rw [show (31 % 2 ^ 64 % 2 ^ 32 : Nat) = 2 ^ 5 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hc : (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 60)) (.lit 31)) (.lit 1)).eval env =
      decide (h % 32 < 1) := by
    show CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) = _
    rw [hm, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
  have e : tasksS.eval env = BinOp.apply .sub .W64 (BinOp.apply .sub .W64
      ((Sym.bin .shr .W64 (.var 60) (.lit 5)).eval env) (BitVec.ofNat 64 18446744073709551615))
      (if (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 60)) (.lit 31)) (.lit 1)).eval env
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := rfl
  rw [e, hs, hc]
  apply BitVec.eq_of_toNat_eq
  have hq : h / 2 ^ 5 < 2 ^ 59 := by omega
  by_cases h0 : h % 32 < 1
  · simp only [h0, decide_true, ↓reduceIte, BinOp.apply, ext, low, BitVec.toNat_setWidth,
      BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, runRows]
    omega
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, ext, low,
      BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, runRows]
    omega

end

end

end ProverAsm.Layout.TableFill.Set
