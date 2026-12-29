module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Steps
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: the entry's arithmetic

The tests the entry's walk branches on (`ult_test`), a difference of words, and the dead call's arithmetic.
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_lt)
open ProverAsm.Bus.X64.LayoutTables.Extend (nS nS_eval gt_test eqv_test slotS slotS_eval)
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section
section
variable [Kraken.Labels] {env : Env}

/-- `cmpq $v, x` with `jb`: the branch is taken when `x` is below `v`. -/
theorem ult_test (x : Sym) (v : Nat) (hv : v < 2 ^ 64) {b : Bool}
    (h : (SBool.cmp .ult .W64 x (.lit v)).eval env = b) : b = true ↔ (x.eval env).toNat < v := by
  rw [← h]
  show CmpOp.apply .ult .W64 (x.eval env) (BitVec.ofNat 64 v) = true ↔ _
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, toNat_ofNat_lt hv]

end

/-- A difference of words, `a - b` for `b ≤ a`. -/
theorem ofNat_sub' {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, ofNat_add']
  exact BitVec.add_sub_cancel _ _

/-- The dead call's arithmetic: `n ≤ cap - len`. -/
theorem dead_call_arith {n cap len : Nat} (h : cap - len < n) (hr : len + n ≤ cap) : False := by
  omega

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
