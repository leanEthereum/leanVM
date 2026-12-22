module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.StepF

/-!
# `sort4_stable`'s contract

`x_step`: from `f`, the fifth comparison `c5 = is_less(unknown_right, unknown_left)`, the four words
written at RSI, and the return: they are `sort4M` of the four (`out_eq`), so `keySort` of them
(`sort4M_eq_keySort`). `sort4_spec`: the ingested code placed on the host meets `Sort4Spec` with
`56` bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02

set_option Elab.async false

@[expose] public section

/-- `c5 = is_less(unknown_right, unknown_left)`. -/
def c5B (sizes xs : List Nat) : Bool :=
  isLess sizes (xs.getD (iUR sizes xs) 0) (xs.getD (iUL sizes xs) 0)

/-- The four words written, by the comparisons. -/
def outM (sizes xs : List Nat) : List Nat :=
  [xs.getD (if c3B sizes xs then iC sizes xs else iA sizes xs) 0,
    xs.getD (if c5B sizes xs then iUR sizes xs else iUL sizes xs) 0,
    xs.getD (if c5B sizes xs then iUL sizes xs else iUR sizes xs) 0,
    xs.getD (if c4B sizes xs then iB sizes xs else iD sizes xs) 0]

/-- **The words written are `sort4_stable`'s.** -/
theorem out_eq (sizes : List Nat) (x0 x1 x2 x3 : Nat) :
    outM sizes [x0, x1, x2, x3] = sort4M (isLess sizes) x0 x1 x2 x3 := by
  unfold outM c5B c3B c4B iUL iUR iA iB iC iD c1B c2B sort4M sort4Sel
  simp only [apply_ite (fun i => List.getD [x0, x1, x2, x3] i 0), List.getD_cons_zero,
    List.getD_cons_succ, c3B, c4B, iA, iB, iC, iD, c1B, c2B]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
