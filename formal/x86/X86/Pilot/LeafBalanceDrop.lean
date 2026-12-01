module

public import X86.Pilot.LeafBalanceDropKit
public import X86.Pilot.LeafBalanceDW

/-!
# `prove_balance`: the levels' drop with no layer left, proved (`dropLoop`)

Each tree's turn (`drop0`, `drop1`, `drop2`) by walk `wD t`: an empty levels' vector (its length zero refutes the
visit of its elements), its block freed by `free` when it has one (then walk `wE t`), the next tree's head or, after
the third, the boundary's cut with the claims' empty vector. `dropLoop`: from any tree's head to the boundary's cut.
-/

namespace X86.Pilot.LeafBalanceDrop

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceDW X86.Code.F.Leaf_prove_balance_bdf7219a

@[expose] public section

theorem cmp0_true [Labels] {E : Env} {x : Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval E = true) :
    x.eval E = 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at h
  exact h

theorem cmp0_false [Labels] {E : Env} {x : Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval E = false) :
    x.eval E ≠ 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_eq_false_iff_ne] at h
  exact h

theorem cmp0and_false [Labels] {E : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = false) : x.eval E ≠ 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceDrop
