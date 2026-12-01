module

public import X86.Pilot.LeafBalanceDropDefs

/-!
# `prove_balance`: the drop's pieces between walks

`stackKeep`: `Body` and `DM` through a walk writing the frame away from what `DM` reads (`limD`). `eNext`, `eBdry`:
the next tree's head, the boundary's cut (the claims' empty vector written). `freeAfter`: tree `t`'s levels' block
freed, `DM` at tree `t + 1`.
-/

namespace X86.Pilot.LeafBalanceDrop

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceFree
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt)

@[expose] public section

/-- The frame offsets (from `b0`) `DM` reads. -/
def avoidD : List (Nat × Nat) := [(48, 104), (1760, 1832), (2112, 2376)]

/-- A walk's writes missing the fixed words and what `DM` reads. -/
def limD (lim : List (Nat × Nat × Nat)) : Bool :=
  limFix lim && lim.all fun p => avoidD.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem limD_fix {lim : List (Nat × Nat × Nat)} (h : limD lim = true) : limFix lim = true := by
  simp only [limD, Bool.and_eq_true] at h; exact h.1

end

end

end X86.Pilot.LeafBalanceDrop
