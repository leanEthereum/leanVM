module

public import X86.Pilot.StackOpenBasis281a
public import X86.Pilot.Program
public import X86.Code.F.Stack_open_open

/-!
# `stack_open::open`'s basis in the program

The basis' steps proved so far at `Stack_open_open`'s address: `stackOpenB281a` (`lambda`, `sample` by its contract).
-/

namespace X86.Pilot

@[expose] public section

/-- `lambda` (cut 281 to 283) in the program. -/
theorem stackOpenB281a [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat}
    (hK : 368 ≤ K) : StackOpenBasis.B281a C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b281a (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h))

end

end X86.Pilot
