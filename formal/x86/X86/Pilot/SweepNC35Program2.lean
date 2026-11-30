module

public import X86.Pilot.SweepNC35Program
public import X86.Pilot.NC35TurnPatT9
public import X86.Pilot.NC35TurnRingT

/-!
# `Terms::project`'s pool task in the program, with no hypothesis left
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `Terms::project` (`New_call_35`): its contract at its address in the program, the patterns
and rings turns discharged. -/
theorem newCall35' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_35.offset) (fun m => NC35Model.Pre m ∧ NC35Body.BP m)
      (DispatchAllocProject.PostR NC35Body.V35) :=
  newCall35 h hlibc
    (NC35TurnPatT.patTurnOk (X86.Code.F.New_call_35.placed h)
      (Spec.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
        (mulBaseUnreducedS h)))
    (NC35TurnRingT.ringTurnOk (X86.Code.F.New_call_35.placed h) (memset h) (memcpy h))

end

end X86.Pilot
