module

public import X86.Pilot.Program
public import X86.Pilot.SweepDlogProgram
public import X86.Pilot.SweepXProgram
public import X86.Pilot.LogBelow
public import X86.Code.F.Log_below

/-!
# Sweep LB in the program

`GPow::log_below` (`Log_below`) by `LogBelow.spec`: `WordMap::get` (`wordMapGet`), `GPow::dlog`
(`SweepDlogProgram.dlog`) and `GPow::note` (`gpowNote`) discharged, libc's allocator as `Alloc.Libc`.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::hints::GPow::log_below`: its contract at its address in the program. -/
theorem gpowLogBelow [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Log_below.offset) LogBelow.Pre LogBelow.Post :=
  LogBelow.spec (X86.Code.F.Log_below.placed h)
    (Spec.at_entry (X86.Code.F.Get.placed h) X86.Code.F.Get.entry_at (wordMapGet h))
    (Spec.at_entry (X86.Code.F.Dlog.placed h) X86.Code.F.Dlog.entry_at (SweepDlogProgram.dlog h hlibc))
    (Spec.at_entry (X86.Code.F.Note.placed h) X86.Code.F.Note.entry_at (gpowNote h hlibc))

end

end X86.Pilot
