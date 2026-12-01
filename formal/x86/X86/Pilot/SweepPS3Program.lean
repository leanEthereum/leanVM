module

public import X86.Pilot.Program
public import X86.Pilot.RdStr
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.String_078c388f
public import X86.Code.F.Grow_amortized_85c4b444
public import X86.Code.Placed

/-!
# Sweep PS3 in the program

`isa::bytes::Reader::string` (`String`) by `RdStr.spec`, `grow_amortized` (`Grow_amortized_2`) discharged from libc's
allocator succeeding, `free` libc's.
-/

namespace X86.Pilot

@[expose] public section

/-- `isa::bytes::Reader::string`: its contract at its address in the program, `grow_amortized`'s discharged, libc's
allocator succeeding. -/
theorem readerString [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.String_078c388f.offset) RdStr.Pre RdStr.Post :=
  RdStr.spec (X86.Code.F.String_078c388f.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc)) hlibc.free

end

end X86.Pilot
