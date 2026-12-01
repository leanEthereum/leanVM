module

public import X86.Pilot.Program
public import X86.Pilot.NC7Round7
public import X86.Pilot.NC7Round2
public import X86.Pilot.NC7RoundV
public import X86.Pilot.NC7Walks
public import X86.Sym
public import X86.Pilot.Memcpy
public import X86.Code.F.New_call_d2ffa4e2
public import X86.Code.F.Kernels_along_0a7fbf93
public import X86.Code.F.Witness_transpose64_595313c2

/-!
# The Keccak permutation's pool task in the program

`New_call_7` (`stable_keccak_gkr::witness::run_block`'s task) by `NC7Round1.specR`: its rounds' two halves
(`NC7Round6.roundA`, `NC7RoundB4.roundB`), `memset`, `memcpy`, `kernels::along` and `witness::transpose64`
discharged, libc's allocator taken from `Alloc.Libc`.
-/

namespace X86.Pilot

@[expose] public section

/-- `kernels::along`'s contract at its label in the program. -/
theorem alongSpecAt [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Labels.label NC7Round7.alongL) Along.Pre Along.Post :=
  Spec.at_entry (X86.Code.F.Kernels_along_0a7fbf93.placed h) X86.Code.F.Kernels_along_0a7fbf93.entry_at
    (Along.spec (X86.Code.F.Kernels_along_0a7fbf93.placed h))

/-- `witness::transpose64`'s contract at its label in the program. -/
theorem transpose64At [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Labels.label NC7Steps11.trL) Transpose64.Pre Transpose64.Post :=
  Spec.at_entry (X86.Code.F.Witness_transpose64_595313c2.placed h) X86.Code.F.Witness_transpose64_595313c2.entry_at
    (Transpose64.spec (X86.Code.F.Witness_transpose64_595313c2.placed h))

end

end X86.Pilot
