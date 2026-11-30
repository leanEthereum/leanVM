module

public import X86.Pilot.Program
public import X86.Pilot.NC7RoundB4
public import X86.Pilot.NC7Round6
public import X86.Code.F.New_call_7
public import X86.Code.F.Kernels_along
public import X86.Code.F.Witness_transpose64

/-!
# The Keccak permutation's pool task in the program

`New_call_7` (`stable_keccak_gkr::witness::run_block`'s task) by `NC7Round1.specR`: its rounds' two halves
(`NC7Round6.roundA`, `NC7RoundB4.roundB`), `memset`, `memcpy`, `kernels::along` and `witness::transpose64`
discharged, libc's allocator taken from `Alloc.Libc`.
-/

namespace X86.Pilot

@[expose] public section

/-- `kernels::along`'s contract at its label in the program. -/
theorem alongSpecAt [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Labels.label NC7Round7.alongL) Along.Pre Along.Post :=
  Spec.at_entry (X86.Code.F.Kernels_along.placed h) X86.Code.F.Kernels_along.entry_at
    (Along.spec (X86.Code.F.Kernels_along.placed h))

/-- `witness::transpose64`'s contract at its label in the program. -/
theorem transpose64At [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Labels.label NC7Steps11.trL) Transpose64.Pre Transpose64.Post :=
  Spec.at_entry (X86.Code.F.Witness_transpose64.placed h) X86.Code.F.Witness_transpose64.entry_at
    (Transpose64.spec (X86.Code.F.Witness_transpose64.placed h))

/-- The pool task of `stable_keccak_gkr::witness::run_block` (each block's 24 rounds of Keccak-f over its states):
its contract at its address in the program, the callees' contracts discharged, libc's allocator succeeding. -/
theorem newCall7 [AllocModel] [XHost] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_7.offset) NC7Round1.PreR NC7Inv1.Post :=
  NC7Round1.specR (X86.Code.F.New_call_7.placed h) hlibc.callocOk hlibc.free (transpose64At h)
    (fun _ hm => NC7Round6.roundA (X86.Code.F.New_call_7.placed h) (memset h) hm)
    (NC7RoundB4.roundB (X86.Code.F.New_call_7.placed h) (memcpy h) (alongSpecAt h) (transpose64At h))

end

end X86.Pilot
