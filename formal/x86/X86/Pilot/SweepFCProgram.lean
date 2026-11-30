module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.SweepFCSpec
public import X86.Code.F.Cpu_finish_claims
public import X86.Code.F.Cpu_push_claim
public import X86.Code.F.From_elem_2
public import X86.Code.Placed

/-!
# Sweep FC in the program

`cpu::push_claim` (`Cpu_push_claim`) by `SweepFC.specQ` (`PushClaim.spec` with the point's copy apart from the vector's
block); `cpu::finish_claims` (`Cpu_finish_claims`) by `SweepFC.spec`, `push_claim`'s, `from_elem`'s
(`FromElemF128.specLv`) and `free`'s contracts discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::push_claim` with the point's copy apart from the vector's block: its contract at its address in the program,
libc's allocator succeeding. -/
theorem cpuPushClaimQ [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Cpu_push_claim.offset) PushClaim.Pre SweepFC.PostQ :=
  SweepFC.specQ (X86.Code.F.Cpu_push_claim.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hlibc.mallocOk hlibc.posixMemalignOk))
    (memcpy h)
    (Spec.at_entry (X86.Code.F.Grow_one_15.placed h) X86.Code.F.Grow_one_15.entry_at
      (GrowNN.growOne_16 h hlibc))

/-- `stable_lean_vm_core::cpu::finish_claims`: its contract at its address in the program, libc's allocator
succeeding: `out` is the vector of the bus claims', the tables' columns' (but the KECCAK output lanes) and the two
public-input claims, each with its point's fresh copy. -/
theorem cpuFinishClaims [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Cpu_finish_claims.offset) SweepFC.Pre SweepFC.Post :=
  SweepFC.spec (X86.Code.F.Cpu_finish_claims.placed h)
    (Spec.at_entry (X86.Code.F.Cpu_push_claim.placed h) X86.Code.F.Cpu_push_claim.entry_at (cpuPushClaimQ h hlibc))
    (fromElemF128Lv h hlibc) hlibc.free

end

end X86.Pilot
