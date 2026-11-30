module

public import X86.Pilot.SweepNProgram
public import X86.Pilot.GrindNStore

/-!
# Sweep Y, part two, in the program

`ProverState::grind` for `0 < bits < 64`, `grind_from`'s contract (`GrindN.GFPre`, `GrindN.GFPost` over `K` bytes
of stack) a hypothesis, `grow_one`'s discharged (libc's allocator succeeding).
-/

namespace X86.Pilot

@[expose] public section

/-- `fiat_shamir_prover::transcript::ProverState::grind` for `0 < bits < 64`: its contract at its address in the
program, `grow_one`'s discharged, libc's allocator succeeding, `grind_from`'s contract assumed. The assumption is
false (`GFPre` has no passing nonce below `2 ^ 64 - 1`): use `proverGrindN'`; this stays only until leaf balance and
`stack_open`'s head move to it. -/
theorem proverGrindN [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K : Nat}
    (hgf : Spec (Labels.label GrindN.gfL) (GrindN.GFPre K) (GrindN.GFPost K)) :
    Spec (Host.addrOf X86.Code.F.Grind.offset) (GrindN.Pre K) (GrindN.Post K) :=
  GrindN.spec (X86.Code.F.Grind.placed h) hgf
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
