module

public import X86.Pilot.NonVacuity
public import X86.Cfg.EndOracleFacts

/-!
# `endOracle`'s labels in the code host

In the host of the program (`NonVacuity.codeHost`) no allocator label is a pool label (`allocPoolApart_code`), so
`endOracle`'s allocator calls there are the guarded allocator's with `errno` writes (`allocInE_endOracle`).
-/

namespace X86.Pilot.EndOracleGate

open X86.Conc X86.NonVacuity

@[expose] public section

section
attribute [local instance] codeHost

/-- **No allocator label is a pool label** in the code host (`X86.Code.Trap.*.addr`). -/
theorem allocPoolApart_code : AllocPoolApart := by
  intro a ha
  have hm := X86.Code.Trap.malloc.addr
  have hc := X86.Code.Trap.calloc.addr
  have hp := X86.Code.Trap.posix_memalign.addr
  have hr := X86.Code.Trap.realloc.addr
  have hf := X86.Code.Trap.free.addr
  rcases binAllocExt_isSome ha with rfl | rfl | rfl | rfl | rfl <;>
    simp only [binPoolExt, X86.Code.Trap.syscall.addr, X86.Code.Trap.pthread_attr_init.addr,
      X86.Code.Trap.pthread_attr_setstacksize.addr, X86.Code.Trap.pthread_attr_destroy.addr,
      X86.Code.Trap.pthread_create.addr, hm, hc, hp, hr, hf] <;> decide +kernel

end

end

end X86.Pilot.EndOracleGate
