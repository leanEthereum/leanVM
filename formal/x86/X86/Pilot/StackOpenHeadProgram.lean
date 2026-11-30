module

public import X86.Pilot.StackOpenHead0
public import X86.Pilot.WdcLvProgram
public import X86.Code.F.Stack_open_open

/-!
# `stack_open::open`'s head in the program

`H0` at `Stack_open_open`'s address: `derive_config` discharged by `whirDeriveConfigLv`, libc's allocator succeeding,
for a callee stack of at least 368 bytes.
-/

namespace X86.Pilot

@[expose] public section

/-- `stack_open::open`'s first step (the entry to `derive_config`'s return) in the program. -/
theorem stackOpenH0 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) : StackOpenHead.H0 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h0 (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Whir_derive_config.placed h) X86.Code.F.Whir_derive_config.entry_at
      (whirDeriveConfigLv h hlibc))

end

end X86.Pilot
