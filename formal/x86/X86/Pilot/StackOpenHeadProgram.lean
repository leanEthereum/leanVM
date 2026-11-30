module

public import X86.Pilot.StackOpenHead0
public import X86.Pilot.StackOpenHead26
public import X86.Pilot.StackOpenHead142
public import X86.Pilot.StackOpenHead146
public import X86.Pilot.StackOpenHead56
public import X86.Pilot.StackOpenHead62e
public import X86.Pilot.StackOpenHead95
public import X86.Pilot.Program
public import X86.Pilot.WdcLvProgram
public import X86.Code.F.Stack_open_open

/-!
# `stack_open::open`'s head in the program

The head's steps at `Stack_open_open`'s address: `derive_config` discharged by `whirDeriveConfigLv`, `__rust_alloc`
by `rustAllocNN`, `sample` and `memcpy` by theirs, libc's allocator succeeding, for a callee stack of at least 368
bytes.
-/

namespace X86.Pilot

@[expose] public section

/-- `stack_open::open`'s first step (the entry to `derive_config`'s return) in the program. -/
theorem stackOpenH0 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) : StackOpenHead.H0 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h0 (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Whir_derive_config.placed h) X86.Code.F.Whir_derive_config.entry_at
      (whirDeriveConfigLv h hlibc))


/-- The claims' `Vec` allocated, in the program. -/
theorem stackOpenH26 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} : StackOpenHead.H26 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h26 (X86.Code.F.Stack_open_open.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))

/-- To the samples' loop, in the program. -/
theorem stackOpenH142 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenHead.H142 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h142 (X86.Code.F.Stack_open_open.placed h)

/-- A sample, then the next or the challenges' copy, in the program. -/
theorem stackOpenH143 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat}
    (hK : 368 ≤ K) : StackOpenHead.H143 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h143 (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h))
    (memcpy h)


/-- The claims' block opened, in the program. -/
theorem stackOpenH47a [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenHead.H47a C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h47a (X86.Code.F.Stack_open_open.placed h)

/-- A collect turn, in the program. -/
theorem stackOpenH56 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenHead.H56 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h56 (X86.Code.F.Stack_open_open.placed h)

/-- The OOD claim's slot and the ring's assertions, in the program. -/
theorem stackOpenH62 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenHead.H62 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h62 (X86.Code.F.Stack_open_open.placed h)

/-- A ring point's length, or the claims' loop, in the program. -/
theorem stackOpenH95 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenHead.H95 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h95 (X86.Code.F.Stack_open_open.placed h)

end

end X86.Pilot
