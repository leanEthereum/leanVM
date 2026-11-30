module

public import X86.Pilot.StackOpenHead0
public import X86.Pilot.StackOpenHead26
public import X86.Pilot.StackOpenHead142
public import X86.Pilot.StackOpenHead146
public import X86.Pilot.StackOpenHead56
public import X86.Pilot.StackOpenHead62e
public import X86.Pilot.StackOpenHead95
public import X86.Pilot.StackOpenHead118p
public import X86.Pilot.StackOpenHead155a
public import X86.Pilot.StackOpenHead159
public import X86.Pilot.StackOpenHead179
public import X86.Pilot.StackOpenHead195
public import X86.Pilot.StackOpenHead209
public import X86.Pilot.StackOpenHead238
public import X86.Pilot.StackOpenHead268
public import X86.Pilot.ImageFacts2
public import X86.Pilot.StackOpenHeadGX
public import X86.Pilot.SweepGF2Program
public import X86.Pilot.Program
public import X86.Pilot.WdcLvProgram
public import X86.Code.F.Stack_open_open

/-!
# `stack_open::open`'s head in the program

The head's steps at `Stack_open_open`'s address: `derive_config` discharged by `whirDeriveConfigLv`, `__rust_alloc`
by `rustAllocNN`, `sample`, `memcpy`, `field::mul` and `try_map(reduce)` by theirs, `grind` by `proverGrindN'` (given
`dispatch`'s contract), libc's allocator succeeding, for a callee stack of at least 368 bytes. `stackOpenHead`: the
whole head (`HeadOk`), `GrindN.Pre'`'s extras discharged (`grindX`) but the registry's `Reg0` at `grind(13)`'s call
(`R0At`).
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

/-- A claim's range, or the count's check and `grind(13)`, in the program: `grind` by `proverGrindN'` (given
`dispatch`'s contract and the pool task's label below `2 ^ 32`), its stack `KG`; what `GrindN.Pre'` adds at the call
(`GrindX`) assumed. -/
theorem stackOpenH118 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K KG D : Nat} (hKG : 216 ≤ KG) (hK : KG ≤ K + 8) (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hx : StackOpenHead.GrindX C K X86.Code.F.Stack_open_open.offset KG D) :
    StackOpenHead.H118 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h118 (X86.Code.F.Stack_open_open.placed h) hKG hK
    (Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrindN' h hlibc hd hz)) hx

/-- **The collect, the assertions and `grind(13)`** (47 to 142), in the program, `GrindX` assumed. -/
theorem stackOpenH47 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K KG D : Nat} (hKG : 216 ≤ KG) (hK : KG ≤ K + 8) (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hx : StackOpenHead.GrindX C K X86.Code.F.Stack_open_open.offset KG D) :
    StackOpenHead.H47 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.h47 (stackOpenH47a h) (stackOpenH56 h) (stackOpenH62 h) (stackOpenH95 h)
    (stackOpenH118 h hlibc hKG hK hd hz hx)

/-- **`coordinate_weights` and the images' copy** (155 to 281), in the program: `field::mul`, `try_map(reduce)` and
`memcpy` by theirs, `field::mul`'s table aligned as in the binary. -/
theorem stackOpenH155 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hal : ImageFacts2.Aligned)
    {C : StackOpenModel.Callees} {K : Nat} : StackOpenHead.H155 C K X86.Code.F.Stack_open_open.offset := by
  have hp := X86.Code.F.Stack_open_open.placed h
  have hfm := Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)
  have htm := Spec.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMap h)
  exact StackOpenHead.h155 (StackOpenHead.h155a hp) (StackOpenHead.h159 hp) (StackOpenHead.h179 hp)
    (StackOpenHead.h195 hp hal.fieldMul hfm)
    (StackOpenHead.h209 (StackOpenHead.h209a hp htm) (StackOpenHead.h238 hp) (StackOpenHead.h242 hp)
      (StackOpenHead.h256 hp) (StackOpenHead.h268 hp (memcpy h)))

/-- **`stack_open::open`'s head** (the entry to cut 281), in the program: `grind`'s `KG` bytes of stack holding
`dispatch`'s `D` and within the precondition's `K`; the registry's `Reg0` at `grind(13)`'s call assumed (`R0At`). -/
theorem stackOpenHead [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) {C : StackOpenModel.Callees} {K KG D : Nat} (hK : 368 ≤ K) (hKG : 216 ≤ KG)
    (hKK : KG ≤ K + 8) (hD : D + 3696 ≤ KG) (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hr : StackOpenHead.R0At C K X86.Code.F.Stack_open_open.offset) :
    StackOpenCuts.HeadOk C K X86.Code.F.Stack_open_open.offset :=
  StackOpenHead.headOk (stackOpenH0 h hlibc hK) (stackOpenH26 h hlibc)
    (stackOpenH47 h hlibc hKG hKK hd hz (StackOpenHead.grindX hD hKK hal hr)) (stackOpenH142 h) (stackOpenH143 h hK)
    (stackOpenH155 h hal)

end

end X86.Pilot
