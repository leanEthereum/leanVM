module

public import X86.Pilot.StackOpenBasis281a
public import X86.Pilot.StackOpenBasis331
public import X86.Pilot.StackOpenBasis309Post
public import X86.Pilot.ImageFacts2
public import X86.Pilot.Program
public import X86.Code.F.Stack_open_open

/-!
# `stack_open::open`'s basis in the program

The basis' steps proved so far at `Stack_open_open`'s address: `stackOpenB281a` (`lambda`, `sample` by its contract),
`stackOpenB283` (its powers, `field::powers` by its contract), `stackOpenB288` (the assertions, `__rust_alloc`),
`stackOpenB309` (the claim blocks' pool task, given `New_call_36`'s contract keeping `RegInv`), `stackOpenB331` (the
`Terms`); `stackOpenB281` composes them (cut 281 to 353).
-/

namespace X86.Pilot

@[expose] public section

/-- `lambda` (cut 281 to 283) in the program. -/
theorem stackOpenB281a [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat}
    (hK : 368 ≤ K) : StackOpenBasis.B281a C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b281a (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h))

/-- `lambda`'s powers (cut 283 to 288) in the program. -/
theorem stackOpenB283 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) :
    StackOpenBasis.B283 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b283 (X86.Code.F.Stack_open_open.placed h) hK hal.fieldMul
    (Spec.at_entry (X86.Code.F.Field_powers.placed h) X86.Code.F.Field_powers.entry_at (fieldPowers h hlibc))

/-- The assertions and the claims' blocks (cut 288 to 309) in the program. -/
theorem stackOpenB288 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) : StackOpenBasis.B288 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b288 (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))

/-- The `Terms` (cut 331 to 353) in the program. -/
theorem stackOpenB331 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenBasis.B331 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b331 (X86.Code.F.Stack_open_open.placed h)


/-- The claim blocks' pool task (cut 309 to 331) in the program: `dispatch` by `ADispatchSpecRg` (from the pool's
contract, `adispatchSpecRg_of_poolK`), `New_call_36`'s contract with `RegInv` kept as a hypothesis (`newCall36` states
`NC36Model.Post` alone), its label below `2^32` (`Args.label_lt32_of_placed`). -/
theorem stackOpenB309 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K D : Nat}
    (hKD : D + 448 ≤ K) (hd : DispatchAllocRg.ADispatchSpecRg D)
    (h36 : Spec (Host.addrOf X86.Code.F.New_call_36.offset) NC36Model.Pre
      fun m1 m1' => NC36Model.Post m1 m1' ∧ (Alloc.RegInv m1.dmem → Alloc.RegInv m1'.dmem))
    (hz : (Labels.label X86.Code.F.New_call_36.sym).toBitVec.toNat < 2 ^ 32) :
    StackOpenBasis.B309 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis309.b309 (X86.Code.F.Stack_open_open.placed h) hKD hd
    (Spec.at_entry (X86.Code.F.New_call_36.placed h) X86.Code.F.New_call_36.entry_at h36) hz

/-- **Cut 281 to the patterns' loop** in the program. -/
theorem stackOpenB281 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hal : ImageFacts2.Aligned) {C : StackOpenModel.Callees} {K D : Nat} (hK : 368 ≤ K) (hKD : D + 448 ≤ K)
    (hd : DispatchAllocRg.ADispatchSpecRg D)
    (h36 : Spec (Host.addrOf X86.Code.F.New_call_36.offset) NC36Model.Pre
      fun m1 m1' => NC36Model.Post m1 m1' ∧ (Alloc.RegInv m1.dmem → Alloc.RegInv m1'.dmem))
    (hz : (Labels.label X86.Code.F.New_call_36.sym).toBitVec.toNat < 2 ^ 32) :
    StackOpenBasis.B281 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b281 (stackOpenB281a h hK) (stackOpenB283 h hlibc hal hK) (stackOpenB288 h hlibc hK)
    (stackOpenB309 h hKD hd h36 hz) (stackOpenB331 h)

end

end X86.Pilot
