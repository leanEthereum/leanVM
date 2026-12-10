module

public import NativeRustcVmX64.Spec.Transcript
public import NativeRustcVmX64.Spec.Keccak
public import NativeRustcVmX64.Spec.Layout
public import NativeRustcVmX64.Spec.Bus
public import NativeRustcVmX64.Spec.Tables
public import NativeRustcVmX64.Spec.KeccakGkr
public import NativeRustcVmX64.Spec.Ring
public import NativeRustcVmX64.Spec.Whir
public import NativeRustcVmX64.Spec.Program
public import NativeRustcVmX64.Rodata
public import NativeRustcVmX64.Got
public import NativeRustcVm.Top.Entry
public import NativeVm.Model.Verify
public import Statement.Verifier.Lib
public import NativeRustcVmX64.Code.Vm.LeanvmVerify.Names
public import NativeRustcVmX64.Code.Vm.Seed.Names
public import NativeRustcVmX64.Code.Vm.Verify.Names
public import NativeRustcVmX64.Code.Vm.VerifyExecution.Names

/-!
# The contracts of `verify.rs`'s `seed`, `verify_execution`, `verify` and of `leanvm_verify` on
x86-64

The System V registers: arguments in RDI, RSI, RDX, RCX, R8, R9. Each function uses the stack below
RSP (`<fn>Stack` bytes: its pushes, its frame, its callees' return addresses and stacks; `StackOk`
in its precondition also maps the return address at RSP, so the areas it is given are apart from
`stackR`, the stack with the return address) and returns with the callee-saved registers kept (and
RSP 8 above, `Spec`), no byte changed outside its outputs and its frame (`frameR`, the stack
without the return address). `seed` reads the round constants (`RcAt`), the others the read-only
data (`RodataAt`), apart from the areas they are given (`RodataApart`).

- `seed(out, iv, pub)` (RDI to RDX; `out` the 200-byte `sret` state): the 25 words at `out` become
  `Model.seed` of the four IV words at `iv` and the four public words at `pub`.
- `verify_execution(t, program, n, pub, w)` (RDI to R8): the `TState` at `t` representing `s` with
  the proof area `a`, the program's `n` words (at least its header), the working area at `w`
  (`workAreaBytes`): AL is `okWord` of the walk's success (`Model.verifyExecution`; a `bool`, rustc
  sets AL alone, `OkAl`), and on `some` the `TState` represents the walk's last state.
- `verify(program, n, pub, proof, L, w)` (RDI to R9): the proof's `L` bytes, at a nonzero address
  inside the area `a`: AL is `1` when `Model.verifyProgram` accepts, else `0` (`OkAl`).
- `leanvm_verify(ctx)` (RDI): from `NativeVm.Entry.EntryPre`, the caller's areas apart from its
  stack and the read-only data: RAX is `0` when an entry check fails (`Checks`), else `1` exactly
  when `Model.verify` accepts the program's words, the public input and the proof's bytes, else `0`
  (all of RAX: `movzbl %al, %eax` or `xorl %eax, %eax`). With the program's words
  `NativeVm.Model.prepare bytecode` that is `verifyWith`'s verdict (`verdictWord`,
  `NativeVm.Equiv.verify_eq`).
-/

namespace NativeRustcVmX64

open NativeRustcVm NativeRustcVm.Transcript NativeRustcVm.Top NativeVm NativeVm.Model
open NativeRustcX64 (Spec StackOk Saved stackBelow rspOf reg)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Stacks -/

/-- The stack `seed` uses: its 2 pushes, its 200-byte frame (the state at RSP), then `keccak_f`'s
return address and stack (`memset` and `memcpy` use only their return addresses). -/
def seedStack : Nat := 16 + 200 + 8 + keccakFStack

/-- The stack `verify_execution` uses: its 6 pushes, its 56-byte frame (the argument words of
`keccak_phase`, `verify_stacked_opening` and `evaluate` at RSP, the program's count at RSP + 24,
`evaluate`'s result at RSP + 32), then the return address and stack of the deepest of its
callees. -/
def verifyExecutionStack : Nat :=
  104 + 8 + max (max (max readAnnouncedSizesStack commitStackStack) (max readOodStack
    verifyBusBalanceStack)) (max (max (max tablePhaseStack tableColumnClaimsStack)
    (max publicInputPhaseStack keccakPhaseStack)) (max (max ringSwitchStack
    verifyStackedOpeningStack) programEvaluateStack))

/-- The stack `verify` uses: its 6 pushes, its 728-byte frame (the IV at RSP + 8, the `TState` at
RSP + 40), then `seed`'s or `verify_execution`'s return address and stack. -/
def verifyStack : Nat := 48 + 728 + 8 + max seedStack verifyExecutionStack

/-- The stack `leanvm_verify` uses: its push, its 32-byte frame (the public input at RSP), then
`verify`'s return address and stack. -/
def leanvmVerifyStack : Nat := 8 + 32 + 8 + verifyStack

/-- The `n` bytes below RSP and the return address at RSP. -/
def stackR (m : MachineData) (n : Nat) : Region := ⟨stackBelow m n, n + 8⟩

/-- The `n` bytes below RSP: what a function may change of the stack. -/
def frameR (m : MachineData) (n : Nat) : Region := ⟨stackBelow m n, n⟩

/-- The regions apart from the read-only data. -/
def ApartRodata [Labels] (rs : List Region) : Prop := ∀ r ∈ rs, RodataApart r.addr r.size

section
variable [Labels]

/-! ## `seed` -/

/-- `seed`'s precondition. -/
def SeedPre (m : MachineData) : Prop :=
  let out := reg m .rdi; let iv := reg m .rsi; let pub := reg m .rdx
  StackOk m seedStack ∧ RcAt m seedStack ∧ Region.Ok m.dmem ⟨iv, 32⟩ ∧
    Region.Ok m.dmem ⟨pub, 32⟩ ∧ Region.Ok m.dmem ⟨out, 200⟩ ∧
    Disjoint [stackR m seedStack, ⟨iv, 32⟩] ∧ Disjoint [stackR m seedStack, ⟨pub, 32⟩] ∧
    Disjoint [stackR m seedStack, ⟨out, 200⟩] ∧
    NativeRustcX64.GotAt m seedStack [(out, 200), (iv, 32), (pub, 32), (rcAddr, 192)]
      ["memcpy", "memset"]

/-- `seed`'s postcondition. -/
def SeedPost (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let iv := reg m .rsi; let pub := reg m .rdx
  (∀ I P : Vector UInt64 4, NativeRustcVm.WordsAt m.dmem iv I.toList →
      NativeRustcVm.WordsAt m.dmem pub P.toList →
      NativeRustcVm.WordsAt m'.dmem out (seed I P).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 200 p ∨
      InRange (stackBelow m seedStack) seedStack p) ∧ Saved m m'

/-! ## `verify_execution` -/

/-- `verify_execution`'s precondition: the `TState` at `t` represents `s` with the proof area `a`,
no root read yet; the program holds at least its header. The areas it writes (the stack, the
`TState`, the working area) are apart from each other and from every area it reads; the areas it
only reads may overlap each other. -/
def VerifyExecutionPre (a : Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rdi; let prog := reg m .rsi; let n := (reg m .rdx).toNat
  let pub := reg m .rcx; let w := reg m .r8
  StackOk m verifyExecutionStack ∧ RodataAt m verifyExecutionStack ∧ programHeader ≤ n ∧
    n < 2 ^ 32 ∧ TStateAt m.dmem t a s ∧ s.roots.size = 0 ∧ Region.Ok m.dmem ⟨prog, 8 * n⟩ ∧
    Region.Ok m.dmem ⟨pub, 32⟩ ∧ Region.Ok m.dmem ⟨w, workAreaBytes⟩ ∧
    Disjoint [stackR m verifyExecutionStack, ⟨t, tstateBytes⟩, a, ⟨pub, 32⟩,
      ⟨w, workAreaBytes⟩] ∧
    Disjoint [stackR m verifyExecutionStack, ⟨t, tstateBytes⟩, ⟨w, workAreaBytes⟩,
      ⟨prog, 8 * n⟩] ∧
    ApartRodata [⟨t, tstateBytes⟩, a, ⟨pub, 32⟩, ⟨w, workAreaBytes⟩, ⟨prog, 8 * n⟩] ∧
    NativeRustcX64.GotAt m verifyExecutionStack
      ([(t, tstateBytes), (a.addr, a.size), (pub, 32), (w, workAreaBytes), (prog, 8 * n)] ++
        rodataAreas) ["memcpy", "memset"]

/-- `verify_execution`'s postcondition. -/
def VerifyExecutionPost (a : Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let pub := reg m .rcx; let w := reg m .r8
  (∀ P : Vector UInt64 4, NativeRustcVm.WordsAt m.dmem pub P.toList →
    let r := (verifyExecution (progOf m (reg m .rsi) (reg m .rdx)) P).run s
    OkAl m' r.isSome ∧ NextAt m'.dmem t a r) ∧
    SameOutside m.dmem m'.dmem (InAny [⟨t, tstateBytes⟩, ⟨w, workAreaBytes⟩,
      frameR m verifyExecutionStack]) ∧ Saved m m'

/-! ## `verify` -/

/-- `verify`'s precondition: the proof's bytes at a nonzero address inside the area `a`, which
ends below `2^64`; the program holds at least its header. -/
def VerifyPre (a : Region) (bytes : List UInt8) (m : MachineData) : Prop :=
  let prog := reg m .rdi; let n := (reg m .rsi).toNat; let pub := reg m .rdx
  let q := reg m .rcx; let w := reg m .r9
  StackOk m verifyStack ∧ RodataAt m verifyStack ∧ programHeader ≤ n ∧ n < 2 ^ 32 ∧
    q ≠ 0 ∧ (reg m .r8).toNat = bytes.length ∧ BytesAt m.dmem q bytes ∧
    InArea a q bytes.length ∧ a.addr.toNat + a.size < 2 ^ 64 ∧ Region.Ok m.dmem a ∧
    Region.Ok m.dmem ⟨prog, 8 * n⟩ ∧ Region.Ok m.dmem ⟨pub, 32⟩ ∧
    Region.Ok m.dmem ⟨w, workAreaBytes⟩ ∧
    Disjoint [stackR m verifyStack, a, ⟨pub, 32⟩, ⟨w, workAreaBytes⟩] ∧
    Disjoint [stackR m verifyStack, ⟨w, workAreaBytes⟩, ⟨prog, 8 * n⟩] ∧
    ApartRodata [a, ⟨pub, 32⟩, ⟨w, workAreaBytes⟩, ⟨prog, 8 * n⟩] ∧
    NativeRustcX64.GotAt m verifyStack
      ([(a.addr, a.size), (pub, 32), (w, workAreaBytes), (prog, 8 * n)] ++ rodataAreas)
      ["memcpy", "memset"]

/-- `verify`'s postcondition. -/
def VerifyPost (bytes : List UInt8) (m m' : MachineData) : Prop :=
  let pub := reg m .rdx; let w := reg m .r9
  (∀ P : Vector UInt64 4, NativeRustcVm.WordsAt m.dmem pub P.toList →
    OkAl m' (verifyProgram (progOf m (reg m .rdi) (reg m .rsi)) P bytes)) ∧
    SameOutside m.dmem m'.dmem (InAny [⟨w, workAreaBytes⟩, frameR m verifyStack]) ∧ Saved m m'

/-! ## `leanvm_verify` -/

/-- The context `leanvm_verify` is given: RDI. -/
def ctxOf (m : MachineData) : UInt64 := UInt64.ofBitVec (reg m .rdi)

/-- `leanvm_verify`'s precondition: the context at RDI as `EntryPre` describes it (the Rust safety
contract), the caller's areas (those not empty) apart from its stack (with the return address)
and the read-only data. -/
def LeanvmVerifyPre (a : NativeVm.Entry.Areas) (bytes : List UInt8) (words : List UInt64)
    (pub : Vector UInt64 4) (m : MachineData) : Prop :=
  let ctx := ctxOf m
  StackOk m leanvmVerifyStack ∧ RodataAt m leanvmVerifyStack ∧
    NativeVm.Entry.EntryPre m.dmem ctx a bytes words pub ∧
    ApartFrom (entryRegions ctx a bytes.length words.length) (stackBelow m leanvmVerifyStack)
      (leanvmVerifyStack + 8) ∧
    (∀ r ∈ entryRegions ctx a bytes.length words.length, 0 < r.size →
      RodataApart r.addr r.size) ∧
    NativeRustcX64.GotAt m leanvmVerifyStack
      ((entryRegions ctx a bytes.length words.length).map (fun r => (r.addr, r.size)) ++
        rodataAreas) ["memcpy", "memset"]

/-- `leanvm_verify`'s postcondition: RAX `0` when an entry check fails, else the model's verdict
on the program's words. -/
def LeanvmVerifyPost (a : NativeVm.Entry.Areas) (bytes : List UInt8) (words : List UInt64)
    (pub : Vector UInt64 4) (m m' : MachineData) : Prop :=
  reg m' .rax = (if Checks a bytes.length words.length then
      (if Model.verify words pub bytes then (1 : UInt64) else 0) else 0).toBitVec ∧
    SameOutside m.dmem m'.dmem (InAny [⟨a.work.toBitVec, workAreaBytes⟩,
      frameR m leanvmVerifyStack]) ∧ Saved m m'

end

/-- The verdict: `1` when `verifyWith` accepts the proof's bytes for the bytecode and the public
input, else `0`. -/
def verdictWord (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4) : UInt64 :=
  if Id.run (verifyWith (m := Id) keccakF1600 (bytecode.map K.ofLane) pub bytes) then 1 else 0

end

end NativeRustcVmX64
