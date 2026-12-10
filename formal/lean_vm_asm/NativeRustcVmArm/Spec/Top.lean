module

public import NativeRustcVmArm.Code.Vm.LeanvmVerify.Names
public import NativeRustcVmArm.Code.Vm.Seed.Names
public import NativeRustcVmArm.Code.Vm.Verify.Names
public import NativeRustcVmArm.Code.Vm.VerifyExecution.Names
public import NativeRustcVmArm.Spec.Transcript
public import NativeRustcVmArm.Spec.Keccak
public import NativeRustcVmArm.Spec.Layout
public import NativeRustcVmArm.Spec.Bus
public import NativeRustcVmArm.Spec.Tables
public import NativeRustcVmArm.Spec.KeccakGkr
public import NativeRustcVmArm.Spec.Ring
public import NativeRustcVmArm.Spec.Whir
public import NativeRustcVmArm.Spec.Program
public import NativeRustcVmArm.Rodata
public import NativeRustcVm.Top.Entry
public import NativeVm.Model.Verify
public import Statement.Verifier.Lib

/-!
# The contracts of `verify.rs`'s `seed`, `verify_execution`, `verify` and of `leanvm_verify` on
AArch64

Arguments in X0 to X7. Each function uses the stack below SP (`<fn>Stack` bytes, its callees'
included; `StackOk` in its precondition, so the areas it is given are apart from `stackR`) and
returns with the callee-saved registers and SP kept (`Saved`), no byte changed outside its outputs
and that stack. `seed` reads the round constants (`RcAt`), the others the read-only data
(`RodataAt`), apart from the areas they are given (`RodataApart`).

- `seed(out, iv, pub)` (X0 to X2; `out` the 200-byte `sret` state): the 25 words at `out` become
  `Model.seed` of the four IV words at `iv` and the four public words at `pub`.
- `verify_execution(t, program, n, pub, w)` (X0 to X4): the `TState` at `t` representing `s` with
  the proof area `a`, the program's `n` words (at least its header), the working area at `w`
  (`workAreaBytes`): X0 is `okWord` of the walk's success (`Model.verifyExecution`), and on `some`
  the `TState` represents the walk's last state.
- `verify(program, n, pub, proof, L, w)` (X0 to X5): the proof's `L` bytes, at a nonzero address
  inside the area `a`: X0 is `1` when `Model.verifyProgram` accepts, else `0`.
- `leanvm_verify(ctx)` (X0): from the ten-word `NativeVm.Entry.EntryPre`, with the caller's areas
  apart from the stack and read-only data, X0 is `0` when a count or address check fails (`Checks`)
  or the program is shorter than its header. Otherwise the wrapper passes the prepared program
  and raw proof bytes to `verify`, and X0 is `1` exactly when `Model.verify` accepts them.
  With the program's words `NativeVm.Model.prepare bytecode` that is `verifyWith`'s verdict
  (`verdictWord`, `NativeVm.Equiv.verify_eq`).
-/

namespace NativeRustcVmArm

open NativeRustcVm NativeRustcVm.Transcript NativeRustcVm.Top NativeVm NativeVm.Model
open NativeRustcArm (Spec StackOk Saved stackBelow)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Stacks -/

/-- The stack `seed` uses: its 240-byte frame (the state at SP + 8) and `keccak_f`'s (`memset` and
`memcpy` use none). -/
def seedStack : Nat := 240 + keccakFStack

/-- The stack `verify_execution` uses: its 112-byte frame (`evaluate`'s argument word at SP, its
result at SP + 8) and the deepest of its callees'. -/
def verifyExecutionStack : Nat :=
  112 + max (max (max readAnnouncedSizesStack commitStackStack) (max readOodStack
    verifyBusBalanceStack)) (max (max (max tablePhaseStack tableColumnClaimsStack)
    (max publicInputPhaseStack keccakPhaseStack)) (max (max ringSwitchStack
    verifyStackedOpeningStack) programEvaluateStack))

/-- The stack `verify` uses: 64 bytes of saved registers, its 720-byte frame (the `TState` at SP,
the IV at SP + 688), then `seed`'s or `verify_execution`'s. -/
def verifyStack : Nat := 64 + 720 + max seedStack verifyExecutionStack

/-- The stack `leanvm_verify` uses: its 48-byte frame (the public input at SP, X30 at SP + 32), then
`verify`'s. -/
def leanvmVerifyStack : Nat := 48 + verifyStack

/-- The `n` bytes below SP: what a function may change of the stack. -/
def stackR (m : MachineData) (n : Nat) : Region := ⟨stackBelow m n, n⟩

/-- The regions apart from the read-only data. -/
def ApartRodata [Labels] (rs : List Region) : Prop := ∀ r ∈ rs, RodataApart r.addr r.size

section
variable [Labels]

/-! ## `seed` -/

/-- `seed`'s precondition. -/
def SeedPre (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let iv := m.regs.X1.toBitVec; let pub := m.regs.X2.toBitVec
  StackOk m seedStack ∧ RcAt m seedStack ∧ Region.Ok m.dmem ⟨iv, 32⟩ ∧
    Region.Ok m.dmem ⟨pub, 32⟩ ∧ Region.Ok m.dmem ⟨out, 200⟩ ∧
    Disjoint [stackR m seedStack, ⟨iv, 32⟩] ∧ Disjoint [stackR m seedStack, ⟨pub, 32⟩] ∧
    Disjoint [stackR m seedStack, ⟨out, 200⟩]

/-- `seed`'s postcondition. -/
def SeedPost (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let iv := m.regs.X1.toBitVec; let pub := m.regs.X2.toBitVec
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
  let t := m.regs.X0.toBitVec; let prog := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  let pub := m.regs.X3.toBitVec; let w := m.regs.X4.toBitVec
  StackOk m verifyExecutionStack ∧ RodataAt m verifyExecutionStack ∧ programHeader ≤ n ∧
    n < 2 ^ 32 ∧ TStateAt m.dmem t a s ∧ s.roots.size = 0 ∧ Region.Ok m.dmem ⟨prog, 8 * n⟩ ∧
    Region.Ok m.dmem ⟨pub, 32⟩ ∧ Region.Ok m.dmem ⟨w, workAreaBytes⟩ ∧
    Disjoint [stackR m verifyExecutionStack, ⟨t, tstateBytes⟩, a, ⟨pub, 32⟩,
      ⟨w, workAreaBytes⟩] ∧
    Disjoint [stackR m verifyExecutionStack, ⟨t, tstateBytes⟩, ⟨w, workAreaBytes⟩,
      ⟨prog, 8 * n⟩] ∧
    ApartRodata [⟨t, tstateBytes⟩, a, ⟨pub, 32⟩, ⟨w, workAreaBytes⟩, ⟨prog, 8 * n⟩]

/-- `verify_execution`'s postcondition. -/
def VerifyExecutionPost (a : Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let pub := m.regs.X3.toBitVec; let w := m.regs.X4.toBitVec
  (∀ P : Vector UInt64 4, NativeRustcVm.WordsAt m.dmem pub P.toList →
    let r := (verifyExecution (progOf m m.regs.X1 m.regs.X2) P).run s
    m'.regs.X0 = okWord r.isSome ∧ NextAt m'.dmem t a r) ∧
    SameOutside m.dmem m'.dmem (InAny [⟨t, tstateBytes⟩, ⟨w, workAreaBytes⟩,
      stackR m verifyExecutionStack]) ∧ Saved m m'

/-! ## `verify` -/

/-- `verify`'s precondition: the proof's bytes at a nonzero address inside the area `a`, which
ends below `2^64`; the program holds at least its header. -/
def VerifyPre (a : Region) (bytes : List UInt8) (m : MachineData) : Prop :=
  let prog := m.regs.X0.toBitVec; let n := m.regs.X1.toNat; let pub := m.regs.X2.toBitVec
  let q := m.regs.X3.toBitVec; let w := m.regs.X5.toBitVec
  StackOk m verifyStack ∧ RodataAt m verifyStack ∧ programHeader ≤ n ∧ n < 2 ^ 32 ∧
    q ≠ 0 ∧ m.regs.X4.toNat = bytes.length ∧ BytesAt m.dmem q bytes ∧
    InArea a q bytes.length ∧ a.addr.toNat + a.size < 2 ^ 64 ∧ Region.Ok m.dmem a ∧
    Region.Ok m.dmem ⟨prog, 8 * n⟩ ∧ Region.Ok m.dmem ⟨pub, 32⟩ ∧
    Region.Ok m.dmem ⟨w, workAreaBytes⟩ ∧
    Disjoint [stackR m verifyStack, a, ⟨pub, 32⟩, ⟨w, workAreaBytes⟩] ∧
    Disjoint [stackR m verifyStack, ⟨w, workAreaBytes⟩, ⟨prog, 8 * n⟩] ∧
    ApartRodata [a, ⟨pub, 32⟩, ⟨w, workAreaBytes⟩, ⟨prog, 8 * n⟩]

/-- `verify`'s postcondition. -/
def VerifyPost (bytes : List UInt8) (m m' : MachineData) : Prop :=
  let pub := m.regs.X2.toBitVec; let w := m.regs.X5.toBitVec
  (∀ P : Vector UInt64 4, NativeRustcVm.WordsAt m.dmem pub P.toList →
    m'.regs.X0 = okWord (verifyProgram (progOf m m.regs.X0 m.regs.X1) P bytes)) ∧
    SameOutside m.dmem m'.dmem (InAny [⟨w, workAreaBytes⟩, stackR m verifyStack]) ∧ Saved m m'

/-! ## `leanvm_verify` -/

/-- `leanvm_verify`'s precondition: the context at X0 as `EntryPre` describes it (the Rust safety
contract), the caller's areas (those not empty) apart from its stack and the read-only data. -/
def LeanvmVerifyPre (a : NativeVm.Entry.Areas) (bytes : List UInt8) (words : List UInt64)
    (pub : Vector UInt64 4) (m : MachineData) : Prop :=
  let ctx := m.regs.X0
  StackOk m leanvmVerifyStack ∧ RodataAt m leanvmVerifyStack ∧
    NativeVm.Entry.EntryPre m.dmem ctx a bytes words pub ∧
    ApartFrom (entryRegions ctx a bytes.length words.length) (stackBelow m leanvmVerifyStack)
      leanvmVerifyStack ∧
    (∀ r ∈ entryRegions ctx a bytes.length words.length, 0 < r.size →
      RodataApart r.addr r.size)

/-- `leanvm_verify`'s postcondition: X0 `0` when an entry check fails, else the model's verdict on
the program's words. -/
def LeanvmVerifyPost (a : NativeVm.Entry.Areas) (bytes : List UInt8) (words : List UInt64)
    (pub : Vector UInt64 4) (m m' : MachineData) : Prop :=
  m'.regs.X0 = (if Checks a bytes.length words.length then
      (if Model.verify words pub bytes then (1 : UInt64) else 0) else 0) ∧
    SameOutside m.dmem m'.dmem (InAny [⟨a.work.toBitVec, workAreaBytes⟩,
      stackR m leanvmVerifyStack]) ∧ Saved m m'

end

/-- The verdict: `1` when `verifyWith` accepts the proof's bytes for the bytecode and the public
input, else `0`. -/
def verdictWord (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4) : UInt64 :=
  if Id.run (verifyWith (m := Id) keccakF1600 (bytecode.map K.ofLane) pub bytes) then 1 else 0

end

end NativeRustcVmArm
