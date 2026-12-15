module

public import Spec.Verifier.Lib
public import Bridge.VmAsm.Statement.Sizes
public import Bridge.VmAsm.Statement.FunctionsArm
public import Bridge.NativeVm.Entry
public import Bridge.NativeVm.Model.Program.Prepare
public import Bridge.Elf.Arm.Basic
public import Bridge.Elf.Arm.Data
public import Bridge.Elf.ReadRegions
public import Bridge.Elf.Arm.Spec.Mem
public import Bridge.Elf.Arm.Host
public import Bridge.NativeRustcVmArm.Code.Vm
public import Bridge.NativeRustcVmArm.Rodata.Names

/-!
# End-theorem statements for the AArch64 rustc-compiled leanVM verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined` and `Theorems` for the AArch64
`leanvm_verify` assembly over Kraken's `Host`. Imports no proof or `Sym` module.

`leanvm_verify(ctx)` reads ten context words at `ctx` (X0; `NativeVm.Entry.ContextAt`): the
proof's address and byte count, the prepared program's address and word count, the public input's
four words, the working area's address and word count. The caller's contract is
`NativeVm.Entry.EntryPre`: the context and the three areas readable, apart from each other where the
verifier writes, none wrapping around the address space, and the proof's bytes ending below `2^64`.
The program's words are `NativeVm.Model.prepare bytecode`, the bytecode prepared once (its
Fiat-Shamir IV, its count and its blocks). X0 is `0` when the verifier's own entry checks fail
(the counts below `2^32` and the working area at least `workWords` words, `CountsOk`; the working
area and the program nonzero and 8-byte aligned, and the proof nonzero unless empty, `AreasOk`),
and otherwise `1` exactly when `verifyWith`, the statement's verifier, accepts the proof's bytes for
the bytecode and the public input.
-/

@[expose] public section

namespace VmAsm.Statement.Arm

open NativeRustc NativeRustcArm VmAsm.Statement
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

/-- Stack span below entry SP, in bytes. -/
abbrev stackSize : Nat := 19344

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- The context's address: X0. -/
abbrev ctxOf (m : MachineData) : UInt64 := m.regs.X0

/-- The bytes rustc's assembly holds at a read-only table's label, in the leanVM program. -/
abbrev tableBytes (l : Label) : List UInt8 := tableAt l NativeRustcVmArm.Vm.rodata

/-- The read-only tables: each table's address (its label's) and byte length. -/
abbrev tableRegions [Labels] : List (BitVec 64 × Nat) :=
  NativeRustcVmArm.tableLabels.map fun l ↦ ((label l).toBitVec, (tableBytes l).length)

/-- The caller's regions: the context's words, the proof's `L` bytes, the program's `n` words and
the working area over its count. -/
abbrev callerRegions (ctx : UInt64) (a : NativeVm.Entry.Areas) (L n : Nat) :
    List (BitVec 64 × Nat) :=
  [(ctx.toBitVec, 8 * ctxWords), (a.proof.toBitVec, L), (a.program.toBitVec, 8 * n),
    (a.work.toBitVec, 8 * a.workCount.toNat)]

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState stackSize) stackSize

/-- The verdict `leanvm_verify` must return: `0` when its entry checks fail, else `1` exactly
when `verifyWith` accepts the proof's bytes for the bytecode and the public input. -/
noncomputable def verdict (a : NativeVm.Entry.Areas) (bytes : List UInt8) (bytecode : List UInt64)
    (pub : Vector UInt64 4) : UInt64 :=
  open Classical in
  if NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
      NativeVm.Entry.AreasOk a bytes.length then
    (if Id.run (verifyWith (m := Id) keccakF1600 (bytecode.map K.ofLane) pub bytes) then 1 else 0)
  else 0

/-- The caller's memory and ABI obligations. X30 points outside the verifier's placed code,
so reaching it means returning to the caller, not stopping inside the verifier. -/
structure Pre [Host] (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) : Prop where
  entry : NativeVm.Entry.EntryPre initState.dmem (ctxOf initState) a bytes
    (NativeVm.Model.prepare bytecode) pub
  bytecodeLen : bytecode.length < 2 ^ 64
  stackOk : StackOk initState stackSize
  retOutside : ∀ F ∈ vmFunctions, ∀ k, Placed F.2 k →
    ∀ j < F.2.length, retOf initState ≠ Host.addrOf (k + j)
  tables : ∀ l ∈ NativeRustcVmArm.tableLabels,
    ReadOnlyBuf initState.dmem (label l).toBitVec (tableBytes l) initState
  callerApart : ∀ r ∈ callerRegions (ctxOf initState) a bytes.length
      (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
    Apart r.1 r.2 (stackBottom initState stackSize) stackSize ∧
      ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2

/-- The caller's regions, the stack frame, and the read-only tables. -/
abbrev allowedRegions [Labels] (bytes : List UInt8) (bytecode : List UInt64)
    (a : NativeVm.Entry.Areas) (initState : MachineData) : List (BitVec 64 × Nat) :=
  callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
    (stackBottom initState stackSize, stackSize) :: tableRegions

/-- The verifier returns to X30 with its verdict in X0, preserving the callee-saved registers
and changing memory only in the working area and stack frame. -/
def Returns [Host] (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) : Prop :=
  Eventually (step1 Host.exe)
    (fun finalState ↦
      finalState.pc = retOf initState ∧
      finalState.data.regs.X0 = verdict a bytes bytecode pub ∧
      SameOutside initState.dmem finalState.data.dmem (fun p ↦
        InRange a.work.toBitVec (8 * workWords) p ∨
          InRange (stackBottom initState stackSize) stackSize p) ∧
      Saved initState finalState.data)
    ⟨initState, label NativeRustcVmArm.Vm.LeanvmVerify.entryLabel⟩

/-- The conclusion of `VerifyCorrect` on the host `Host`, without its placement hypothesis. -/
def VerifyCorrectOn [Host] : Prop :=
  ∀ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData),
    Pre bytes bytecode pub a initState →
    Returns bytes bytecode pub a initState

/-- The conclusion of `VerifyConfined` on the host `Host`, without its placement hypothesis. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData),
    Pre bytes bytecode pub a initState →
    let allowed := allowedRegions bytes bytecode a initState
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowed }
    (∀ addr, ¬ ReadRegions allowed addr → confinedState.dmem.get? addr = none) ∧
    Returns bytes bytecode pub a confinedState

/-- Functional correctness, write framing and AAPCS64 ABI preservation of AArch64
`leanvm_verify`, on any host placing its functions. -/
def VerifyCorrect : Prop := ∀ [Host], AllPlaced → VerifyCorrectOn

/-- `VerifyCorrect` with every byte outside the caller's regions, the stack and the tables unmapped. -/
def VerifyConfined : Prop := ∀ [Host], AllPlaced → VerifyConfinedOn

/-- **The end theorems of the AArch64 leanVM machine-code verifier.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined

end VmAsm.Statement.Arm

end
