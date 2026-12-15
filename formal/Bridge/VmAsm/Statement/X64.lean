module

public import Spec.Verifier.Lib
public import Bridge.VmAsm.Statement.Sizes
public import Bridge.VmAsm.Statement.FunctionsX64
public import Bridge.NativeVm.Entry
public import Bridge.NativeVm.Model.Program.Prepare
public import Bridge.Elf.X64.Basic
public import Bridge.Elf.X64.Data
public import Bridge.Elf.ReadRegions
public import Bridge.Elf.X64.Spec.Mem
public import Bridge.Elf.X64.Spec.Got
public import Bridge.NativeRustcVmX64.Code.Vm
public import Bridge.NativeRustcVmX64.Rodata.Names

/-!
# End-theorem statements for the x86-64 rustc-compiled leanVM verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined` and `Theorems` for the x86-64
`leanvm_verify` assembly over Kraken's `Host`. Imports no proof or `Sym` module. `VmAsm.X64`
proves `VmAsm.X64.theorems_hold : Theorems` under Lean's three standard axioms.

`leanvm_verify(ctx)` reads ten context words at `ctx` (RDI; `NativeVm.Entry.ContextAt`): the
proof's address and byte count, the prepared program's address and word count, the public input's
four words, the working area's address and word count. The caller's contract is
`NativeVm.Entry.EntryPre`: the context and the three areas readable, apart from each other where the
verifier writes, none wrapping around the address space, and the proof's bytes ending below `2^64`.
The program's words are `NativeVm.Model.prepare bytecode`, the bytecode prepared once (its
Fiat-Shamir IV, its count and its blocks). RAX is `0` when the verifier's own entry checks fail
(the counts below `2^32` and the working area at least `workWords` words, `CountsOk`; the working
area and the program nonzero and 8-byte aligned, and the proof nonzero unless empty, `AreasOk`),
and otherwise `1` exactly when `verifyWith`, the statement's verifier, accepts the proof's bytes for
the bytecode and the public input.
-/

@[expose] public section

namespace VmAsm.Statement.X64

open NativeRustc NativeRustcX64 VmAsm.Statement
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

/-- Byte length of the x86-64 return address pushed at entry RSP. -/
abbrev retAddrSize : Nat := 8

/-- Byte length of a single 64-bit GOT slot. -/
abbrev gotSlotSize : Nat := 8

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- The context's address: RDI. -/
abbrev ctxOf (m : MachineData) : UInt64 := UInt64.ofBitVec (reg m .rdi)

/-- The bytes rustc's assembly holds at a read-only table's label, in the leanVM program. -/
abbrev tableBytes (l : Label) : List UInt8 := tableAt l NativeRustcVmX64.Vm.rodata

/-- The read-only tables: each table's address (its label's) and byte length. -/
abbrev tableRegions [Labels] : List (BitVec 64 × Nat) :=
  NativeRustcVmX64.tableLabels.map fun l ↦ ((label l).toBitVec, (tableBytes l).length)

/-- The caller's regions: the context's words, the proof's `L` bytes, the program's `n` words and
the working area over its count. -/
abbrev callerRegions (ctx : UInt64) (a : NativeVm.Entry.Areas) (L n : Nat) :
    List (BitVec 64 × Nat) :=
  [(ctx.toBitVec, 8 * ctxWords), (a.proof.toBitVec, L), (a.program.toBitVec, 8 * n),
    (a.work.toBitVec, 8 * a.workCount.toNat)]

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span (the frame
and the return address). -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState leanvmStackSizeX64)
      (leanvmStackSizeX64 + retAddrSize)

/-- The verdict `leanvm_verify` must return: `0` when its entry checks fail, else `1` exactly
when `verifyWith` accepts the proof's bytes for the bytecode and the public input. -/
noncomputable def verdict (a : NativeVm.Entry.Areas) (bytes : List UInt8) (bytecode : List UInt64)
    (pub : Vector UInt64 4) : BitVec 64 :=
  open Classical in
  if NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
      NativeVm.Entry.AreasOk a bytes.length then
    (if Id.run (verifyWith (m := Id) keccakF1600 (bytecode.map K.ofLane) pub bytes) then 1 else 0)
  else 0

/-- The premises of `leanvm_verify`'s theorems on a host and an entry state: the caller's
contract (`EntryPre`) for the context at RDI with the program area holding
`NativeVm.Model.prepare bytecode`; the ABI stack and the return address; the read-only tables at
their labels; the caller's regions apart from the stack and the tables; the `memcpy` and
`memset` GOT slots. -/
structure Pre [Labels] (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) (retAddr : Int64) : Prop where
  entry : NativeVm.Entry.EntryPre initState.dmem (ctxOf initState) a bytes
    (NativeVm.Model.prepare bytecode) pub
  bytecodeLen : bytecode.length < 2 ^ 64
  stackOk : StackOk initState leanvmStackSizeX64
  retAddrAt : BytesAt initState.dmem (rspOf initState)
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec))
  tables : ∀ l ∈ NativeRustcVmX64.tableLabels,
    ReadOnlyBuf initState.dmem (label l).toBitVec (tableBytes l) initState
  callerApart : ∀ r ∈ callerRegions (ctxOf initState) a bytes.length
      (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
    Apart r.1 r.2 (stackBottom initState leanvmStackSizeX64) (leanvmStackSizeX64 + retAddrSize) ∧
      ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2
  gotSlots : GotAt initState leanvmStackSizeX64
    (callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
      tableRegions) ["memcpy", "memset"]

/-- The regions `leanvm_verify` may read: the caller's, the stack frame and the return address,
the tables, the two GOT slots. -/
abbrev allowedRegions [Labels] (bytes : List UInt8) (bytecode : List UInt64)
    (a : NativeVm.Entry.Areas) (initState : MachineData) : List (BitVec 64 × Nat) :=
  callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
    (stackBottom initState leanvmStackSizeX64, leanvmStackSizeX64 + retAddrSize) ::
      (tableRegions ++ [(gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)])

/-- What `leanvm_verify` does from `initState`: it returns to `retAddr` with the return address
popped, RAX the verdict, no byte changed outside the working area's `workWords` words and the
stack frame, the callee-saved registers and mapped memory kept, the vector registers and the
direction flag unchanged. -/
def Returns [Host] (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) (retAddr : Int64) : Prop :=
  Eventually (step1 Host.exe)
    (fun finalState ↦
      finalState.pc = retAddr ∧
      rspOf finalState.data = rspOf initState + 8#64 ∧
      reg finalState.data .rax = verdict a bytes bytecode pub ∧
      SameOutside initState.dmem finalState.data.dmem (fun p ↦
        InRange a.work.toBitVec (8 * workWords) p ∨
          InRange (stackBottom initState leanvmStackSizeX64) leanvmStackSizeX64 p) ∧
      Saved initState finalState.data ∧
      finalState.data.zmms = initState.zmms ∧
      finalState.data.df = initState.df)
    ⟨initState, label NativeRustcVmX64.Vm.LeanvmVerify.entryLabel⟩

/-- The conclusion of `VerifyCorrect` on the host `Host`, without its placement hypothesis. -/
def VerifyCorrectOn [Host] : Prop :=
  ∀ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) (retAddr : Int64),
    Pre bytes bytecode pub a initState retAddr →
    Returns bytes bytecode pub a initState retAddr

/-- The conclusion of `VerifyConfined` on the host `Host`, without its placement hypothesis. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) (retAddr : Int64),
    Pre bytes bytecode pub a initState retAddr →
    let allowed := allowedRegions bytes bytecode a initState
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowed }
    (∀ addr, ¬ ReadRegions allowed addr → confinedState.dmem.get? addr = none) ∧
    Returns bytes bytecode pub a confinedState retAddr

/-- Functional correctness, write framing and System V ABI preservation of x86-64
`leanvm_verify`, on any host placing its 130 functions. -/
def VerifyCorrect : Prop := ∀ [Host], AllPlaced → VerifyCorrectOn

/-- `VerifyCorrect` with every byte outside the caller's regions, the stack, the tables and the
GOT slots unmapped. -/
def VerifyConfined : Prop := ∀ [Host], AllPlaced → VerifyConfinedOn

/-- **The end theorems of the x86-64 leanVM machine-code verifier.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined

end VmAsm.Statement.X64

end
