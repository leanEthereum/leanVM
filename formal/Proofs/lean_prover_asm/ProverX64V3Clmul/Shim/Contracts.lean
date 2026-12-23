module

public import ProverAsm.Model.End.Entry
public import Bridge.ProverAsm.Statement.Prove

/-!
# `leanvm_prover_prove`'s callees and entry, as hypotheses

The entry (`ProverX64V3Clmul.Prove.LeanvmProverProve.code`) calls `start`, `cpu::prove`, the drop
glue of `isa::program::Program`, and the runtime's `free` and `memcpy` (through their GOT slots),
and dispatches on `cpu::prove`'s error through a jump table (`.LJTI32_0`). This module states the
contracts the walk (`Shim/Main.lean`) takes of them:

* `StartSpec`: `start(res, input, output)` returns `StartPost` (`ProverAsm.Model.End`) in the
  296-byte slot `res`, the output's `length` and `fault_pc` zeroed, or the run stops on an allocation
  failure (`SpecOrAlloc`). It writes the slot and the two words, and gives the runtime nothing
  (`RtPostW`).
* `CpuProveSpec`: `cpu::prove(res, &program, witness, len, &public, rate)` on a `Program` at RSI
  (`ProgramRepr.programAt`), the witness slice and the public input returns `CpuProvePost` in the
  slot, every live block still live (`KeepsLive`), or stops on an allocation failure.
* `ProgramDropSpec`: the drop glue of a `Program` gives its blocks back to the runtime. It reads the
  hint map's jump table (`HintsJtAt`).
* `JumpTableAt`: the five `i32` of `.LJTI32_0` hold the offsets of the error variants' blocks from
  the table, as the linker writes them for the code placed at `k`.
* `EntryHyp`: the entry state: the input spelling `x`, the output, the stack (the 912-byte frame
  and the callees' `S` bytes below it), RSP's alignment, the runtime's state `σ₀`, the GOT slots
  off the stack, and the input, the output, its buffer, the stack and the runtime's memory apart.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-! ## The callees' labels -/

/-- `leanvm_prover_pin::start`. -/
def startLabel : Label := "_RNvCs4d0hOShpCcT_17leanvm_prover_pin5start"

/-- `lean_vm_core::cpu::prove`. -/
def cpuProveLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5prove"

/-- `core::ptr::drop_glue::<isa::program::Program>`. -/
def dropProgramLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCsd8h9mZOP97a_3isa7program7ProgramECs4d0hOShpCcT_17leanvm_prover_pin"

/-- The jump table of `cpu::prove`'s error variants. -/
def jumpTableLabel : Label := ".LJTI32_0"

/-! ## Contracts -/

/-- **A contract whose run may stop on an allocation failure**: from `entry`, in any state `m`
satisfying `P`, the machine inevitably returns as in `Spec` or reaches an allocation failure's
entry (`AtAllocFailure`). -/
def SpecOrAlloc [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AtAllocFailure st)
    ⟨m, entry⟩

/-- The return of a call into the runtime that writes the caller's memory `W`: `RtPost` with `W`,
the runtime owning afterwards only what it owned or what was not data memory (none of `W`). -/
def RtPostW [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (W : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  RtPost rt S σ σ' W m m' ∧ ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone

/-- The caller's objects `L` (address, byte count) are data memory, do not wrap around, and are
apart from the runtime's memory and from the call's stack. -/
def CallerObjs [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat)
    (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ q ∈ L, Mapped m.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧
    ∀ i < q.2, ¬ σ.own (q.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (q.1 + BitVec.ofNat 64 i)

/-- `start(res, input, output)`'s precondition (RDI, RSI, RDX): the runtime's, the input spelling
`x` in `R`, the output naming the buffer `buf` of `cap` bytes, the 296-byte slot, the input, the
output's struct and the slot apart from each other, from the runtime's memory and from the call's
stack. -/
def StartPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : Input)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop :=
  let res := reg m .rdi; let outp := reg m .rdx
  RtPre rt S σ m ∧ m.df = false ∧ InputAt R m.dmem (reg m .rsi) x ∧ OutputAt m.dmem outp buf cap 1 ∧
    CallerObjs σ m S [(res, 296), (outp, 32)] ∧ Apart res 296 outp 32 ∧
    (∀ p, R p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange res 296 p ∧ ¬ InRange outp 32 p)

/-- `start`'s postcondition: the runtime from `σ` to some `σ'`, memory changed in the slot and the
output's `length` and `fault_pc` (both `0`), `StartPost`. -/
def StartPostM [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (x : Input) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let outp := reg m .rdx
  ∃ σ', RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (at' outp 16) 16 p) m m' ∧
    m'.df = false ∧ OutputWritten m'.dmem outp 0 0 ∧ StartPost PR x outp res σ m σ' m'.dmem

/-- **`start`'s contract.** -/
def StartSpec [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x R buf cap, SpecOrAlloc (Kraken.label! startLabel) (StartPre rt S σ x R buf cap)
    (StartPostM PR rt S σ x)

/-- **The witness slice in the blocks `wbl`**: in any memory that agrees with `d` on the bytes of
`wbl`, the slice at `ptr` holds `ws` (its elements and their heaps lie in `wbl`). -/
def WitnessIn (PR : ProgramRepr) (d : DataMem) (ptr : Nat) (ws : List (String × List (List LeanVM.Parameters.E)))
    (wbl : List HeapBlock) : Prop :=
  ∀ d' : DataMem, (∀ b ∈ wbl, ∀ i < b.2,
    d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    SliceAt 48 8 PR.witnessElem d' ptr ws

/-- `cpu::prove(res, &program, witness, len, &public, rate)`'s precondition (RDI, RSI, RDX, RCX,
R8, R9) for the input `x`: the runtime's, a `Program` holding `program` at RSI, its blocks `bl`
live and off the call's stack, the witness slice of `program`'s witness in blocks off the call's
stack (`WitnessIn`), the public input `x.input`, the rate `ρ`; the slot, the program and the public
input apart from the runtime's memory and the call's stack, the slot from the runtime's GOT slots.
-/
def CpuProvePre [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat)
    (m : MachineData) : Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let pi := reg m .r8
  RtPre rt S σ m ∧ m.df = false ∧ PR.programAt m.dmem pa program bl ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
    (∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness ∧
    (∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      ∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    (reg m .rcx).toNat = program.decoded.witness.length ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧ (reg m .r9).toNat = ρ ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (pi, 48)] ∧ GotApart res 296

/-- `cpu::prove`'s postcondition: the runtime from `σ` to some `σ'`, every live block still live,
memory changed in the slot, `CpuProvePost`. -/
def CpuProvePostM [Kraken.Labels] {Trace Block : Type} (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (S : Nat) (σ : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  ∃ σ', RtPostW rt S σ σ' (InRange res 296) m m' ∧ m'.df = false ∧ KeepsLive σ σ' ∧
    CpuProvePost C x program ρ res σ m σ' m'.dmem

/-- **`cpu::prove`'s contract** on the input `x`. -/
def CpuProveSpec [Host] {Trace Block : Type} (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl ρ, SpecOrAlloc (Kraken.label! cpuProveLabel) (CpuProvePre PR rt S σ x program bl ρ)
    (CpuProvePostM C rt S σ x program ρ)

/-- `core::ptr::drop_glue::<HashMap<u32, Vec<RHint>>>`'s jump table on an `RHint`'s tag. -/
def hintsJtLabel : Label := ".LJTI11_0"

/-- The jump table's targets, by tag: `AllocArm` (4), `WitnessStack` and `WitnessHeap` (6, 7) to
the `Vec` at byte `16`'s free, `Print` (15) to the `String` at byte `8`'s, the rest to the next
`RHint`. -/
def hintsJtTargets : List Label :=
  let next := ".LIsaRHintHashMap_11"; let at16 := ".LIsaRHintHashMap_9"
  [next, next, next, next, at16, next, at16, at16, next, next, next, next, next, next, next,
    ".LIsaRHintHashMap_8"]

/-- **The hint map's jump table**: data memory at `.LJTI11_0`, 64 bytes not wrapping around, its
`j`th `i32` the offset of target `j`'s address from the table. -/
def HintsJtAt [Kraken.Labels] (d : DataMem) : Prop :=
  let t := (Kraken.label! hintsJtLabel).toBitVec
  Mapped d t 64 ∧ NoWrap t 64 ∧ ∀ j (h : j < 16), ∃ v : BitVec 32,
    BytesAt d (t + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
    t + v.signExtend 64 = (Kraken.label! hintsJtTargets[j]).toBitVec

/-- The drop glue of a `Program` at RDI holding `p` with its blocks `bl`, live: the runtime's
precondition; the 216 bytes and the hint map's jump table (`HintsJtAt`) apart from its memory, its
GOT slots and the call's stack; no byte of the blocks in either or on the call's stack. -/
def ProgramDropPre [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let jt := (Kraken.label! hintsJtLabel).toBitVec
  RtPre rt S σ m ∧ m.df = false ∧ PR.programAt m.dmem (reg m .rdi) p bl ∧ bl.Nodup ∧
    (∀ b ∈ bl, b ∈ σ.live) ∧ CallerObjs σ m S [(reg m .rdi, 216), (jt, 64)] ∧
    HintsJtAt m.dmem ∧ Apart (reg m .rdi) 216 jt 64 ∧ GotApart (reg m .rdi) 216 ∧ GotApart jt 64 ∧
    ∀ b ∈ bl, ∀ i < b.2, ¬ InRange (reg m .rdi) 216 (b.1 + BitVec.ofNat 64 i) ∧
      ¬ InRange jt 64 (b.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)

/-- **The drop glue's contract**: the runtime takes the program's blocks back. -/
def ProgramDropSpec [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p bl, Spec (Kraken.label! dropProgramLabel) (ProgramDropPre PR rt S σ p bl)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun a ↦ ∃ b ∈ bl, InRange b.1 b.2 a) m m') ∧
      m'.df = false)

/-! ## The jump table -/

/-- The directives of the error variants' blocks, the jump table's targets in its order:
`InvalidRate`, `Execution`, `UnconstrainedReads`, `WitnessOutOfRange`, `GrindFailed`. -/
def jumpTargets : List Nat := [87, 177, 171, 174, 168]

/-- **The jump table** in `d`: data memory at `.LJTI32_0`, 20 bytes not wrapping around, its `j`th
`i32` the offset of target `j`'s address (the code placed at `k`) from the table. -/
def JumpTableAt [Host] (d : DataMem) (k : Nat) : Prop :=
  let t := (Kraken.label! jumpTableLabel).toBitVec
  Mapped d t 20 ∧ NoWrap t 20 ∧ ∀ j (h : j < 5), ∃ v : BitVec 32,
    BytesAt d (t + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
    t + v.signExtend 64 = (Host.addrOf (k + jumpTargets[j])).toBitVec

/-! ## The entry -/

/-- The entry's frame: six pushes, 856 bytes, and the return address of its calls. -/
abbrev frameSize : Nat := 912

/-- **A call of the entry**: its code at `k`, its entry state `m0`, the runtime `rt` at `σ₀`, the
callees' stack `S`, the output's buffer `buf` of `cap` bytes. -/
structure Ctx where
  k : Nat
  m0 : MachineData
  rt : Runtime
  S : Nat
  σ₀ : RtState
  buf : BitVec 64
  cap : Nat

namespace Ctx

/-- The input's address. -/
def inp (c : Ctx) : BitVec 64 := reg c.m0 .rdi

/-- The output's address. -/
def outp (c : Ctx) : BitVec 64 := reg c.m0 .rsi

/-- The frame's base, RSP at the entry's calls. -/
def base (c : Ctx) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The callees' stack, the `S` bytes below the frame. -/
def Below (c : Ctx) (a : BitVec 64) : Prop := InRange (c.base - BitVec.ofNat 64 c.S) c.S a

/-- The jump table's address. -/
def jt [Kraken.Labels] (_c : Ctx) : BitVec 64 := (Kraken.label! jumpTableLabel).toBitVec

/-- The hint map drop's jump table's address. -/
def hjt [Kraken.Labels] (_c : Ctx) : BitVec 64 := (Kraken.label! hintsJtLabel).toBitVec

/-- **The entry's objects**: the stack (the callees', the frame, the return address), the input's
192 bytes, the output's 32, the jump table's 20, the buffer. -/
def objs [Kraken.Labels] (c : Ctx) : List (BitVec 64 × Nat) :=
  [(c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8), (c.inp, 192), (c.outp, 32), (c.jt, 20),
    (c.buf, c.cap)]

end Ctx

/-- **The entry state**, `leanvm_prover_prove(input, output)` called with the input spelling `x` in
`R` and the output naming the buffer: the stack holds the frame and the callees' `S` bytes below
it, RSP 8 off a multiple of 16 (the ABI's), the runtime at `σ₀`, the direction flag clear, the jump
tables of the entry and of the hint map's drop placed; the entry's objects (`Ctx.objs`) do not wrap around, are apart, none of the runtime's
memory nor of its GOT slots; the input's areas `R` apart from the output, the buffer, the stack and
the runtime's memory. -/
structure EntryHyp [Host] (c : Ctx) (x : Input) (R : BitVec 64 → Prop) : Prop where
  input : InputAt R c.m0.dmem c.inp x
  output : OutputAt c.m0.dmem c.outp c.buf c.cap 1
  stack : StackOk c.m0 (frameSize + c.S)
  align : (rspOf c.m0).toNat % 16 = 8
  rt : RtPre c.rt c.S c.σ₀ c.m0
  df : c.m0.df = false
  jt : JumpTableAt c.m0.dmem c.k
  noWrap : ∀ o ∈ c.objs, NoWrap o.1 o.2
  apart : c.objs.Pairwise fun o o' ↦ Apart o.1 o.2 o'.1 o'.2
  notOwn : ∀ o ∈ c.objs, ∀ i < o.2, ¬ c.σ₀.own (o.1 + BitVec.ofNat 64 i)
  gotApart : ∀ o ∈ c.objs, GotApart o.1 o.2
  /-- The hint map drop's jump table `.LJTI11_0` placed, apart from the entry's objects, none of
  the runtime's memory nor of its GOT slots. -/
  hintsJt : HintsJtAt c.m0.dmem
  hintsJtApart : ∀ o ∈ c.objs, Apart o.1 o.2 c.hjt 64
  hintsJtOwn : ∀ i < 64, ¬ c.σ₀.own (c.hjt + BitVec.ofNat 64 i)
  hintsJtGot : GotApart c.hjt 64
  areas : ∀ p, R p → ¬ InRange c.outp 32 p ∧ ¬ InRange c.buf c.cap p ∧
    ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p ∧ ¬ c.σ₀.own p

end

end ProverX64V3Clmul.Shim
