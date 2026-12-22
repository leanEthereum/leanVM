module

public import Bridge.ProverAsm.Statement.Transcript.Layout
public import Bridge.Elf.X64.Basic
public import Bridge.Elf.X64.Data
public import Bridge.Elf.ReadRegions
public import Bridge.Elf.X64.Spec.Got
public import Bridge.NativeRustcX64.Rodata.Names
public import Bridge.NativeRustcX64.Code.Common.Program
public import Bridge.NativeRustcX64.Code.Common.Memcpy
public import Bridge.NativeRustcX64.Code.Common.Memset
public import Bridge.NativeRustcX64.Code.Common.KeccakF
public import Bridge.NativeRustcProverX64.Transcript.Code.New
public import Bridge.NativeRustcProverX64.Transcript.Code.Observe
public import Bridge.NativeRustcProverX64.Transcript.Code.Sample
public import Bridge.NativeRustcProverX64.Transcript.Code.AbsorbNonce

/-!
# End-theorem statements for the x86-64 rustc-compiled prover transcript

Statement-only module: for each entry point of `rustc/transcript.rs` a `Correct` and a `Confined`
statement over Kraken's `Host`, and the record `Theorems` of all eight. Imports no proof or `Sym`
modules.

Each entry point has its hypotheses on the entry state (`NewHyps`, `ObserveHyps`, `SampleHyps`,
`AbsorbNonceHyps`), the regions it may touch (`newRegions`, ...) and its run (`NewRuns`, ...):
every execution from its entry returns (`Returns`) with the state at its first argument a state
of the sponge `ProverAsm.Statement.Transcript` names (`seeded`, `observed`, `sampled`,
`nonceBound`). `Correct` is the run from an entry state that meets the hypotheses, and `Confined`
the run from that state with every byte outside the regions unmapped.

The programs are the four entry points ingested from `rustc/asm/transcript-x86_64.s` and the
`keccak_f`, `memcpy` and `memset` of `NativeRustcX64/Code/Common/`, whose instructions the transcript's
own copies have (`Proofs/lean_prover_asm/ingest/shared.py`).
-/

@[expose] public section

namespace ProverAsm.Statement.Transcript.X64

open NativeRustc NativeRustcX64 NativeRustcProverX64 ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- The bytes rustc's assembly holds at the Keccak round-constants label, in the shared functions'
program. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcX64.roundConstantsLabel Common.rodata

/-- Byte length of the Keccak-f[1600] round constants table. -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Byte length of the x86-64 return address pushed at entry RSP. -/
abbrev retAddrSize : Nat := 8

/-- Byte length of a single 64-bit GOT slot. -/
abbrev gotSlotSize : Nat := 8

/-- Stack bytes below entry RSP that `keccak_f` uses, with its return address. -/
abbrev keccakFCallSize : Nat := 8 + 288

/-- Total stack bytes below entry RSP used by `transcript_new` and its callees: two pushes and a
312-byte frame, then `keccak_f`'s (`memset` and `memcpy` use only their return address). -/
abbrev newStackSize : Nat := 16 + 312 + keccakFCallSize

/-- Total stack bytes below entry RSP used by `transcript_observe` and `keccak_f`: five pushes. -/
abbrev observeStackSize : Nat := 40 + keccakFCallSize

/-- Total stack bytes below entry RSP used by `transcript_sample` and `keccak_f`: three pushes. -/
abbrev sampleStackSize : Nat := 24 + keccakFCallSize

/-- Total stack bytes below entry RSP used by `transcript_absorb_nonce` and `keccak_f`: three
pushes. -/
abbrev absorbNonceStackSize : Nat := 24 + keccakFCallSize

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! NativeRustcX64.roundConstantsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- Non-wrapping byte buffer at `addr` holding `bytes`, disjoint from the entry stack span. -/
def ReadOnlyBuf (m : MachineData) (stackSize : Nat) (addr : BitVec 64) (bytes : List UInt8) : Prop :=
  BytesAt m.dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom m stackSize) (stackSize + retAddrSize)

/-- Non-wrapping mapped buffer of `n` bytes at `addr` that the code writes: disjoint from the entry
stack span and from the round constants. -/
def WritableBuf [Kraken.Labels] (m : MachineData) (stackSize : Nat) (addr : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem addr n ∧ NoWrap addr n ∧
    Apart addr n (stackBottom m stackSize) (stackSize + retAddrSize) ∧
    Apart addr n roundConstsAddr roundConstsSize

/-- The `stateSize` bytes at `addr` are a state of `sponge`. -/
def StateAt (d : DataMem) (addr : BitVec 64) (sponge : Sponge) : Prop :=
  ∃ bytes, StateBytes bytes sponge ∧ BytesAt d addr bytes

/-- The stack, the return address and the round constants of a call with `stackSize` bytes of
stack. -/
structure CallHyps [Kraken.Labels] (m : MachineData) (retAddr : Int64) (stackSize : Nat) : Prop where
  stackOk : StackOk m stackSize
  retAddr : BytesAt m.dmem (rspOf m) (wordBytes (UInt64.ofBitVec retAddr.toBitVec))
  roundConsts : ReadOnlyBuf m stackSize roundConstsAddr roundConstsBytes

/-- **The return of a call**: at the return address with RSP 8 above, `Q` of the final state, every
byte outside `written` and the stack frame below the entry stack pointer as at entry, and the
callee-saved registers, `zmms` and `df` kept. -/
def Returns (m : MachineData) (retAddr : Int64) (stackSize : Nat) (written : BitVec 64 → Prop)
    (Q : MachineData → Prop) (pc : Int64) (m' : MachineData) : Prop :=
  pc = retAddr ∧ rspOf m' = rspOf m + 8#64 ∧ Q m' ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ written p ∨ InRange (stackBottom m stackSize) stackSize p) ∧
    Saved m m' ∧ m'.zmms = m.zmms ∧ m'.df = m.df

/-- `m` with every byte outside `regions` unmapped. -/
noncomputable abbrev confine (m : MachineData) (regions : List (BitVec 64 × Nat)) : MachineData :=
  { m with dmem := restrictMemory m.dmem regions }

/-- Every byte outside `regions` is unmapped in `m`. -/
def Unmapped (m : MachineData) (regions : List (BitVec 64 × Nat)) : Prop :=
  ∀ addr, ¬ ReadRegions regions addr → m.dmem.get? addr = none

/-! ## `transcript_new(fs, iv, public_input)` -/

/-- The entry state of `transcript_new`: `fs` in RDI writable, the digests at RSI and RDX, the GOT
slots of `memset` and `memcpy`. -/
structure NewHyps [Kraken.Labels] (iv publicInput : Digest256) (m : MachineData) (retAddr : Int64) :
    Prop where
  call : CallHyps m retAddr newStackSize
  state : WritableBuf m newStackSize (reg m .rdi) stateSize
  iv : ReadOnlyBuf m newStackSize (reg m .rsi) (digestBytes iv)
  publicInput : ReadOnlyBuf m newStackSize (reg m .rdx) (digestBytes publicInput)
  gotSlots : GotAt m newStackSize [(reg m .rdi, stateSize)] ["memset", "memcpy"]

/-- The regions `transcript_new` may touch. -/
abbrev newRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m newStackSize, newStackSize + retAddrSize),
    (reg m .rdi, stateSize), (reg m .rsi, digestSize), (reg m .rdx, digestSize),
    (roundConstsAddr, roundConstsSize),
    (gotAddr "memset", gotSlotSize), (gotAddr "memcpy", gotSlotSize)]

/-- `transcript_new` returns from `m` with the state at `fs` seeded. -/
def NewRuns [Host] (iv publicInput : Digest256) (m : MachineData) (retAddr : Int64) : Prop :=
  Eventually (step1 Host.exe)
    (fun fin ↦ Returns m retAddr newStackSize (InRange (reg m .rdi) stateSize)
      (fun m' ↦ StateAt m'.dmem (reg m .rdi) (seeded iv publicInput)) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverX64.Transcript.New.entryLabel⟩

/-- Functional correctness, write framing, and System V ABI preservation of `transcript_new`. -/
def NewCorrect : Prop :=
  ∀ [Host] {kNew kKeccakF kMemcpy kMemset : Nat}
    (_hNew : Placed Transcript.New.code kNew)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (iv publicInput : Digest256) (initState : MachineData) (retAddr : Int64)
    (_hyps : NewHyps iv publicInput initState retAddr),
    NewRuns iv publicInput initState retAddr

/-- `NewCorrect` with every byte outside `newRegions` unmapped. -/
def NewConfined : Prop :=
  ∀ [Host] {kNew kKeccakF kMemcpy kMemset : Nat}
    (_hNew : Placed Transcript.New.code kNew)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (iv publicInput : Digest256) (initState : MachineData) (retAddr : Int64)
    (_hyps : NewHyps iv publicInput initState retAddr),
    Unmapped (confine initState (newRegions initState)) (newRegions initState) ∧
      NewRuns iv publicInput (confine initState (newRegions initState)) retAddr

/-! ## `transcript_observe(fs, x)` -/

/-- The entry state of `transcript_observe`: a state of `sponge` at RDI with no grind's challenge
waiting, and the scalar `x` at RSI, apart from it. -/
structure ObserveHyps [Kraken.Labels] (sponge : Sponge) (x : E) (m : MachineData) (retAddr : Int64) :
    Prop where
  call : CallHyps m retAddr observeStackSize
  state : WritableBuf m observeStackSize (reg m .rdi) stateSize
  holds : StateAt m.dmem (reg m .rdi) sponge
  noGround : sponge.ground = none
  scalar : ReadOnlyBuf m observeStackSize (reg m .rsi) x.toBytes
  apart : Apart (reg m .rdi) stateSize (reg m .rsi) scalarSize

/-- The regions `transcript_observe` may touch. -/
abbrev observeRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m observeStackSize, observeStackSize + retAddrSize),
    (reg m .rdi, stateSize), (reg m .rsi, scalarSize), (roundConstsAddr, roundConstsSize)]

/-- `transcript_observe` returns from `m` with the state at `fs` having absorbed `x`. -/
def ObserveRuns [Host] (sponge : Sponge) (x : E) (m : MachineData) (retAddr : Int64) : Prop :=
  Eventually (step1 Host.exe)
    (fun fin ↦ Returns m retAddr observeStackSize (InRange (reg m .rdi) stateSize)
      (fun m' ↦ StateAt m'.dmem (reg m .rdi) (observed sponge x)) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverX64.Transcript.Observe.entryLabel⟩

/-- Functional correctness, write framing, and System V ABI preservation of
`transcript_observe`. -/
def ObserveCorrect : Prop :=
  ∀ [Host] {kObserve kKeccakF : Nat}
    (_hObserve : Placed Transcript.Observe.code kObserve)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (x : E) (initState : MachineData) (retAddr : Int64)
    (_hyps : ObserveHyps sponge x initState retAddr),
    ObserveRuns sponge x initState retAddr

/-- `ObserveCorrect` with every byte outside `observeRegions` unmapped. -/
def ObserveConfined : Prop :=
  ∀ [Host] {kObserve kKeccakF : Nat}
    (_hObserve : Placed Transcript.Observe.code kObserve)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (x : E) (initState : MachineData) (retAddr : Int64)
    (_hyps : ObserveHyps sponge x initState retAddr),
    Unmapped (confine initState (observeRegions initState)) (observeRegions initState) ∧
      ObserveRuns sponge x (confine initState (observeRegions initState)) retAddr

/-! ## `transcript_sample(fs, out)` -/

/-- The entry state of `transcript_sample`: a state of `sponge` at RDI, and three writable words at
RSI, apart from it. -/
structure SampleHyps [Kraken.Labels] (sponge : Sponge) (m : MachineData) (retAddr : Int64) : Prop where
  call : CallHyps m retAddr sampleStackSize
  state : WritableBuf m sampleStackSize (reg m .rdi) stateSize
  holds : StateAt m.dmem (reg m .rdi) sponge
  out : WritableBuf m sampleStackSize (reg m .rsi) scalarSize
  apart : Apart (reg m .rdi) stateSize (reg m .rsi) scalarSize

/-- The regions `transcript_sample` may touch. -/
abbrev sampleRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m sampleStackSize, sampleStackSize + retAddrSize),
    (reg m .rdi, stateSize), (reg m .rsi, scalarSize), (roundConstsAddr, roundConstsSize)]

/-- `transcript_sample` returns from `m` with the challenge at `out` and the state at `fs` the
sponge it leaves. -/
def SampleRuns [Host] (sponge : Sponge) (m : MachineData) (retAddr : Int64) : Prop :=
  Eventually (step1 Host.exe)
    (fun fin ↦ Returns m retAddr sampleStackSize
      (fun p ↦ InRange (reg m .rdi) stateSize p ∨ InRange (reg m .rsi) scalarSize p)
      (fun m' ↦ BytesAt m'.dmem (reg m .rsi) (sampled sponge).1.toBytes ∧
        StateAt m'.dmem (reg m .rdi) (sampled sponge).2) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverX64.Transcript.Sample.entryLabel⟩

/-- Functional correctness, write framing, and System V ABI preservation of `transcript_sample`. -/
def SampleCorrect : Prop :=
  ∀ [Host] {kSample kKeccakF : Nat}
    (_hSample : Placed Transcript.Sample.code kSample)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (initState : MachineData) (retAddr : Int64)
    (_hyps : SampleHyps sponge initState retAddr),
    SampleRuns sponge initState retAddr

/-- `SampleCorrect` with every byte outside `sampleRegions` unmapped. -/
def SampleConfined : Prop :=
  ∀ [Host] {kSample kKeccakF : Nat}
    (_hSample : Placed Transcript.Sample.code kSample)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (initState : MachineData) (retAddr : Int64)
    (_hyps : SampleHyps sponge initState retAddr),
    Unmapped (confine initState (sampleRegions initState)) (sampleRegions initState) ∧
      SampleRuns sponge (confine initState (sampleRegions initState)) retAddr

/-! ## `transcript_absorb_nonce(fs, nonce)` -/

/-- The entry state of `transcript_absorb_nonce`: a state of `sponge` at RDI with no grind's
challenge waiting, and `nonce` in RSI. -/
structure AbsorbNonceHyps [Kraken.Labels] (sponge : Sponge) (nonce : UInt64) (m : MachineData)
    (retAddr : Int64) : Prop where
  call : CallHyps m retAddr absorbNonceStackSize
  state : WritableBuf m absorbNonceStackSize (reg m .rdi) stateSize
  holds : StateAt m.dmem (reg m .rdi) sponge
  noGround : sponge.ground = none
  nonce : reg m .rsi = nonce.toBitVec

/-- The regions `transcript_absorb_nonce` may touch. -/
abbrev absorbNonceRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m absorbNonceStackSize, absorbNonceStackSize + retAddrSize),
    (reg m .rdi, stateSize), (roundConstsAddr, roundConstsSize)]

/-- `transcript_absorb_nonce` returns from `m` with the state at `fs` having bound `nonce`. -/
def AbsorbNonceRuns [Host] (sponge : Sponge) (nonce : UInt64) (m : MachineData) (retAddr : Int64) :
    Prop :=
  Eventually (step1 Host.exe)
    (fun fin ↦ Returns m retAddr absorbNonceStackSize (InRange (reg m .rdi) stateSize)
      (fun m' ↦ StateAt m'.dmem (reg m .rdi) (nonceBound sponge nonce)) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverX64.Transcript.AbsorbNonce.entryLabel⟩

/-- Functional correctness, write framing, and System V ABI preservation of
`transcript_absorb_nonce`. -/
def AbsorbNonceCorrect : Prop :=
  ∀ [Host] {kAbsorbNonce kKeccakF : Nat}
    (_hAbsorbNonce : Placed Transcript.AbsorbNonce.code kAbsorbNonce)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (nonce : UInt64) (initState : MachineData) (retAddr : Int64)
    (_hyps : AbsorbNonceHyps sponge nonce initState retAddr),
    AbsorbNonceRuns sponge nonce initState retAddr

/-- `AbsorbNonceCorrect` with every byte outside `absorbNonceRegions` unmapped. -/
def AbsorbNonceConfined : Prop :=
  ∀ [Host] {kAbsorbNonce kKeccakF : Nat}
    (_hAbsorbNonce : Placed Transcript.AbsorbNonce.code kAbsorbNonce)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (nonce : UInt64) (initState : MachineData) (retAddr : Int64)
    (_hyps : AbsorbNonceHyps sponge nonce initState retAddr),
    Unmapped (confine initState (absorbNonceRegions initState)) (absorbNonceRegions initState) ∧
      AbsorbNonceRuns sponge nonce (confine initState (absorbNonceRegions initState)) retAddr

/-- The x86-64 machine-code end theorems of the prover's transcript. -/
structure Theorems : Prop where
  /-- `transcript_new` seeds the state. -/
  newCorrect : NewCorrect
  /-- `transcript_new` within its declared memory. -/
  newConfined : NewConfined
  /-- `transcript_observe` absorbs a scalar. -/
  observeCorrect : ObserveCorrect
  /-- `transcript_observe` within its declared memory. -/
  observeConfined : ObserveConfined
  /-- `transcript_sample` draws a challenge. -/
  sampleCorrect : SampleCorrect
  /-- `transcript_sample` within its declared memory. -/
  sampleConfined : SampleConfined
  /-- `transcript_absorb_nonce` binds a grinding nonce. -/
  absorbNonceCorrect : AbsorbNonceCorrect
  /-- `transcript_absorb_nonce` within its declared memory. -/
  absorbNonceConfined : AbsorbNonceConfined

end ProverAsm.Statement.Transcript.X64

end
