module

public import Bridge.ProverAsm.Statement.Transcript.Layout
public import Bridge.Elf.Arm.Host
public import Bridge.Elf.Arm.Basic
public import Bridge.Elf.Arm.Data
public import Bridge.Elf.ReadRegions
public import Bridge.Elf.Arm.Spec.Mem
public import Bridge.NativeRustcArm.Rodata.Names
public import Bridge.NativeRustcArm.Code.Common.Program
public import Bridge.NativeRustcArm.Code.Common.Memcpy
public import Bridge.NativeRustcArm.Code.Common.KeccakF
public import Bridge.NativeRustcProverArm.Transcript.Code.New
public import Bridge.NativeRustcProverArm.Transcript.Code.Observe
public import Bridge.NativeRustcProverArm.Transcript.Code.Sample
public import Bridge.NativeRustcProverArm.Transcript.Code.AbsorbNonce

/-!
# End-theorem statements for the AArch64 rustc-compiled prover transcript

Statement-only module: for each entry point of `rustc/transcript.rs` a `Correct` and a `Confined`
statement over `NativeRustcArm.Host`, and the record `Theorems` of all eight. Imports no proof or `Sym`
modules.

Each entry point has its hypotheses on the entry state (`NewHyps`, `ObserveHyps`, `SampleHyps`,
`AbsorbNonceHyps`), the regions it may touch (`newRegions`, ...) and its run (`NewRuns`, ...):
every execution from its entry reaches the return address in X30 (`Returns`), which `RetOutside`
puts outside the code the call runs, with the state at its first argument a state
of the sponge `ProverAsm.Statement.Transcript` names (`seeded`, `observed`, `sampled`,
`nonceBound`). `Correct` is the run from an entry state that meets the hypotheses, and `Confined`
the run from that state with every byte outside the regions unmapped.

The programs are the four entry points ingested from `rustc/asm/transcript-aarch64.s` and the
`keccak_f` and `memcpy` of `NativeRustcArm/Code/Common/`, whose instructions the transcript's
own copies have (`Proofs/lean_prover_asm/ingest/shared.py`).
-/

@[expose] public section

namespace ProverAsm.Statement.Transcript.Arm

open NativeRustc NativeRustcArm NativeRustcProverArm ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- The bytes rustc's assembly holds at the Keccak round-constants label, in the shared functions'
program. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcArm.roundConstantsLabel Common.rodata

/-- Byte length of the Keccak-f[1600] round constants table. -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Stack bytes below its entry SP that `keccak_f` uses. -/
abbrev keccakFCallSize : Nat := 192

/-- Total stack bytes below entry SP used by `transcript_new` and its callees: a 336-byte frame,
then `keccak_f`'s (`memcpy` uses none). -/
abbrev newStackSize : Nat := 336 + keccakFCallSize

/-- Total stack bytes below entry SP used by `transcript_observe` and `keccak_f`: a 48-byte
frame. -/
abbrev observeStackSize : Nat := 48 + keccakFCallSize

/-- Total stack bytes below entry SP used by `transcript_sample` and `keccak_f`: a 32-byte
frame. -/
abbrev sampleStackSize : Nat := 32 + keccakFCallSize

/-- Total stack bytes below entry SP used by `transcript_absorb_nonce` and `keccak_f`: a 32-byte
frame. -/
abbrev absorbNonceStackSize : Nat := 32 + keccakFCallSize

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! NativeRustcArm.roundConstantsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- Non-wrapping byte buffer at `addr` holding `bytes`, disjoint from the entry stack span. -/
def ReadOnlyBuf (m : MachineData) (stackSize : Nat) (addr : BitVec 64) (bytes : List UInt8) : Prop :=
  BytesAt m.dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom m stackSize) stackSize

/-- Non-wrapping mapped buffer of `n` bytes at `addr` that the code writes: disjoint from the entry
stack span and from the round constants. -/
def WritableBuf [Kraken.Labels] (m : MachineData) (stackSize : Nat) (addr : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem addr n ∧ NoWrap addr n ∧
    Apart addr n (stackBottom m stackSize) stackSize ∧
    Apart addr n roundConstsAddr roundConstsSize

/-- The `stateSize` bytes at `addr` are a state of `sponge`. -/
def StateAt (d : DataMem) (addr : BitVec 64) (sponge : Sponge) : Prop :=
  ∃ bytes, StateBytes bytes sponge ∧ BytesAt d addr bytes

/-- The return address of `m` (X30) is outside the placed code of every function of `Fs`: wherever
the program holds one of them, none of its directives is at that address. The machine's program
counter is at a directive of these functions until they return, so a run from an entry that
reaches the return address has left them (`NativeRustcArm.Spec`). A caller's return address lies in
the caller's own code. -/
def RetOutside [NativeRustcArm.Host] (m : MachineData) (Fs : List (List Directive)) : Prop :=
  ∀ F ∈ Fs, ∀ k, Placed F k → ∀ j < F.length, retOf m ≠ NativeRustcArm.Host.addrOf (k + j)

/-- The stack, the return address and the round constants of a call with `stackSize` bytes of
stack that runs the functions `Fs`. -/
structure CallHyps [NativeRustcArm.Host] (m : MachineData) (Fs : List (List Directive))
    (stackSize : Nat) : Prop where
  ret : RetOutside m Fs
  stackOk : StackOk m stackSize
  roundConsts : ReadOnlyBuf m stackSize roundConstsAddr roundConstsBytes

/-- **The return of a call**: at the return address in X30 at entry, `Q` of the final state, every
byte outside `written` and the stack frame below the entry stack pointer as at entry, and the
callee-saved registers and SP kept. -/
def Returns (m : MachineData) (stackSize : Nat) (written : BitVec 64 → Prop)
    (Q : MachineData → Prop) (pc : Int64) (m' : MachineData) : Prop :=
  pc = retOf m ∧ Q m' ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ written p ∨ InRange (stackBottom m stackSize) stackSize p) ∧
    Saved m m'

/-- `m` with every byte outside `regions` unmapped. -/
noncomputable abbrev confine (m : MachineData) (regions : List (BitVec 64 × Nat)) : MachineData :=
  { m with dmem := restrictMemory m.dmem regions }

/-- Every byte outside `regions` is unmapped in `m`. -/
def Unmapped (m : MachineData) (regions : List (BitVec 64 × Nat)) : Prop :=
  ∀ addr, ¬ ReadRegions regions addr → m.dmem.get? addr = none

/-- The code a call of `transcript_new` runs. -/
abbrev newCodes : List (List Directive) :=
  [Transcript.New.code, Common.KeccakF.code, Common.Memcpy.code]

/-- The code a call of `transcript_observe` runs. -/
abbrev observeCodes : List (List Directive) := [Transcript.Observe.code, Common.KeccakF.code]

/-- The code a call of `transcript_sample` runs. -/
abbrev sampleCodes : List (List Directive) := [Transcript.Sample.code, Common.KeccakF.code]

/-- The code a call of `transcript_absorb_nonce` runs. -/
abbrev absorbNonceCodes : List (List Directive) :=
  [Transcript.AbsorbNonce.code, Common.KeccakF.code]

/-! ## `transcript_new(fs, iv, public_input)` -/

/-- The entry state of `transcript_new`: `fs` in X0 writable, the digests at X1 and X2. -/
structure NewHyps [NativeRustcArm.Host] (iv publicInput : Digest256) (m : MachineData) :
    Prop where
  call : CallHyps m newCodes newStackSize
  state : WritableBuf m newStackSize m.regs.X0.toBitVec stateSize
  iv : ReadOnlyBuf m newStackSize m.regs.X1.toBitVec (digestBytes iv)
  publicInput : ReadOnlyBuf m newStackSize m.regs.X2.toBitVec (digestBytes publicInput)

/-- The regions `transcript_new` may touch. -/
abbrev newRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m newStackSize, newStackSize),
    (m.regs.X0.toBitVec, stateSize), (m.regs.X1.toBitVec, digestSize), (m.regs.X2.toBitVec, digestSize),
    (roundConstsAddr, roundConstsSize)]

/-- `transcript_new` returns from `m` with the state at `fs` seeded. -/
def NewRuns [NativeRustcArm.Host] (iv publicInput : Digest256) (m : MachineData) : Prop :=
  Eventually (step1 NativeRustcArm.Host.exe)
    (fun fin ↦ Returns m newStackSize (InRange m.regs.X0.toBitVec stateSize)
      (fun m' ↦ StateAt m'.dmem m.regs.X0.toBitVec (seeded iv publicInput)) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverArm.Transcript.New.entryLabel⟩

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of `transcript_new`. -/
def NewCorrect : Prop :=
  ∀ [NativeRustcArm.Host] {kNew kKeccakF kMemcpy : Nat}
    (_hNew : Placed Transcript.New.code kNew)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (iv publicInput : Digest256) (initState : MachineData)
    (_hyps : NewHyps iv publicInput initState),
    NewRuns iv publicInput initState

/-- `NewCorrect` with every byte outside `newRegions` unmapped. -/
def NewConfined : Prop :=
  ∀ [NativeRustcArm.Host] {kNew kKeccakF kMemcpy : Nat}
    (_hNew : Placed Transcript.New.code kNew)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (iv publicInput : Digest256) (initState : MachineData)
    (_hyps : NewHyps iv publicInput initState),
    Unmapped (confine initState (newRegions initState)) (newRegions initState) ∧
      NewRuns iv publicInput (confine initState (newRegions initState))

/-! ## `transcript_observe(fs, x)` -/

/-- The entry state of `transcript_observe`: a state of `sponge` at X0 with no grind's challenge
waiting, and the scalar `x` at X1, apart from it. -/
structure ObserveHyps [NativeRustcArm.Host] (sponge : Sponge) (x : E) (m : MachineData) :
    Prop where
  call : CallHyps m observeCodes observeStackSize
  state : WritableBuf m observeStackSize m.regs.X0.toBitVec stateSize
  holds : StateAt m.dmem m.regs.X0.toBitVec sponge
  noGround : sponge.ground = none
  scalar : ReadOnlyBuf m observeStackSize m.regs.X1.toBitVec x.toBytes
  apart : Apart m.regs.X0.toBitVec stateSize m.regs.X1.toBitVec scalarSize

/-- The regions `transcript_observe` may touch. -/
abbrev observeRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m observeStackSize, observeStackSize),
    (m.regs.X0.toBitVec, stateSize), (m.regs.X1.toBitVec, scalarSize), (roundConstsAddr, roundConstsSize)]

/-- `transcript_observe` returns from `m` with the state at `fs` having absorbed `x`. -/
def ObserveRuns [NativeRustcArm.Host] (sponge : Sponge) (x : E) (m : MachineData) : Prop :=
  Eventually (step1 NativeRustcArm.Host.exe)
    (fun fin ↦ Returns m observeStackSize (InRange m.regs.X0.toBitVec stateSize)
      (fun m' ↦ StateAt m'.dmem m.regs.X0.toBitVec (observed sponge x)) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverArm.Transcript.Observe.entryLabel⟩

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of
`transcript_observe`. -/
def ObserveCorrect : Prop :=
  ∀ [NativeRustcArm.Host] {kObserve kKeccakF : Nat}
    (_hObserve : Placed Transcript.Observe.code kObserve)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (x : E) (initState : MachineData)
    (_hyps : ObserveHyps sponge x initState),
    ObserveRuns sponge x initState

/-- `ObserveCorrect` with every byte outside `observeRegions` unmapped. -/
def ObserveConfined : Prop :=
  ∀ [NativeRustcArm.Host] {kObserve kKeccakF : Nat}
    (_hObserve : Placed Transcript.Observe.code kObserve)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (x : E) (initState : MachineData)
    (_hyps : ObserveHyps sponge x initState),
    Unmapped (confine initState (observeRegions initState)) (observeRegions initState) ∧
      ObserveRuns sponge x (confine initState (observeRegions initState))

/-! ## `transcript_sample(fs, out)` -/

/-- The entry state of `transcript_sample`: a state of `sponge` at X0, and three writable words at
X1, apart from it. -/
structure SampleHyps [NativeRustcArm.Host] (sponge : Sponge) (m : MachineData) : Prop where
  call : CallHyps m sampleCodes sampleStackSize
  state : WritableBuf m sampleStackSize m.regs.X0.toBitVec stateSize
  holds : StateAt m.dmem m.regs.X0.toBitVec sponge
  out : WritableBuf m sampleStackSize m.regs.X1.toBitVec scalarSize
  apart : Apart m.regs.X0.toBitVec stateSize m.regs.X1.toBitVec scalarSize

/-- The regions `transcript_sample` may touch. -/
abbrev sampleRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m sampleStackSize, sampleStackSize),
    (m.regs.X0.toBitVec, stateSize), (m.regs.X1.toBitVec, scalarSize), (roundConstsAddr, roundConstsSize)]

/-- `transcript_sample` returns from `m` with the challenge at `out` and the state at `fs` the
sponge it leaves. -/
def SampleRuns [NativeRustcArm.Host] (sponge : Sponge) (m : MachineData) : Prop :=
  Eventually (step1 NativeRustcArm.Host.exe)
    (fun fin ↦ Returns m sampleStackSize
      (fun p ↦ InRange m.regs.X0.toBitVec stateSize p ∨ InRange m.regs.X1.toBitVec scalarSize p)
      (fun m' ↦ BytesAt m'.dmem m.regs.X1.toBitVec (sampled sponge).1.toBytes ∧
        StateAt m'.dmem m.regs.X0.toBitVec (sampled sponge).2) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverArm.Transcript.Sample.entryLabel⟩

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of `transcript_sample`. -/
def SampleCorrect : Prop :=
  ∀ [NativeRustcArm.Host] {kSample kKeccakF : Nat}
    (_hSample : Placed Transcript.Sample.code kSample)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (initState : MachineData)
    (_hyps : SampleHyps sponge initState),
    SampleRuns sponge initState

/-- `SampleCorrect` with every byte outside `sampleRegions` unmapped. -/
def SampleConfined : Prop :=
  ∀ [NativeRustcArm.Host] {kSample kKeccakF : Nat}
    (_hSample : Placed Transcript.Sample.code kSample)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (initState : MachineData)
    (_hyps : SampleHyps sponge initState),
    Unmapped (confine initState (sampleRegions initState)) (sampleRegions initState) ∧
      SampleRuns sponge (confine initState (sampleRegions initState))

/-! ## `transcript_absorb_nonce(fs, nonce)` -/

/-- The entry state of `transcript_absorb_nonce`: a state of `sponge` at X0 with no grind's
challenge waiting, and `nonce` in X1. -/
structure AbsorbNonceHyps [NativeRustcArm.Host] (sponge : Sponge) (nonce : UInt64) (m : MachineData)
    : Prop where
  call : CallHyps m absorbNonceCodes absorbNonceStackSize
  state : WritableBuf m absorbNonceStackSize m.regs.X0.toBitVec stateSize
  holds : StateAt m.dmem m.regs.X0.toBitVec sponge
  noGround : sponge.ground = none
  nonce : m.regs.X1 = nonce

/-- The regions `transcript_absorb_nonce` may touch. -/
abbrev absorbNonceRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBottom m absorbNonceStackSize, absorbNonceStackSize),
    (m.regs.X0.toBitVec, stateSize), (roundConstsAddr, roundConstsSize)]

/-- `transcript_absorb_nonce` returns from `m` with the state at `fs` having bound `nonce`. -/
def AbsorbNonceRuns [NativeRustcArm.Host] (sponge : Sponge) (nonce : UInt64) (m : MachineData) :
    Prop :=
  Eventually (step1 NativeRustcArm.Host.exe)
    (fun fin ↦ Returns m absorbNonceStackSize (InRange m.regs.X0.toBitVec stateSize)
      (fun m' ↦ StateAt m'.dmem m.regs.X0.toBitVec (nonceBound sponge nonce)) fin.pc fin.data)
    ⟨m, Kraken.label! NativeRustcProverArm.Transcript.AbsorbNonce.entryLabel⟩

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of
`transcript_absorb_nonce`. -/
def AbsorbNonceCorrect : Prop :=
  ∀ [NativeRustcArm.Host] {kAbsorbNonce kKeccakF : Nat}
    (_hAbsorbNonce : Placed Transcript.AbsorbNonce.code kAbsorbNonce)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (nonce : UInt64) (initState : MachineData)
    (_hyps : AbsorbNonceHyps sponge nonce initState),
    AbsorbNonceRuns sponge nonce initState

/-- `AbsorbNonceCorrect` with every byte outside `absorbNonceRegions` unmapped. -/
def AbsorbNonceConfined : Prop :=
  ∀ [NativeRustcArm.Host] {kAbsorbNonce kKeccakF : Nat}
    (_hAbsorbNonce : Placed Transcript.AbsorbNonce.code kAbsorbNonce)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (sponge : Sponge) (nonce : UInt64) (initState : MachineData)
    (_hyps : AbsorbNonceHyps sponge nonce initState),
    Unmapped (confine initState (absorbNonceRegions initState)) (absorbNonceRegions initState) ∧
      AbsorbNonceRuns sponge nonce (confine initState (absorbNonceRegions initState))

/-- The AArch64 machine-code end theorems of the prover's transcript. -/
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

end ProverAsm.Statement.Transcript.Arm

end
