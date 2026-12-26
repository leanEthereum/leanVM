module

public import Bridge.ProverAsm.Statement.TranscriptTier.SampleVec

/-!
# `sample_vec`'s contract at its call sites

`CallSpec`: `sample_vec` as its callers call it. The statement's `SampleVecPre` leaves open what the code needs and
every call site has: RSP `8` modulo `16` (the loop moves each challenge through the frame with `vmovaps`), `out`'s 24
bytes data memory, `out` and the transcript off the runtime's GOT slots (the call writes both, and `RtPost` keeps the
slots), and `n` below `2^58` (for `n ≥ 384307168202282326` the code reaches `capacity_overflow`). `CallPre` adds them.
`CallPost` is `SampleVecPost` with the hole left alone (`HoleKept`). `sampleVec_spec` (`SampleVec/Run.lean`) proves
`CallSpec`. `ood_sample`'s call supplies `CallPre` from `OodPre` (`Ood.sv_pre`).
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- `SampleVecPre` with what a call site also has: RSP `8` modulo `16`, `n < 2^58`, `out` data memory, and `out` and
the transcript apart from the runtime's GOT slots. -/
def CallPre (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8))
    (h : PsHeap) (m : MachineData) : Prop :=
  SampleVecPre rt N σ sp pf os h m ∧ (rspOf m).toNat % 16 = 8 ∧ (reg m .rdx).toNat < 2 ^ 58 ∧
    GotApart (reg m .rdi) 24 ∧ Mapped m.dmem (reg m .rdi) 24 ∧ GotApart (reg m .rsi) psSize

/-- `SampleVecPost`, and the hole left alone. -/
def CallPost (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8))
    (h : PsHeap) (m m' : MachineData) : Prop :=
  SampleVecPost rt N σ sp pf os h m m' ∧ HoleKept m m'

end

/-- **`sample_vec`'s contract at a call site**, with `N` bytes of stack: it returns as `CallPost`, or stops. -/
def CallSpec [Host] (rt : Runtime) (N : Nat) : Prop :=
  ∀ σ sp pf os h, SpecOrStop (Kraken.label! sampleVecSym) (CallPre rt N σ sp pf os h) (CallPost rt N σ sp pf os h)

end

end ProverAsm.Transcript.X64Tier.SampleVec
