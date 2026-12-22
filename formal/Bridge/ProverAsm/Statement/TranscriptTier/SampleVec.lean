module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Stages

/-!
# `ProverState::sample_vec`'s contract in the pinned prover

`ProverState::sample_vec(out, ps, n)` (RDI, RSI, RDX): `n` challenges drawn one after the other
(`Commit.X64.sampledN`), in a `Vec<F192>` at `out` in a new block (none for `n = 0`), the only live
block it adds; the proof and the openings unchanged (`SampleVecSpec`). It calls `duplex` and
`malloc`, so it may stop. Apart from `Contracts.lean`, whose importers open `ProverAsm.Runtime`
inside `ProverAsm.Statement`, so that `Stages`' `WordAt` (this module's `VecEAt`'s) would clash
with the runtime's there.
-/

namespace ProverAsm.Statement.TranscriptTier

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-- `ProverState::sample_vec`'s symbol. -/
def sampleVecSym : Label :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState10sample_vec"

section
variable [Kraken.Labels]

/-- `sample_vec(out, ps, n)`'s precondition, with `N` bytes of stack: the runtime's, the
transcript at RSI, the round constants, `out`'s 24 bytes apart from the stack, the transcript and
its blocks and not the runtime's, `n` below `2^59`. -/
def SampleVecPre (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8)
    (os : List (List UInt8)) (h : PsHeap) (m : MachineData) : Prop :=
  RtPre rt N σ m ∧ m.df = false ∧ TranscriptTier.ProverStateAt σ m.dmem (reg m .rsi) sp pf os h ∧ RcAt m.dmem ∧
    (reg m .rdx).toNat < 2 ^ 59 ∧
    Disjoint (stackRegion m N :: (reg m .rdi, 24) :: (rcAddr, rcSize) :: (reg m .rsi, psSize) ::
      h.blocks) ∧
    NotOwned σ [(reg m .rdi, 24), (reg m .rsi, psSize), (rcAddr, rcSize)]

/-- `sample_vec`'s postcondition: the challenges `(Commit.X64.sampledN sp n).1` at `out`, the
transcript's sponge `(Commit.X64.sampledN sp n).2`, its proof, openings and heap unchanged; memory
changed only in `out`, the transcript's 288 bytes, the runtime's memory, the stack and where it was
unmapped (`RtPost`'s `G` names the two objects it writes); the runtime owning only what it owned or
what was unmapped, as it frees nothing; the live blocks the same, and for `n > 0` the vector's new
block among them; for `n = 0` its capacity `0` (an empty `Vec` allocates nothing). -/
def SampleVecPost (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8)
    (os : List (List UInt8)) (h : PsHeap) (m m' : MachineData) : Prop :=
  let n := (reg m .rdx).toNat
  ∃ σ', RtPost rt N σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (reg m .rsi) psSize p)
      m m' ∧ m'.df = false ∧ (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    TranscriptTier.ProverStateAt σ' m'.dmem (reg m .rsi) (Commit.X64.sampledN sp n).2 pf os h ∧
    VecEAt (fun _ ↦ True) m'.dmem (reg m .rdi) (Commit.X64.sampledN sp n).1 ∧
    ∃ cap ptr : Nat, ProverAsm.Runtime.WordAt m'.dmem (reg m .rdi) 8 cap ∧
      ProverAsm.Runtime.WordAt m'.dmem (reg m .rdi + 8#64) 8 ptr ∧
      ((n = 0 ∧ cap = 0 ∧ σ'.live = σ.live) ∨ (0 < n ∧ σ'.live = (BitVec.ofNat 64 ptr, 24 * cap) :: σ.live ∧
        ∀ q, InRange (BitVec.ofNat 64 ptr) (24 * cap) q → σ.own q ∨ (m.dmem.get? q).isNone))

end

/-- **`sample_vec`'s contract**, with `N` bytes of stack. -/
def SampleVecSpec [Host] (rt : Runtime) (N : Nat) : Prop :=
  ∀ σ sp pf os h, SpecOrStop (Kraken.label! sampleVecSym) (SampleVecPre rt N σ sp pf os h)
    (SampleVecPost rt N σ sp pf os h)

end

end ProverAsm.Statement.TranscriptTier
