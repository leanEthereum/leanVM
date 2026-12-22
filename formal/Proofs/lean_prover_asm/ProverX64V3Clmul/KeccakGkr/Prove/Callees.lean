module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.RawVec

/-!
# The contracts `Witness::prove` takes of its callees

Hypotheses of `prove`'s proof for its callees that no contract of the repository states yet.

- `ProverState::sample_vec(out, ps, n)` (RDI, RSI, RDX): `n` challenges drawn one after the other
  (`Commit.X64.sampledN`), in a `Vec<F192>` at `out` in a new block (none for `n = 0`), the only
  live block it adds; the proof and the openings unchanged (`SampleVecSpec`). It allocates, so it
  may stop.
- `keccak_gkr`'s `RawVec<(usize, &[usize])>::grow_one` (`kgGrowOneSym`) and
  `do_reserve_and_handle` (`kgReserveSym`): their copies are specialized to elements of 24 bytes
  aligned to 8 (the size in their code, no layout argument), and call `keccak_gkr`'s own
  `finish_grow`, so no proved copy covers them. Their contracts are the repository's shapes,
  `GrowOneSpecFor kgGrowOneSym 24 8` and `ReserveSpecFor kgReserveSym 24 8 false` (`KgRawVecSpecs`).
- The transcript's `do_reserve_and_handle` (`add_scalar`'s): `TranscriptTier.ReserveSpec`.
- `eq_table`: `Mle.EqTab.EqTableSpec` (`ProverX64V3Clmul.Mle.EqTab.Contract`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (PsHeap Region InRegions Disjoint psSize
  stackRegion NotOwned RcAt rcAddr rcSize)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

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
block among them. -/
def SampleVecPost (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8)
    (os : List (List UInt8)) (h : PsHeap) (m m' : MachineData) : Prop :=
  let n := (reg m .rdx).toNat
  ∃ σ', RtPost rt N σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (reg m .rsi) psSize p)
      m m' ∧ m'.df = false ∧ (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    TranscriptTier.ProverStateAt σ' m'.dmem (reg m .rsi) (Commit.X64.sampledN sp n).2 pf os h ∧
    VecEAt (fun _ ↦ True) m'.dmem (reg m .rdi) (Commit.X64.sampledN sp n).1 ∧
    ∃ cap ptr : Nat, ProverAsm.Runtime.WordAt m'.dmem (reg m .rdi) 8 cap ∧
      ProverAsm.Runtime.WordAt m'.dmem (reg m .rdi + 8#64) 8 ptr ∧
      ((n = 0 ∧ σ'.live = σ.live) ∨ (0 < n ∧ σ'.live = (BitVec.ofNat 64 ptr, 24 * cap) :: σ.live ∧
        ∀ q, InRange (BitVec.ofNat 64 ptr) (24 * cap) q → σ.own q ∨ (m.dmem.get? q).isNone))

end

/-- **`sample_vec`'s contract**, with `N` bytes of stack. -/
def SampleVecSpec [Host] (rt : Runtime) (N : Nat) : Prop :=
  ∀ σ sp pf os h, SpecOrStop (Kraken.label! sampleVecSym) (SampleVecPre rt N σ sp pf os h)
    (SampleVecPost rt N σ sp pf os h)

/-- `RawVec<(usize, &[usize])>::grow_one`, `keccak_gkr`'s copy: elements of 24 bytes. -/
def kgGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecTjRSjEE8grow_oneCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul"

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, `keccak_gkr`'s copy: elements of 24
bytes, no layout argument. -/
def kgReserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsgcXrHLfkoV6_21keccak_gkr_x86v3clmul"

/-- **`keccak_gkr`'s `Vec` growth**, with `N` bytes of stack: `grow_one`'s and
`do_reserve_and_handle`'s contracts for elements of 24 bytes aligned to 8. -/
def KgRawVecSpecs [Host] (rt : Runtime) (N : Nat) : Prop :=
  RawVec.GrowOneSpecFor kgGrowOneSym 24 8 rt N ∧ RawVec.ReserveSpecFor kgReserveSym 24 8 false rt N

end

end ProverX64V3Clmul.KeccakGkr.Prove
