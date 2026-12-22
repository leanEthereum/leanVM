module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverAsm.Statement.TranscriptTier.SampleVec
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Runtime.X64.GrowOneKg
public import ProverAsm.Runtime.X64.ReserveKg

/-!
# The contracts `Witness::prove` takes of its callees

Hypotheses of `prove`'s proof for its callees that no contract of the repository states yet.
`ProverState::sample_vec`'s contract is the statement's
(`ProverAsm.Statement.TranscriptTier.SampleVecSpec`).

- `keccak_gkr`'s `RawVec<(usize, &[usize])>::grow_one` and `do_reserve_and_handle`, for elements
  of 24 bytes aligned to 8 (`KgRawVecSpecs`); `RawVec.kg_rawVec_specs` proves them from the
  allocator's contracts.
- The transcript's `do_reserve_and_handle` (`add_scalar`'s): `TranscriptTier.ReserveSpec`.
- `eq_table`: `Mle.EqTab.EqTableSpec` (`ProverX64V3Clmul.Mle.EqTab.Contract`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (PsHeap Region InRegions Disjoint psSize
  stackRegion NotOwned RcAt rcAddr rcSize)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-- **`keccak_gkr`'s `Vec` growth**, with `N` bytes of stack: `grow_one`'s and
`do_reserve_and_handle`'s contracts for elements of 24 bytes aligned to 8. -/
def KgRawVecSpecs [Host] (rt : Runtime) (N : Nat) : Prop :=
  RawVec.GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 rt N ∧
    RawVec.ReserveSpecFor ProverAsm.Runtime.X64.ReserveKg.reserveSym 24 8 false rt N

end

end ProverX64V3Clmul.KeccakGkr.Prove
