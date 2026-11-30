module

public import Zkvm.Cost.Extractor.Lib
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The fast extractor compiled: Keccak-f

Keccak-f[1600] on states as vectors (`keccakFD`, `AgreementSet/Fast/Keccak.lean`): each round's θ, ρπ and
χι one `Vector.ofFn`, the round constants and rotations given.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

ram_compile keccakFDC measure fun _ _ rcs _ ↦ rcs.length := keccakFD

end

end LeanVM.Ram.Extractor
