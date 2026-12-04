/-
  Zkvm.PcsBridge.OpeningIface

  The deployed stacked opening as the interface the soundness assembly takes
  (`EndToEnd.Sound.OpeningIface`).
-/

module

public import Pcs.Whir.Params.Opening
public import Zkvm.EndToEnd.Sound.Assemble
public import Zkvm.Extraction.Defs

/-!
# The opening's interface

`openingIface D` fills `EndToEnd.Sound.OpeningIface` with the deployed WHIR opening: level 0's
threshold `thr0Of`, its list bound `listMax₀`, the descent extractor `descentExt D` over the
near-tuple decoder `D`, and the statement's contract for them (`stackedOpeningSoundWith_descent`).

**The Rust it transcribes.** `Pcs.Verifier.verifyStackedOpening` and `Pcs.Verifier.verifyWhir` are
the stacked opening of `crates/verifier/src/lib.rs` and `verify_whir` of
`crates/verifier/src/whir.rs`; their helpers `subspaceRoots`, `subspaceAt`, `inducedWeight`,
`sampleQueries`, `novelBasis`, `novelEval` and `extRow` are `subspace_roots`, `Subspace::at`,
`induced_weight`, `sample_queries`, `novel_basis`, `novel_eval` and `ext_row` there, and an opened
row's fold and the final residual's evaluation are `eq_kernel` and `multilinear_eval` of
`crates/verifier/src/multilinear.rs`. `Pcs.Whir.AffineCombiner.foldTable` is exported from
`search::levels` (`crates/verifier/tests/whir_table/search.rs`, the witnesses from
`affine_mca::find_witness`), each level's `agreement` its final threshold `Aend`. In
`crates/verifier/tests/whir_table/affine_mca.rs`, `Pcs.Whir.AffineCombiner.foldRoundOK` is
`combiner_within` exactly, `Pcs.Whir.jl` is `johnson_list`, and `bigM`, `Admissible` and `nAff`
are what `interpolation_m`, `interpolation_holds`, `hypotheses` and `affine_error_log2` check.
-/

namespace LeanVM.Protocol.Whir.Params

open Pcs.Whir.Sound Pcs.Whir.Params

@[expose] public section

/-- **The deployed opening's interface**, with the descent extractor over `D`. -/
noncomputable def openingIface (D : NearDecoder) : EndToEnd.Sound.OpeningIface where
  thr₀ := thr0Of
  listMax₀ := listMax₀
  ext := descentExt D
  sound := stackedOpeningSoundWith_descent D

end
end LeanVM.Protocol.Whir.Params
