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
