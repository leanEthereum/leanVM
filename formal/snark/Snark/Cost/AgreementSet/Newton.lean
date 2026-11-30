module

public import Snark.Cost.Extractor.Top
public import Pcs.Whir.Sound.NewtonK
import all Pcs.Whir.Sound.NewtonK
import all Pcs.Whir.Sound.Newton

/-!
# One-error Newton decoding, compiled

The agreement-set extractor's decoder (`Whir.Sound.Newton.decode1K`, nodes in `K`) and its parts.
-/

namespace LeanVM.Cost.AgreementSet

open LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Whir.Sound.Newton

public section

cost_compile nodalKC := nodalK

cost_compile nStepKC := nStepK

cost_compile nFormKC := nFormK

cost_compile dropLocC := dropLoc

cost_compile decode1KC := decode1K

end

end LeanVM.Cost.AgreementSet
