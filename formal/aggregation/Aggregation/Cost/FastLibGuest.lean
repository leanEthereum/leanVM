module

public import Snark.Cost.FastLib
public import Aggregation.Guest.Core

/-!
# The guest's value names, for the compiler

The encodings of the core IR's value names (`LeanVM.Guest.Core.Seg`, `V`), which the guest decoder's
readers read (a `Seg.i` names its callee by a string); the fast extractor's are `Snark.Cost.FastLib`.
-/

namespace LeanVM.Cost.FastLib

@[expose] public section

cost_enc LeanVM.Guest.Core.Seg
cost_enc LeanVM.Guest.Core.V

end

end LeanVM.Cost.FastLib
