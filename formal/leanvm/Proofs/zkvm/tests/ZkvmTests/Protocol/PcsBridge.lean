/-
  ZkvmTests.Protocol.PcsBridge

  The deployed WHIR opening fills the soundness assembly's interface.
-/

import Zkvm.PcsBridge.OpeningIface

/-!
# The scheme's bridge to the soundness assembly

`openingIface D` fills `EndToEnd.Sound.OpeningIface` with the deployed opening, for every
near-tuple decoder `D` (the deployed parameters' controls are the `Params/Deployed` section of `PcsTests.Whir.Sound.Spec`).
-/

namespace LeanVMTests.Protocol.PcsBridge

open LeanVM.Protocol.Whir.Params

noncomputable example (D : Pcs.Whir.Sound.NearDecoder) :
    LeanVM.Protocol.EndToEnd.Sound.OpeningIface := openingIface D

end LeanVMTests.Protocol.PcsBridge
