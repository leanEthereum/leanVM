/-
  LeanVMTests.Protocol.PcsBridge

  The deployed WHIR parameters fill the soundness assembly's opening interface.
-/

import LeanVM.Protocol.Whir.Params.Iface

/-!
# The opening interface

`openingIface` fills the soundness assembly's interface.
-/

namespace LeanVMTests.Protocol.Whir.Params

open LeanVM.Parameters LeanVM.Protocol.Whir.Params

noncomputable example : LeanVM.Protocol.EndToEnd.Sound.OpeningIface := openingIface

end LeanVMTests.Protocol.Whir.Params
