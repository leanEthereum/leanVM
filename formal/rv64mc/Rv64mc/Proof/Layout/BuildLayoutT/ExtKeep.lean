/-
  Rv64mc.Proof.Layout.BuildLayoutT.ExtKeep

  The contract of `Vec<BusBlock>::extend_trusted` (function 176) that `build_layout`'s outer loop uses:
  `ExtendTrustedKeepT.SpecT`, `ExtendTrustedT`'s with the old `BusBlock`s' three coordinate words in the buffer after
  the call those at entry (`ExtendTrustedKeepT.Kept`). `ExtendTrustedT.PostT` alone does not locate the old blocks'
  footprints after `reserve` moved them, which `build_layout` needs to keep the other vectors' blocks across the next
  call.

  ## Main definitions

  * `ExtKeepSpec`
-/

import Rv64mc.Proof.Layout.ExtendTrustedKeepT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The contract of `extend_trusted` the outer loop uses**: `ExtendTrustedKeepT.SpecT`. -/
abbrev ExtKeepSpec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := ExtendTrustedKeepT.SpecT env p i need

end Rv64mc.Proof.Layout.BuildLayoutT
