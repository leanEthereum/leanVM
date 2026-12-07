/-
  Rv64mc.Proof.Mem.MemmoveImage

  **`compiler_builtins`' `memmove` of the faithful image meets `MemmoveGH`** at every stack of at least its 16-byte
  frame: `Memmove.lean`'s `total` at the image's template (`Gen.CompilerBuiltins.Mem.Memmove.tmpl_eq`).

  ## Main results

  * `builtins_image`
-/

import Rv64mc.Proof.Mem.Memmove
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Proof.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.Proof.Shared (MemmoveGH)

/-- **`memmove` of the faithful image meets `MemmoveGH`**, with at least its 16-byte frame. -/
theorem builtins_image (env : EnvH) {need : Nat} (hneed : 16 ≤ need) :
    MemmoveGH env (liftProg Gen.fns) Gen.Idx.CompilerBuiltins.Mem.Memmove need :=
  total Gen.CompilerBuiltins.Mem.Memmove.tmpl_eq hneed

end Rv64mc.Proof.Mem.Memmove

/-- info: 'Rv64mc.Proof.Mem.Memmove.builtins_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Mem.Memmove.builtins_image
