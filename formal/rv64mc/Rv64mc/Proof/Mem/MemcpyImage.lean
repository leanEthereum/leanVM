/-
  Rv64mc.Proof.Mem.MemcpyImage

  `compiler_builtins::mem::memcpy`'s contract `MemcpyGH` at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`), so `total` applies, at every stack need of at least its frame.

  ## Main results

  * `builtins_image`
-/

import Rv64mc.Proof.Mem.Memcpy
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Proof.Mem.Memcpy

open MachineChecked.RiscV.Lift
open Rv64mc.Proof.Shared (MemcpyGH)

/-- **`compiler_builtins::mem::memcpy` of the faithful image is total**, in every environment. -/
theorem builtins_image (env : EnvH) {need : Nat} (hneed : 16 ≤ need) :
    MemcpyGH env (liftProg Gen.fns) Gen.Idx.CompilerBuiltins.Mem.Memcpy need :=
  total Gen.CompilerBuiltins.Mem.Memcpy.tmpl_eq hneed

end Rv64mc.Proof.Mem.Memcpy

/-- info: 'Rv64mc.Proof.Mem.Memcpy.builtins_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Mem.Memcpy.builtins_image
