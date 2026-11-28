/-
  Rv64mc.Table.MultilinearP8p4

  The multilinear leaves' second partial contracts at the image, each over slices owned by the caller (none, or
  below `NEXT` or in a caller's frame, in a window and 8-byte aligned) where the first asks them in the heap: the
  contracts the call sites that pass frame slices or empty vectors can meet. Each is its proof's `ok` at the
  function's index with the callees' `Table` theorems; the only hypothesis is `clmul_low`'s constant (`hd`, an
  environment fact).

  ## Main results

  * `dotOwn`
-/

import Rv64mc.Table.Multilinear
import Rv64mc.Table.Runtime
import Rv64mc.Proof.Multilinear.DotOwn

namespace Rv64mc.Table.MultilinearP8p4

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)
  (hd : DataRef.Words env Verifier.Field.ClmulLow.link.d_c8_d07a1b83 Verifier.Field.ClmulLow.d_c8_d07a1b83_words)
include hd

/-- **`dot` over owned slices at the image** (function 28). -/
theorem dotOwn :
    Proof.Multilinear.DotOwn.specOwn env (liftProg fns) Idx.Verifier.Multilinear.Dot Needs.Verifier.Multilinear.Dot :=
  Proof.Multilinear.DotOwn.ok env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide)
    (by decide) (Field.eMul env hd) (Runtime.assertFailedUsizeUsize env)

end Rv64mc.Table.MultilinearP8p4

/-- info: 'Rv64mc.Table.MultilinearP8p4.dotOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8p4.dotOwn
