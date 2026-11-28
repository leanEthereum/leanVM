/-
  Rv64mc.Table.MultilinearP8p4

  The multilinear leaves' second partial contracts at the image, each over slices owned by the caller (none, or
  below `NEXT` or in a caller's frame, in a window and 8-byte aligned) where the first asks them in the heap: the
  contracts the call sites that pass frame slices or empty vectors can meet. Each is its proof's `ok` at the
  function's index with the callees' `Table` theorems; the only hypothesis is `clmul_low`'s constant (`hd`, an
  environment fact).

  ## Main results

  * `dotOwn`, `eqEvalOwn`, `polyEvalOwn`, `indexMleOwn`, `paddingWeightOwn`, `ringPsiOwn`
-/

import Rv64mc.Table.Multilinear
import Rv64mc.Table.Runtime
import Rv64mc.Table.Whir
import Rv64mc.Proof.Multilinear.DotOwn
import Rv64mc.Proof.Multilinear.EqEvalOwn
import Rv64mc.Proof.Multilinear.PolyEvalOwn
import Rv64mc.Proof.Multilinear.IndexMleOwn
import Rv64mc.Proof.Multilinear.PaddingWeightOwn
import Rv64mc.Proof.Whir.RingPsiOwn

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

/-- **`eq_eval` over owned slices at the image** (function 98). -/
theorem eqEvalOwn :
    Proof.Multilinear.EqEvalOwn.specOwn env (liftProg fns) Idx.Verifier.Multilinear.EqEval
      Needs.Verifier.Multilinear.EqEval :=
  Proof.Multilinear.EqEvalOwn.ok env _ _ _ Verifier.Multilinear.EqEval.tmpl_eq Verifier.Multilinear.EqEval.wf
    (by decide) (by decide) (Field.eMul env hd) (Runtime.assertFailedUsizeUsize env)

/-- **`poly_eval` over owned slices at the image** (function 108). -/
theorem polyEvalOwn :
    Proof.Multilinear.PolyEvalOwn.specOwn env (liftProg fns) Idx.Verifier.Multilinear.PolyEval
      Needs.Verifier.Multilinear.PolyEval :=
  Proof.Multilinear.PolyEvalOwn.ok env _ _ _ Verifier.Multilinear.PolyEval.tmpl_eq Verifier.Multilinear.PolyEval.wf
    (by decide) (Field.eMul env hd)

/-- **`index_mle` over an owned slice at the image** (function 156). -/
theorem indexMleOwn :
    Proof.Multilinear.IndexMleOwn.specOwn env (liftProg fns) Idx.Verifier.Multilinear.IndexMle
      Needs.Verifier.Multilinear.IndexMle :=
  Proof.Multilinear.IndexMleOwn.ok env _ _ _ Verifier.Multilinear.IndexMle.tmpl_eq Verifier.Multilinear.IndexMle.wf
    (by decide) (by decide) (Field.eMul env hd) (Field.eSquare env)

/-- **`padding_weight` over an owned slice at the image** (function 164). -/
theorem paddingWeightOwn :
    Proof.Multilinear.PaddingWeightOwn.specOwn env (liftProg fns) Idx.Verifier.Multilinear.PaddingWeight
      Needs.Verifier.Multilinear.PaddingWeight :=
  Proof.Multilinear.PaddingWeightOwn.ok env _ _ _ Verifier.Multilinear.PaddingWeight.tmpl_eq
    Verifier.Multilinear.PaddingWeight.wf (by decide) (Field.eMul env hd)

/-- **`ring_psi` over an owned slice at the image** (function 135). -/
theorem ringPsiOwn :
    Proof.Whir.RingPsiOwn.specOwn env (liftProg fns) Idx.Verifier.RingSwitch.RingPsi
      Needs.Verifier.RingSwitch.RingPsi :=
  Proof.Whir.RingPsiOwn.ok env _ _ _ Verifier.RingSwitch.RingPsi.tmpl_eq Verifier.RingSwitch.RingPsi.wf
    (by decide) (by decide) (Field.eMul env hd) (Field.eSquare env)

end Rv64mc.Table.MultilinearP8p4

/-- info: 'Rv64mc.Table.MultilinearP8p4.dotOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8p4.dotOwn

/-- info: 'Rv64mc.Table.MultilinearP8p4.eqEvalOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8p4.eqEvalOwn

/-- info: 'Rv64mc.Table.MultilinearP8p4.polyEvalOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8p4.polyEvalOwn

/-- info: 'Rv64mc.Table.MultilinearP8p4.indexMleOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8p4.indexMleOwn

/-- info: 'Rv64mc.Table.MultilinearP8p4.paddingWeightOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8p4.paddingWeightOwn

/-- info: 'Rv64mc.Table.MultilinearP8p4.ringPsiOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8p4.ringPsiOwn
