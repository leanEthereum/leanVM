/-
  Rv64mc.Table.MultilinearP8P3p

  Wave 8, track P3p: `multilinear_eval::<K>` (function 59, specialized to its one call site's two `K`s and one
  coordinate) at the image (`liftProg Gen.fns`) writes `Model.multilinearEvalRust` of them at its slot
  (`Spec.Multilinear.MultilinearEvalKV.Post`), total (`multilinearEvalKF`) and windowed (`multilinearEvalKVW`), over
  `Scaler::new`'s functional contract (`MultilinearP8P3k.scalerNewF`), `Scaler::mul`'s (`MultilinearT.scalerMul`)
  and the total theorems `MultilinearT7d.multilinearEvalK` uses. Left as hypotheses, environment facts: the clmul
  table, `Scaled::new`'s word and the allocator's two facts.

  ## Main results

  * `multilinearEvalKF`, `multilinearEvalKVW`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Table.MultilinearT
import Rv64mc.Table.MultilinearP8P3k
import Rv64mc.Gen.Link.Core
import Rv64mc.Proof.Multilinear.MultilinearEvalKW

namespace Rv64mc.Table.MultilinearP8P3p

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env) (hd : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hdiv hnext hend

/-- **`multilinear_eval::<K>` at the image, functional and total** (function 59). -/
theorem multilinearEvalKF :
    MultilinearEvalKW.FnT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalK
      Needs.Verifier.Multilinear.MultilinearEvalK :=
  MultilinearEvalKW.total env _ _ _ Verifier.Multilinear.MultilinearEvalK.tmpl_eq
    Verifier.Multilinear.MultilinearEvalK.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend)
    (MultilinearP8P3k.scalerNewF env hdiv hnext hend) (MultilinearT.scalerMul env hd) (RuntimeT.handleError env)

/-- **The same, windowed and partial.** -/
theorem multilinearEvalKVW :
    MultilinearEvalKW.specW env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalK
      Needs.Verifier.Multilinear.MultilinearEvalK :=
  MultilinearEvalKW.ofT (multilinearEvalKF env hd hdiv hnext hend)

end Rv64mc.Table.MultilinearP8P3p

/--
info: 'Rv64mc.Table.MultilinearP8P3p.multilinearEvalKF' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Table.MultilinearP8P3p.multilinearEvalKF

/--
info: 'Rv64mc.Table.MultilinearP8P3p.multilinearEvalKVW' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Table.MultilinearP8P3p.multilinearEvalKVW
