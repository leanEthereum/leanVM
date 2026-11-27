/-
  Rv64mc.Table.MultilinearT7d

  Wave 7, track T4's total contracts of the multilinear family at the image (`liftProg Gen.fns`): `multilinear_eval`
  for `E` (90) and for `K` (59), and the `GenericShunt` over `multilinear_eval::<E>` (172), each with the generated
  link, the stack `Gen.Needs` gives (bounds over the callees' by `decide`), and the callees' total theorems
  (`RuntimeT.alloc`, `AllocT.reserveE`, `MultilinearT6f.scalerNewSafe`, `MultilinearT7c.scalerMulSafe`,
  `RuntimeT.panicBoundsCheck`, `RuntimeT.handleError`, `multilinearEvalE`). Open: `env`, `clmul_low`'s table
  (`FieldT.ClmulTable`) and `Scaled::new`'s divisor in the static data, environment facts.

  ## Main results

  * `multilinearEvalE`, `multilinearEvalK`, `shuntEval`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Table.MultilinearT6f
import Rv64mc.Table.MultilinearT7c
import Rv64mc.Gen.Link.Core
import Rv64mc.Proof.Multilinear.MultilinearEvalET
import Rv64mc.Proof.Multilinear.MultilinearEvalKT
import Rv64mc.Proof.Multilinear.ShuntEvalT

namespace Rv64mc.Table.MultilinearT7d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env)

/-- `multilinear_eval::<E>` (90). -/
theorem multilinearEvalE (hd : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    MultilinearEvalET.specT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  MultilinearEvalET.total env _ _ _ Verifier.Multilinear.MultilinearEvalE.tmpl_eq
    Verifier.Multilinear.MultilinearEvalE.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend)
    (MultilinearT6f.scalerNewSafe env hdiv hnext hend) (MultilinearT7c.scalerMulSafe env hd)
    (RuntimeT.panicBoundsCheck env) (RuntimeT.handleError env)

/-- `multilinear_eval::<K>` (59), specialized to two `K`s and one coordinate. -/
theorem multilinearEvalK (hd : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    MultilinearEvalKT.specT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalK
      Needs.Verifier.Multilinear.MultilinearEvalK :=
  MultilinearEvalKT.total env _ _ _ Verifier.Multilinear.MultilinearEvalK.tmpl_eq
    Verifier.Multilinear.MultilinearEvalK.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend)
    (MultilinearT6f.scalerNewSafe env hdiv hnext hend) (MultilinearT7c.scalerMulSafe env hd)
    (RuntimeT.handleError env)

/-- `GenericShunt::next` over `multilinear_eval::<E>` (172). -/
theorem shuntEval (hd : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    ShuntEvalT.specT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next :=
  ShuntEvalT.total env _ _ _ Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.wf (by decide)
    (multilinearEvalE env hd hdiv hnext hend)

end Rv64mc.Table.MultilinearT7d

/-- info: 'Rv64mc.Table.MultilinearT7d.multilinearEvalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearT7d.multilinearEvalE

/-- info: 'Rv64mc.Table.MultilinearT7d.multilinearEvalK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearT7d.multilinearEvalK

/-- info: 'Rv64mc.Table.MultilinearT7d.shuntEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearT7d.shuntEval
