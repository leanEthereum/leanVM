/-
  Rv64mc.Table.FieldP8P3k

  `from_elem::<E>` (58) and `Scaled::new` (96), their functional total contracts and windowed partial contracts at
  the image (`liftProg Gen.fns`): each functional total theorem at its index with the generated link, the stack
  `Gen.Needs` gives and its callees' total theorems (`Scaled::new`'s callee `from_elem::<E>`'s functional one); each
  windowed partial contract from it by `ofT`. Left as hypotheses: the allocator's two facts (`env`) and, for
  `Scaled::new`, its divisor's word in the static data.

  ## Main results

  * `fromElemEF`, `fromElemEW`, `scaledNewF`, `scaledNewW`
-/

import Rv64mc.Table.VecT2
import Rv64mc.Proof.Runtime.FromElemEW
import Rv64mc.Proof.Field.ScaledNewW
import Rv64mc.Gen.Link.Verifier.Field

namespace Rv64mc.Table.FieldP8P3k

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `from_elem::<E>` (function 58) fills its vector with `n` copies of `E::new(c0, 0)`. -/
theorem fromElemEF :
    Runtime.FromElemEW.FnT env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal :=
  Runtime.FromElemEW.total env _ _ Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.wf (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend) (RuntimeT.handleError env)

/-- `from_elem::<E>`'s windowed partial contract. -/
theorem fromElemEW :
    Runtime.FromElemEW.specW env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal :=
  Runtime.FromElemEW.ofT (fromElemEF env hnext hend)

variable (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
  Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
include hdiv

/-- `Scaled::new` (function 96) computes `Model.scaledNew`. -/
theorem scaledNewF :
    Field.ScaledNewW.FnT env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New :=
  Field.ScaledNewW.total env _ _ _ Verifier.Field.Scaled.New.tmpl_eq Verifier.Field.Scaled.New.wf hdiv
    (needF := Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal) (by decide)
    (fromElemEF env hnext hend)

/-- `Scaled::new`'s windowed partial contract. -/
theorem scaledNewW :
    Field.ScaledNewW.specW env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New :=
  Field.ScaledNewW.ofT (scaledNewF env hnext hend hdiv)

end Rv64mc.Table.FieldP8P3k

/-- info: 'Rv64mc.Table.FieldP8P3k.fromElemEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3k.fromElemEF

/-- info: 'Rv64mc.Table.FieldP8P3k.fromElemEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3k.fromElemEW

/-- info: 'Rv64mc.Table.FieldP8P3k.scaledNewF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3k.scaledNewF

/-- info: 'Rv64mc.Table.FieldP8P3k.scaledNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3k.scaledNewW
