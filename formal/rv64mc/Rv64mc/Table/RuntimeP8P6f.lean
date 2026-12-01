/-
  Rv64mc.Table.RuntimeP8P6f

  `<Option<E> as SpecFromElem>::from_elem` (`vec![elem; n]`) with an empty vector's pointer below `NEXT`
  (`Runtime.FromElemOptD.FnT`) at the image (`liftProg Gen.fns`): its index with the generated link, the stack
  `Gen.Needs` gives and its callees' total theorems, as `RuntimeP8P3j.fromElemOptionEF`. Left as hypotheses: the
  allocator's two facts and the bound's static data word (`DataRef.InData`).

  ## Main results

  * `fromElemOptionED`
-/

import Rv64mc.Table.AllocT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Runtime.FromElemOptD

namespace Rv64mc.Table.RuntimeP8P6f

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
  (hd : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
include hnext hend hd

/-- `from_elem::<Option<E>>` (function 84) fills its vector with `n` copies of the element, an empty vector's pointer
    below `NEXT`. -/
theorem fromElemOptionED :
    FromElemOptD.FnT env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal :=
  FromElemOptD.total env _ _ Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.wf hd (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveOptionE env hnext hend) (RuntimeT.handleError env)

end Rv64mc.Table.RuntimeP8P6f

/-- info: 'Rv64mc.Table.RuntimeP8P6f.fromElemOptionED' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P6f.fromElemOptionED
