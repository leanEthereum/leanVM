/-
  Rv64mc.Table.BoolB0

  `MainSpecB`'s second contracts of wave 8's track B0 at the image (`liftProg Gen.fns`), each over every `env` with
  environment facts that do not read the heap's end, so that `HoldsT.within` applies at the lower heap ends:

  * `allocB`: `alloc` under `Fits` (`AllocB.AllocSpecB`), from `NEXT`'s data reference alone; `AllocSpecT` also
    takes `heapEnd = 0x78000000`.
  * `foldRowB`: `fold_row` with no abort on a row of `2^rounds` values (`FoldRowB.specB`), and `foldRowW` the same
    with `NEXT` kept (`HoldsT.within`, budget `0`), what a caller's heap accounting reads.

  ## Main results

  * `allocB`, `foldRowB`, `foldRowW`
-/

import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Whir.FoldRowB
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.BoolB0

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Whir

variable (env : Env)

theorem allocB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    AllocB.AllocSpecB env (liftProg fns) Idx.VerifierRv64.Bump.AsGlobalAlloc.Alloc
      Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc :=
  AllocB.total _ Idx.VerifierRv64.Bump.AsGlobalAlloc.Alloc VerifierRv64.Bump.AsGlobalAlloc.Alloc.link
    VerifierRv64.Bump.AsGlobalAlloc.Alloc.tmpl_eq VerifierRv64.Bump.AsGlobalAlloc.Alloc.wf hnext (RuntimeT.halt env)

theorem foldRowB (hd : FieldT.ClmulTable env) :
    FoldRowB.specB env (liftProg fns) Idx.Verifier.Whir.FoldRow Needs.Verifier.Whir.FoldRow :=
  FoldRowB.total env _ _ _ Verifier.Whir.FoldRow.tmpl_eq Verifier.Whir.FoldRow.wf (by decide) (by decide) (by decide)
    (by decide) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env) (FieldT.baseMul env hd)
    (RuntimeT.assertFailedUsizeUsize env)

theorem foldRowW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.FoldRow Needs.Verifier.Whir.FoldRow (FoldRowB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Whir.FoldRow.Out :=
  HoldsT.within (Pre := FoldRowB.PreB) (foldRowB env hd) (fun hE => foldRowB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ h hE => FoldRowB.preB_lower h (by omega)

end Rv64mc.Table.BoolB0

/-- info: 'Rv64mc.Table.BoolB0.allocB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.allocB

/-- info: 'Rv64mc.Table.BoolB0.foldRowB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.foldRowB

/-- info: 'Rv64mc.Table.BoolB0.foldRowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.foldRowW
