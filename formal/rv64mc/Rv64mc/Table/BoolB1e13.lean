/-
  Rv64mc.Table.BoolB1e13

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 13 (the capacity fix), over `NEXT`'s data
  reference (`hnext`) alone, each with its heap use (`HoldsT.within`, `...W`):

  * `pairC`, `pairCW`: `Flushes::pair` (200) with no abort and each vector's capacity step (`PairCapB.SpecC`), budget
    `pairBudget` as `BoolB1e7.pairB`'s, over `BoolB1a2.growOneVecFormW`.

  ## Main results

  * `pairC`, `pairCW`
-/

import Rv64mc.Table.BoolB1e7
import Rv64mc.Proof.Layout.PairCapB

namespace Rv64mc.Table.BoolB1e13

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`Flushes::pair` with no abort and its capacity steps** (function 200). -/
theorem pairC :
    PairCapB.SpecC env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairCapB.totalC env _ _ Verifier.Layout.Flushes.Pair.link Verifier.Layout.Flushes.Pair.tmpl_eq
    Verifier.Layout.Flushes.Pair.wf (by decide) (Table.BoolB1a2.growOneVecFormW env hnext)

/-- Its heap use: `NEXT` at most `pairBudget` higher. -/
theorem pairCW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair (PairB.PreB env)
      (fun regs m r' m' => PairCapB.PostC env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + PairB.pairBudget regs m) PairT.OutT :=
  PairCapB.withinC (pairC env hnext) fun hE => pairC (env.lowerHeap hE) hnext

end

end Rv64mc.Table.BoolB1e13

/-- info: 'Rv64mc.Table.BoolB1e13.pairC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.pairC

/-- info: 'Rv64mc.Table.BoolB1e13.pairCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.pairCW
