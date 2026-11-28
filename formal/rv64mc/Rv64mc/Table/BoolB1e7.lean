/-
  Rv64mc.Table.BoolB1e7

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 7, over `NEXT`'s data reference (`hnext`)
  alone, each with its heap use (`HoldsT.within`, `...W`):

  * `pairB`, `pairW`: `Flushes::pair` (200) with no abort (`PairB.SpecB`), budget `pairBudget` (one `grow_one` of each
    vector at its capacity at entry), over `BoolB1a2.growOneVecFormW`.

  ## Main results

  * `pairB`, `pairW`
-/

import Rv64mc.Table.BoolB1a2
import Rv64mc.Proof.Layout.PairB
import Rv64mc.Gen.Link.Verifier.Layout.Flushes

namespace Rv64mc.Table.BoolB1e7

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`Flushes::pair` with no abort** (function 200). -/
theorem pairB :
    PairB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairB.total env _ _ Verifier.Layout.Flushes.Pair.link Verifier.Layout.Flushes.Pair.tmpl_eq
    Verifier.Layout.Flushes.Pair.wf (by decide) (Table.BoolB1a2.growOneVecFormW env hnext)

/-- **`Flushes::pair`'s heap use**: `NEXT` at most `pairBudget` higher. -/
theorem pairW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair (PairB.PreB env)
      (fun regs m r' m' => PairT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + PairB.pairBudget regs m) PairT.OutT :=
  PairB.within (pairB env hnext) fun hE => pairB (env.lowerHeap hE) hnext

end Rv64mc.Table.BoolB1e7

/-- info: 'Rv64mc.Table.BoolB1e7.pairB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.pairB

/-- info: 'Rv64mc.Table.BoolB1e7.pairW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.pairW
