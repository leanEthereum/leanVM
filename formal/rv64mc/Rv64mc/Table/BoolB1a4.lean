/-
  Rv64mc.Table.BoolB1a4

  Wave 8's track B1a, fourth batch, at the image (`liftProg Gen.fns`), each over environment facts that do not read
  the heap's end, with its heap use (`HoldsT.within`, `...W`):

  * `placementNextB`: `GenericShunt::next` over `build_layout`'s placements with no abort
    (`PlacementNextB.SpecB`), with no hypothesis; it keeps `NEXT`;
  * `specExtendEB`: `Vec<E>::spec_extend` from a slice with no abort (`SpecExtendB.SpecB`), over `NEXT`'s data
    reference (`hnext`) and `BoolB1a.reserveEB`.

  ## Main results

  * `placementNextB`, `placementNextW`, `specExtendEB`, `specExtendEW`
-/

import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.LayoutLeafT
import Rv64mc.Proof.Layout.PlacementNextB
import Rv64mc.Proof.Runtime.SpecExtendB

namespace Rv64mc.Table.BoolB1a4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Layout

variable (env : Env)

theorem placementNextB :
    PlacementNextB.SpecB env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next :=
  PlacementNextB.total env _ _ Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next.link
    Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next.wf (by decide) (by decide) (by decide)
    (Table.LayoutLeafT.qkeccakSlot env) (Table.LayoutLeafT.isOutputLane env) (Table.RuntimeT.panicBoundsCheck env)

theorem placementNextW :
    HoldsT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next (PlacementNextB.PreB env)
      (fun regs m r' m' => PlacementNextB.PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      PlacementNextT.OutT :=
  PlacementNextB.within (placementNextB env) fun hE => placementNextB (env.lowerHeap hE)

theorem specExtendEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    SpecExtendB.SpecB env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend :=
  SpecExtendB.total env _ _ Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend.link
    Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend.tmpl_eq
    Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend.wf (by decide) (by decide)
    (BoolB1a.reserveEB env hnext) (CopyUseT.memcpy env)

theorem specExtendEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend (SpecExtendB.SpecExtendPreB env)
      (fun regs m r' m' => SpecExtendT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SpecExtendB.seBudget regs m) SpecExtendT.OutT :=
  SpecExtendB.within (specExtendEB env hnext) fun hE => specExtendEB (env.lowerHeap hE) hnext

end Rv64mc.Table.BoolB1a4

/-- info: 'Rv64mc.Table.BoolB1a4.placementNextB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.placementNextB

/-- info: 'Rv64mc.Table.BoolB1a4.placementNextW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.placementNextW

/-- info: 'Rv64mc.Table.BoolB1a4.specExtendEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.specExtendEB

/-- info: 'Rv64mc.Table.BoolB1a4.specExtendEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.specExtendEW
