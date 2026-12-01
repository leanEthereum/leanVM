/-
  Rv64mc.Table.BoolB1a4

  Wave 8's track B1a, fourth batch, at the image (`liftProg Gen.fns`), each over environment facts that do not read
  the heap's end, with its heap use (`HoldsT.within`, `...W`):

  * `placementNextB`: `GenericShunt::next` over `build_layout`'s placements with no abort
    (`PlacementNextB.SpecB`), with no hypothesis; it keeps `NEXT`;
  * `specExtendEB`: `Vec<E>::spec_extend` from a slice with no abort (`SpecExtendB.SpecB`), over `NEXT`'s data
    reference (`hnext`) and `BoolB1a.reserveEB`;
  * `fromIterOptionEB`: `Vec<Option<E>>`'s `spec_from_iter_nested` over `xs.iter().map(Some)` with no abort
    (`FromIterOptB.FromIterSpecB`), over `hnext` and the bound's word in the static data (`hd`), `BoolB1a.allocW` and
    `BoolB1a.reserveOptionEB`;
  * `tryMapClaimsB`: `<[usize; 2]>::try_map` with `verify_bus_balance`'s claim closure with no abort
    (`TryMapB.SpecB`), over `hnext` and `BoolB1a.allocW`;
  * `fromIterEB`: `Vec<E>`'s `spec_from_iter_nested` over `verify_layer`'s products with no abort
    (`FromIterEB.SpecB`), over `hnext`, the `clmul` table (`hd`), `BoolB1a.allocW` and `BoolB1a.reserveEB`;
  * `fromElemFormB`: `vec![form; 3]` of an empty `Form` with no abort (`FromElemFormB.SpecB`), over `hnext`, the
    bound's word in the static data (`hd`), `BoolB1a.allocW` and `BoolB1a.reserveFormB`.

  ## Main results

  * `placementNextB`, `placementNextW`, `specExtendEB`, `specExtendEW`, `fromIterOptionEB`, `fromIterOptionEW`,
    `tryMapClaimsB`, `tryMapClaimsW`, `fromIterEB`, `fromIterEW`, `fromElemFormB`,
    `fromElemFormW`
-/

import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.LayoutLeafT
import Rv64mc.Proof.Layout.PlacementNextB
import Rv64mc.Proof.Runtime.SpecExtendB
import Rv64mc.Proof.Runtime.FromIterOptB
import Rv64mc.Proof.Bus.TryMapB
import Rv64mc.Proof.Runtime.FromIterEB
import Rv64mc.Table.FieldT
import Rv64mc.Proof.Layout.FromElemFormB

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
      (fun regs m r' m' => SpecExtendB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SpecExtendB.seBudget regs m) SpecExtendT.OutT :=
  SpecExtendB.within (specExtendEB env hnext) fun hE => specExtendEB (env.lowerHeap hE) hnext

theorem fromIterOptionEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    FromIterOptB.FromIterSpecB env (liftProg fns)
      Idx.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter :=
  FromIterOptB.total env _ _ Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.tmpl_eq
    Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.wf hd
    (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveOptionEB env hnext) (RuntimeT.handleError env)

theorem fromIterOptionEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    HoldsT env (liftProg fns)
      Idx.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
      (FromIterOptB.FromIterPreB env)
      (fun regs m r' m' => FromIterOptT.FromIterPostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FromIterOptB.fioBudget regs m) Spec.Runtime.SretVecOut :=
  FromIterOptB.within (fromIterOptionEB env hnext hd) fun hE => fromIterOptionEB (env.lowerHeap hE) hnext hd

theorem tryMapClaimsB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    Proof.Bus.TryMapB.SpecB env (liftProg fns) Idx.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3
      Needs.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 :=
  Proof.Bus.TryMapB.total env _ _ Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.link
    Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.tmpl_eq
    Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.wf (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (CopyUseT.memcpy env) (RuntimeT.handleError env) (RuntimeT.panicBoundsCheck env)

theorem tryMapClaimsW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3
      Needs.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Proof.Bus.TryMapB.PreB env)
      (fun regs m r' m' => Proof.Bus.TryMapT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Proof.Bus.TryMapB.tmBudget regs m)
      (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize)) :=
  Proof.Bus.TryMapB.within (tryMapClaimsB env hnext) fun hE => tryMapClaimsB (env.lowerHeap hE) hnext

theorem fromIterEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : FieldT.ClmulTable env) :
    FromIterEB.SpecB env (liftProg fns) Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter :=
  FromIterEB.total env _ _ Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.link
    Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.tmpl_eq
    Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.wf
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveEB env hnext) (RuntimeT.handleError env)
    (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env)

theorem fromIterEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter
      Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (FromIterEB.PreB env)
      (fun regs m r' m' => FromIterET.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FromIterEB.fieBudget regs m) Spec.Runtime.SretVecOut :=
  FromIterEB.within (fromIterEB env hnext hd) fun hE => fromIterEB (env.lowerHeap hE) hnext hd

theorem fromElemFormB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)]) :
    FromElemFormB.SpecB env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal :=
  FromElemFormB.total env _ _ Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.wf hd (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveFormB env hnext) (RuntimeT.handleError env)

theorem fromElemFormW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)]) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal (FromElemFormB.PreB env)
      (fun regs m r' m' => FromElemFormT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FromElemFormB.fefBudget regs m) Spec.Runtime.SretVecOut :=
  FromElemFormB.within (fromElemFormB env hnext hd) fun hE => fromElemFormB (env.lowerHeap hE) hnext hd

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

/-- info: 'Rv64mc.Table.BoolB1a4.fromIterOptionEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.fromIterOptionEB

/-- info: 'Rv64mc.Table.BoolB1a4.fromIterOptionEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.fromIterOptionEW

/-- info: 'Rv64mc.Table.BoolB1a4.tryMapClaimsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.tryMapClaimsB

/-- info: 'Rv64mc.Table.BoolB1a4.tryMapClaimsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.tryMapClaimsW

/-- info: 'Rv64mc.Table.BoolB1a4.fromIterEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.fromIterEB

/-- info: 'Rv64mc.Table.BoolB1a4.fromIterEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.fromIterEW

/-- info: 'Rv64mc.Table.BoolB1a4.fromElemFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.fromElemFormB

/-- info: 'Rv64mc.Table.BoolB1a4.fromElemFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a4.fromElemFormW
