/-
  Rv64mc.Table.BoolB1a3

  Wave 8's track B1a, third batch, at the image (`liftProg Gen.fns`), over `NEXT`'s data reference (`hnext`) alone,
  each with its heap use (`HoldsT.within`, `...W`):

  * `cloneUsizeB`, `cloneEB`: `<Vec<usize>>::clone` and `<Vec<E>>::clone` with no abort (`CloneB.CloneSpecB`);
  * `fromElemEB`: `from_elem::<E>` with no abort (`FromElemB.FromElemSpecB`), over `BoolB1a.allocW` and
    `BoolB1a.reserveEB`.

  ## Main results

  * `cloneUsizeB`, `cloneUsizeW`, `cloneEB`, `cloneEW`, `fromElemEB`, `fromElemEW`
-/

import Rv64mc.Table.BoolB1a
import Rv64mc.Proof.Runtime.CloneB
import Rv64mc.Proof.Runtime.FromElemB

namespace Rv64mc.Table.BoolB1a3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env)

theorem cloneUsizeB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    CloneB.CloneSpecB env 8 (liftProg fns) Idx.Alloc.Vec.VecUsize.AsClone.Clone
      Needs.Alloc.Vec.VecUsize.AsClone.Clone :=
  CloneB.usize_total env _ _ Alloc.Vec.VecUsize.AsClone.Clone.link Alloc.Vec.VecUsize.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecUsize.AsClone.Clone.wf (by decide) (by decide) (by decide) (BoolB0.allocB env hnext)
    (CopyUseT.memcpy env) (RuntimeT.handleError env)

theorem cloneUsizeW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.VecUsize.AsClone.Clone Needs.Alloc.Vec.VecUsize.AsClone.Clone
      (CloneB.ClonePreB env 8)
      (fun regs m r' m' => CloneT.ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CloneB.cloneBudget 8 regs m) Spec.Runtime.SretVecOut :=
  CloneB.within (cloneUsizeB env hnext) fun hE => cloneUsizeB (env.lowerHeap hE) hnext

theorem cloneEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    CloneB.CloneSpecB env 16 (liftProg fns) Idx.Alloc.Vec.VecE.AsClone.Clone Needs.Alloc.Vec.VecE.AsClone.Clone :=
  CloneB.e_total env _ _ Alloc.Vec.VecE.AsClone.Clone.link Alloc.Vec.VecE.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecE.AsClone.Clone.wf (by decide) (by decide) (by decide) (BoolB0.allocB env hnext)
    (CopyUseT.memcpy env) (RuntimeT.handleError env)

theorem cloneEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.VecE.AsClone.Clone Needs.Alloc.Vec.VecE.AsClone.Clone
      (CloneB.ClonePreB env 16)
      (fun regs m r' m' => CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CloneB.cloneBudget 16 regs m) Spec.Runtime.SretVecOut :=
  CloneB.within (cloneEB env hnext) fun hE => cloneEB (env.lowerHeap hE) hnext

theorem fromElemEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    FromElemB.FromElemSpecB env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal :=
  FromElemB.e_total env _ _ Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.wf (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveEB env hnext) (RuntimeT.handleError env)

theorem fromElemEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal (FromElemB.FromElemPreB env)
      (fun regs m r' m' => CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FromElemB.feBudget regs m) Spec.Runtime.SretVecOut :=
  FromElemB.within (fromElemEB env hnext) fun hE => fromElemEB (env.lowerHeap hE) hnext

end Rv64mc.Table.BoolB1a3

/-- info: 'Rv64mc.Table.BoolB1a3.cloneUsizeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a3.cloneUsizeB

/-- info: 'Rv64mc.Table.BoolB1a3.cloneUsizeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a3.cloneUsizeW

/-- info: 'Rv64mc.Table.BoolB1a3.cloneEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a3.cloneEB

/-- info: 'Rv64mc.Table.BoolB1a3.cloneEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a3.cloneEW

/-- info: 'Rv64mc.Table.BoolB1a3.fromElemEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a3.fromElemEB

/-- info: 'Rv64mc.Table.BoolB1a3.fromElemEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a3.fromElemEW
