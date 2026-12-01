/-
  Rv64mc.Table.WhirP8P3f

  WHIR functions, functional total contracts and windowed partial contracts at the image (`liftProg Gen.fns`): each
  function's functional total theorem at its index with the generated link, the stack `Gen.Needs` gives and its
  callees' total theorems, and the windowed partial contract from it by `ofT`. Left as hypotheses: the environment's
  facts the callees take (`clmul_low`'s table through `base_mul` and `K::inv`, the allocator's two facts).

  ## Main results

  * `subspaceRootsF`, `subspaceRootsW`, `subspaceNewF`, `subspaceNewW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.FieldT
import Rv64mc.Table.AllocT
import Rv64mc.Table.MemT6a
import Rv64mc.Table.FieldT6d
import Rv64mc.Proof.Whir.SubspaceRootsW
import Rv64mc.Proof.Whir.SubspaceNewW
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.WhirP8P3f

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `subspace_roots` (function 126) computes `Model.subspaceRootsRust` into a fresh vector. -/
theorem subspaceRootsF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    SubspaceRootsW.FnT env (liftProg fns) Idx.Verifier.Whir.SubspaceRoots Needs.Verifier.Whir.SubspaceRoots :=
  SubspaceRootsW.total env _ _ _ Verifier.Whir.SubspaceRoots.tmpl_eq Verifier.Whir.SubspaceRoots.wf
    (needR := Needs.Alloc.Vec.VecK.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needB := Needs.Verifier.Field.BaseMul)
    (needS := Needs.Verifier.Field.Spread) (needD := Needs.Verifier.Field.Reduce) (needM := Needs.Memmove)
    (needG := Needs.Alloc.RawVec.RawVecK.GrowOne) (needP := Needs.Core.Panicking.PanicNounwindFmt)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AllocT.reserveK env hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (FieldT.baseMul env hd) (FieldT.spread env) (FieldT.reduce env) (MemT6a.memmoveWrapT env)
    (AllocT.growOneK env hnext hend) (RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract** (`Subspace.RootsPost` with `SubspaceRootsT.PreT` and `PostT`). -/
theorem subspaceRootsW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    SubspaceRootsW.specW env (liftProg fns) Idx.Verifier.Whir.SubspaceRoots Needs.Verifier.Whir.SubspaceRoots :=
  SubspaceRootsW.ofT (subspaceRootsF env hd hnext hend)

/-- `Subspace::new` (function 76) computes `Model.SubspaceRust.new` into the slot, both vectors fresh. -/
theorem subspaceNewF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    SubspaceNewW.FnT env (liftProg fns) Idx.Verifier.Whir.Subspace.New Needs.Verifier.Whir.Subspace.New :=
  SubspaceNewW.total env _ _ _ Verifier.Whir.Subspace.New.tmpl_eq Verifier.Whir.Subspace.New.wf
    (needS := Needs.Verifier.Whir.SubspaceRoots) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needR := Needs.Alloc.Vec.VecK.Reserve)
    (needI := Needs.Verifier.Field.K.Inv)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (subspaceRootsF env hd hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (AllocT.reserveK env hnext hend) (FieldT6d.kInv env hd)

/-- **Its windowed partial contract** (`Subspace.NewPost` with `SubspaceNewT.PreT` and `PostT`). -/
theorem subspaceNewW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    SubspaceNewW.specW env (liftProg fns) Idx.Verifier.Whir.Subspace.New Needs.Verifier.Whir.Subspace.New :=
  SubspaceNewW.ofT (subspaceNewF env hd hnext hend)

end Rv64mc.Table.WhirP8P3f

/-- info: 'Rv64mc.Table.WhirP8P3f.subspaceRootsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3f.subspaceRootsF

/-- info: 'Rv64mc.Table.WhirP8P3f.subspaceRootsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3f.subspaceRootsW

/-- info: 'Rv64mc.Table.WhirP8P3f.subspaceNewF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3f.subspaceNewF

/-- info: 'Rv64mc.Table.WhirP8P3f.subspaceNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3f.subspaceNewW
