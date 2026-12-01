/-
  Rv64mc.Table.WhirP8P3d

  WHIR functions, functional total contracts and windowed partial contracts at the image (`liftProg Gen.fns`): each
  function's functional total theorem at its index with the generated link, the stack `Gen.Needs` gives and its
  callees' total theorems, and the windowed partial contract from it by `ofT`. Left as hypotheses: the environment's
  facts the callees take (`WHIR_QUERIES`' tables in the static data, the allocator's two facts).

  ## Main results

  * `deriveConfigF`, `deriveConfigW`, `extRowF`, `extRowW`
-/

import Rv64mc.Table.WhirT
import Rv64mc.Table.AllocT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Whir.DeriveConfigW
import Rv64mc.Proof.Whir.ExtRowW
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.WhirP8P3d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `derive_config` (function 75) computes `Model.deriveConfigRust`. -/
theorem deriveConfigF (hdata : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    DeriveConfigW.FnT env (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig :=
  DeriveConfigW.total env _ _ _ Verifier.Whir.DeriveConfig.tmpl_eq Verifier.Whir.DeriveConfig.wf
    (needQ := Needs.Verifier.Whir.WhirQueries) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needG := Needs.Alloc.RawVec.RawVecUsize.GrowOne) (needP := Needs.Core.Panicking.PanicNounwindFmt)
    (by decide) (by decide) (by decide) (by decide) (WhirT.whirQueries env hdata) (RuntimeT.alloc env hnext hend)
    (AllocT.growOneUsize env hnext hend) (RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract** (`DeriveConfig.Post` with `DeriveConfigT.PreT` and `PostT`). -/
theorem deriveConfigW (hdata : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    DeriveConfigW.specW env (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig :=
  DeriveConfigW.ofT (deriveConfigF env hdata hnext hend)

/-- `ext_row` (function 82) computes `Model.extRowRust` into a fresh vector. -/
theorem extRowF (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    ExtRowW.FnT env (liftProg fns) Idx.Verifier.Whir.ExtRow Needs.Verifier.Whir.ExtRow :=
  ExtRowW.total env _ _ _ Verifier.Whir.ExtRow.tmpl_eq Verifier.Whir.ExtRow.wf
    (needR := Needs.Alloc.Vec.VecE.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (by decide) (by decide) (by decide)
    (AllocT.reserveE env hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)

/-- **Its windowed partial contract** (`ExtRow.Post` with `ExtRowT.PreT` and `PostT`). -/
theorem extRowW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    ExtRowW.specW env (liftProg fns) Idx.Verifier.Whir.ExtRow Needs.Verifier.Whir.ExtRow :=
  ExtRowW.ofT (extRowF env hnext hend)

end Rv64mc.Table.WhirP8P3d

/-- info: 'Rv64mc.Table.WhirP8P3d.deriveConfigF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3d.deriveConfigF

/-- info: 'Rv64mc.Table.WhirP8P3d.deriveConfigW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3d.deriveConfigW

/-- info: 'Rv64mc.Table.WhirP8P3d.extRowF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3d.extRowF

/-- info: 'Rv64mc.Table.WhirP8P3d.extRowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3d.extRowW
