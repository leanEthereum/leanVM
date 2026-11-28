/-
  Rv64mc.Table.WhirP8P3h

  `ring_switch.rs` functions, functional total contracts and windowed partial contracts at the image
  (`liftProg Gen.fns`): each function's functional total theorem at its index with the generated link, the stack
  `Gen.Needs` gives and its callees' total theorems, and the windowed partial contract from it by `ofT`. Left as
  hypotheses: the environment's facts the callees take (`clmul_low`'s constant, the allocator's two facts).

  ## Main results

  * `ringTargetF`, `ringTargetW`, `ringCoefficientsF`, `ringCoefficientsW`
-/

import Rv64mc.Table.WhirT
import Rv64mc.Table.AllocT
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.FieldT
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Whir.RingTargetW
import Rv64mc.Proof.Whir.RingCoefficientsW
import Rv64mc.Gen.Link.Verifier.RingSwitch

namespace Rv64mc.Table.WhirP8P3h

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `ring_target` (function 134) computes `Model.ringTargetRust`. -/
theorem ringTargetF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    RingTargetW.FnT env (liftProg fns) Idx.Verifier.RingSwitch.RingTarget Needs.Verifier.RingSwitch.RingTarget :=
  RingTargetW.total env _ _ _ Verifier.RingSwitch.RingTarget.tmpl_eq Verifier.RingSwitch.RingTarget.wf
    (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc) (needH := Needs.Alloc.RawVec.HandleError)
    (needR := Needs.Alloc.Vec.VecE.Reserve) (needS := Needs.Verifier.RingSwitch.RingPsi)
    (needF := Needs.Verifier.RingSwitch.Frobenius8) (needP := Needs.Verifier.Multilinear.PolyEval)
    (needU := Needs.Verifier.Field.E.AsMul.Mul)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env) (AllocT.reserveE env hnext hend)
    (MultilinearT6e.ringPsiOwn env hd) (WhirT.frobenius8 env) (MultilinearT6e.polyEvalOwn env hd)
    (FieldT.eMul env hd)

/-- **Its windowed partial contract** (`RingSwitch.TargetPost` from `RingTargetT.PreT` and `TargetPreR`). -/
theorem ringTargetW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    RingTargetW.specW env (liftProg fns) Idx.Verifier.RingSwitch.RingTarget Needs.Verifier.RingSwitch.RingTarget :=
  RingTargetW.ofT (ringTargetF env hd hnext hend)

/-- `ring_coefficients` (function 133) computes `Model.ringCoefficientsRust` into a fresh vector. -/
theorem ringCoefficientsF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    RingCoefficientsW.FnT env (liftProg fns) Idx.Verifier.RingSwitch.RingCoefficients
      Needs.Verifier.RingSwitch.RingCoefficients :=
  RingCoefficientsW.total env _ _ _ Verifier.RingSwitch.RingCoefficients.tmpl_eq
    Verifier.RingSwitch.RingCoefficients.wf
    (needR := Needs.Alloc.Vec.VecE.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needU := Needs.Verifier.Field.E.AsMul.Mul)
    (needF := Needs.Verifier.RingSwitch.Frobenius8) (needM := Needs.Memcpy)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AllocT.reserveE env hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (FieldT.eMul env hd) (WhirT.frobenius8 env) (CopyUseT.memcpy env)

/-- **Its windowed partial contract** (`RingSwitch.CoefficientsPost` with `RingCoefficientsT.PostT`, from
    `RingCoefficientsT.PreT` and `CoefficientsPreAl`). -/
theorem ringCoefficientsW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    RingCoefficientsW.specW env (liftProg fns) Idx.Verifier.RingSwitch.RingCoefficients
      Needs.Verifier.RingSwitch.RingCoefficients :=
  RingCoefficientsW.ofT (ringCoefficientsF env hd hnext hend)

end Rv64mc.Table.WhirP8P3h

/-- info: 'Rv64mc.Table.WhirP8P3h.ringTargetF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3h.ringTargetF

/-- info: 'Rv64mc.Table.WhirP8P3h.ringTargetW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3h.ringTargetW

/-- info: 'Rv64mc.Table.WhirP8P3h.ringCoefficientsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3h.ringCoefficientsF

/-- info: 'Rv64mc.Table.WhirP8P3h.ringCoefficientsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3h.ringCoefficientsW
