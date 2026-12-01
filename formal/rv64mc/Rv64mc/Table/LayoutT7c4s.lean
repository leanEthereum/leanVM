/-
  Rv64mc.Table.LayoutT7c4s

  Stronger total contracts for `verify_bus_balance`'s side loop at the image (`liftProg Gen.fns`): `Vec<usize>`'s
  `clone` with the clone's capacity (`CloneCap`), and `Form::add_scaled` with `self`'s monomials' buffers tracked
  (`AddScaledFreshT`). Left as hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`) and `clmul_low`'s
  constant in the static data (`FieldT.ClmulTable`, for `E::mul`).

  ## Main results

  * `cloneUsizeCap`, `addScaledFresh`
-/

import Rv64mc.Table.FormT6a
import Rv64mc.Proof.Layout.AddScaledFreshT

namespace Rv64mc.Table.LayoutT7c4s

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`<Vec<usize> as Clone>::clone` at the image** with the clone's capacity. -/
theorem cloneUsizeCap :
    AddScaledFreshT.CloneCap.CloneCapSpecT env 8 (liftProg fns) Idx.Alloc.Vec.VecUsize.AsClone.Clone
      Needs.Alloc.Vec.VecUsize.AsClone.Clone :=
  AddScaledFreshT.CloneCap.usize_total env _ _ Alloc.Vec.VecUsize.AsClone.Clone.link
    Alloc.Vec.VecUsize.AsClone.Clone.tmpl_eq Alloc.Vec.VecUsize.AsClone.Clone.wf (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (CopyUseT.memcpy env) (RuntimeT.handleError env)

/-- **`Form::add_scaled` at the image** (function 163) with `self`'s monomials' buffers tracked, given
    `clmul_low`'s constant in the static data. -/
theorem addScaledFresh (hd : FieldT.ClmulTable env) :
    AddScaledFreshT.SpecT env (liftProg fns) Idx.Verifier.Layout.Form.AddScaled
      Needs.Verifier.Layout.Form.AddScaled :=
  AddScaledFreshT.total env _ _ Verifier.Layout.Form.AddScaled.link Verifier.Layout.Form.AddScaled.tmpl_eq
    Verifier.Layout.Form.AddScaled.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.memcmp env) (FieldT.eMul env hd) (cloneUsizeCap env hnext hend)
    (AllocT.growOneVecUsizeE env hnext hend) (MemT6a.memmoveWrapT env)

end Rv64mc.Table.LayoutT7c4s

/-- info: 'Rv64mc.Table.LayoutT7c4s.cloneUsizeCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7c4s.cloneUsizeCap

/-- info: 'Rv64mc.Table.LayoutT7c4s.addScaledFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7c4s.addScaledFresh
