/-
  Rv64mc.Table.BoolB1b2

  Track B1b's allocating field and multilinear functions with no abort at the image (`liftProg Gen.fns`), over
  `from_elem::<E>`'s second contract (`FromElemStatedB.FromElemSpecB`, track B1a's), taken as the hypothesis `hfe`
  in the form B1a's `Table` theorem will have it: over every `env` whose `NEXT` is the allocator's. Each with its
  `within` corollary (`HoldsT.within`), its heap use:

  * `scaledNewB`, `scaledNewW`: `Scaled::new` under `Fits` of `scaledBudget`.
  * `scalerNewB`, `scalerNewW`: `Scaler::new` likewise.
  * `eqKernelB`, `eqKernelW`: `eq_kernel` under `Fits` of `eqBudget`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1b
import Rv64mc.Proof.Multilinear.EqKernelB
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.BoolB1b2

open MachineChecked.RiscV.Lift LeanVM.Parameters Rv64mc.Gen Rv64mc.Proof.Field Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Runtime.FromElemStatedB (FromElemSpecB FromElemSpecBW FromElemPreB fromElemBudget)
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)

variable (env : Env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hfe : ∀ e : Env, VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e.nextAddr →
    FromElemSpecB e (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hdiv hfe hnext

theorem scaledNewB :
    ScaledNewB.specB env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New :=
  ScaledNewB.total env _ _ _ Verifier.Field.Scaled.New.tmpl_eq Verifier.Field.Scaled.New.wf hdiv
    (needF := Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal) (by decide) (hfe env hnext)

theorem scaledNewW :
    HoldsT env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New (ScaledNewB.PreB env)
      (fun regs m r' m' => ScaledNewT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget)
      Spec.Field.Scaled.NewOut :=
  HoldsT.within (Pre := ScaledNewB.PreB) (B := fun _ _ => scaledBudget) (scaledNewB env hdiv hfe hnext)
    (fun hE => scaledNewB (env.lowerHeap hE) hdiv hfe hnext) fun _ _ _ _ _ h hE => ScaledNewB.preB_lower h hE

theorem scalerNewB :
    ScalerNewB.safeB env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New :=
  ScalerNewB.safe env _ _ _ Verifier.Multilinear.Scaler.New.tmpl_eq Verifier.Multilinear.Scaler.New.wf (by decide)
    (scaledNewB env hdiv hfe hnext)

theorem scalerNewW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New
      (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut :=
  HoldsT.within (Pre := ScalerNewB.PreB) (B := fun _ _ => scaledBudget) (scalerNewB env hdiv hfe hnext)
    (fun hE => scalerNewB (env.lowerHeap hE) hdiv hfe hnext) fun _ _ _ _ _ h hE => ScalerNewB.preB_lower h hE

omit hdiv in
/-- `from_elem::<E>` with its heap use. -/
theorem fromElemW :
    FromElemSpecBW env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal :=
  HoldsT.within (Pre := FromElemPreB) (B := fromElemBudget) (hfe env hnext)
    (fun hE => hfe (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => Proof.Runtime.FromElemStatedB.preB_lower h hE

theorem eqKernelB (hd : FieldT.ClmulTable env) :
    EqKernelB.specB env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  EqKernelB.total env _ _ _ Verifier.Multilinear.EqKernel.tmpl_eq Verifier.Multilinear.EqKernel.wf (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fromElemW env hfe hnext)
    (scalerNewW env hdiv hfe hnext) (BoolB1b.scalerMulSafeW env hd) (RuntimeT.sliceIndexFail env)
    (RuntimeT.panicFmt env) (RuntimeT.panicBoundsCheck env)

theorem eqKernelW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel
      (EqKernelB.PreB env)
      (fun regs m r' m' => EqKernelT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + EqKernelB.eqBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := EqKernelB.PreB) (B := EqKernelB.eqBudget) (eqKernelB env hdiv hfe hnext hd)
    (fun hE => eqKernelB (env.lowerHeap hE) hdiv hfe hnext hd) fun _ _ _ _ _ h hE => EqKernelB.preB_lower h hE

end Rv64mc.Table.BoolB1b2

/-- info: 'Rv64mc.Table.BoolB1b2.scaledNewB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scaledNewB

/-- info: 'Rv64mc.Table.BoolB1b2.scaledNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scaledNewW

/-- info: 'Rv64mc.Table.BoolB1b2.scalerNewB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scalerNewB

/-- info: 'Rv64mc.Table.BoolB1b2.scalerNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.scalerNewW

/-- info: 'Rv64mc.Table.BoolB1b2.fromElemW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.fromElemW

/-- info: 'Rv64mc.Table.BoolB1b2.eqKernelB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.eqKernelB

/-- info: 'Rv64mc.Table.BoolB1b2.eqKernelW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1b2.eqKernelW
