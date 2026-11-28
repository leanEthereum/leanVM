/-
  Rv64mc.Table.BoolB1bI

  Track B1b's allocating field and multilinear functions with no abort at the image (`liftProg Gen.fns`), with
  `BoolB1b2`'s hypotheses `hfe` and `hres` discharged by track B1a's `Table` theorems: `from_elem::<E>`'s second
  contract by `BoolB1a3.fromElemEB` and `Vec<E>::reserve`'s by `BoolB1a.reserveEB`. What remains is `NEXT`'s data
  reference (`hnext`), the clmul table (`hd`) and `Scaled::new`'s divisor (`hdiv`), as at the callers. Each with its
  `within` corollary (`HoldsT.within`), its heap use.

  ## Main results

  * `scaledNewB`, `scaledNewW`, `scalerNewB`, `scalerNewW`, `eqKernelB`, `eqKernelW`, `selectorPointB`,
    `selectorPointW`, `eqAboveB`, `eqAboveW`, `multilinearEvalKB`, `multilinearEvalKW`, `multilinearEvalEB`,
    `multilinearEvalEW`
-/

import Rv64mc.Table.BoolB1b2
import Rv64mc.Table.BoolB1a3

namespace Rv64mc.Table.BoolB1bI

open MachineChecked.RiscV.Lift LeanVM.Parameters Rv64mc.Gen Rv64mc.Proof.Field Rv64mc.Proof.Multilinear
open RiscvZkvm.Rv64
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)

variable (env : Env)

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem selectorPointB :
    SelectorPointB.specB env (liftProg fns) Idx.Verifier.Multilinear.SelectorPoint
      Needs.Verifier.Multilinear.SelectorPoint :=
  BoolB1b2.selectorPointB env hnext fun e h => BoolB1a.reserveEB e h

theorem selectorPointW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.SelectorPoint Needs.Verifier.Multilinear.SelectorPoint
      (SelectorPointB.PreB env)
      (fun regs m r' m' => SelectorPointT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SelectorPointB.spBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  BoolB1b2.selectorPointW env hnext fun e h => BoolB1a.reserveEB e h

theorem eqAboveB (hd : FieldT.ClmulTable env) :
    EqAboveB.specB env (liftProg fns) Idx.Verifier.Multilinear.Placement.EqAbove
      Needs.Verifier.Multilinear.Placement.EqAbove :=
  BoolB1b2.eqAboveB env hnext (fun e h => BoolB1a.reserveEB e h) hd

theorem eqAboveW (hd : FieldT.ClmulTable env) (pt : List E) :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Placement.EqAbove Needs.Verifier.Multilinear.Placement.EqAbove
      (EqAboveB.PreB env pt)
      (fun regs m r' m' => Spec.Multilinear.EqAbove.Post pt regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + EqAboveB.eqAboveBudget regs m) :=
  BoolB1b2.eqAboveW env hnext (fun e h => BoolB1a.reserveEB e h) hd pt

variable
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
include hdiv

theorem scaledNewB :
    ScaledNewB.specB env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New :=
  BoolB1b2.scaledNewB env hdiv (fun e h => BoolB1a3.fromElemEB e h) hnext

theorem scaledNewW :
    HoldsT env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New (ScaledNewB.PreB env)
      (fun regs m r' m' => ScaledNewT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget)
      Spec.Field.Scaled.NewOut :=
  BoolB1b2.scaledNewW env hdiv (fun e h => BoolB1a3.fromElemEB e h) hnext

theorem scalerNewB :
    ScalerNewB.safeB env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New :=
  BoolB1b2.scalerNewB env hdiv (fun e h => BoolB1a3.fromElemEB e h) hnext

theorem scalerNewW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New
      (ScalerNewB.PreB env)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + scaledBudget) Spec.Multilinear.Scaler.NewOut :=
  BoolB1b2.scalerNewW env hdiv (fun e h => BoolB1a3.fromElemEB e h) hnext

variable (hd : FieldT.ClmulTable env)
include hd

theorem eqKernelB :
    EqKernelB.specB env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  BoolB1b2.eqKernelB env hdiv (fun e h => BoolB1a3.fromElemEB e h) hnext hd

theorem eqKernelW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel
      (EqKernelB.PreB env)
      (fun regs m r' m' => EqKernelT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + EqKernelB.eqBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  BoolB1b2.eqKernelW env hdiv (fun e h => BoolB1a3.fromElemEB e h) hnext hd

theorem multilinearEvalKB :
    MultilinearEvalKB.specB env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalK
      Needs.Verifier.Multilinear.MultilinearEvalK :=
  BoolB1b2.multilinearEvalKB env hdiv (fun e h => BoolB1a3.fromElemEB e h) (fun e h => BoolB1a.reserveEB e h)
    hnext hd

theorem multilinearEvalKW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalK Needs.Verifier.Multilinear.MultilinearEvalK
      (MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + MultilinearEvalKB.mlkBudget)
      (Spec.Whir.SretOut 24) :=
  BoolB1b2.multilinearEvalKW env hdiv (fun e h => BoolB1a3.fromElemEB e h) (fun e h => BoolB1a.reserveEB e h)
    hnext hd

theorem multilinearEvalEB :
    MultilinearEvalEB.specB env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  BoolB1b2.multilinearEvalEB env hdiv (fun e h => BoolB1a3.fromElemEB e h) (fun e h => BoolB1a.reserveEB e h)
    hnext hd

theorem multilinearEvalEW :
    HoldsT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE Needs.Verifier.Multilinear.MultilinearEvalE
      (MultilinearEvalEB.PreBP env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + MultilinearEvalEB.mleBudget regs m)
      (Spec.Whir.SretOut 24) :=
  BoolB1b2.multilinearEvalEW env hdiv (fun e h => BoolB1a3.fromElemEB e h) (fun e h => BoolB1a.reserveEB e h)
    hnext hd

end

end Rv64mc.Table.BoolB1bI

/-- info: 'Rv64mc.Table.BoolB1bI.selectorPointB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.selectorPointB

/-- info: 'Rv64mc.Table.BoolB1bI.selectorPointW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.selectorPointW

/-- info: 'Rv64mc.Table.BoolB1bI.eqAboveB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.eqAboveB

/-- info: 'Rv64mc.Table.BoolB1bI.eqAboveW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.eqAboveW

/-- info: 'Rv64mc.Table.BoolB1bI.scaledNewB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.scaledNewB

/-- info: 'Rv64mc.Table.BoolB1bI.scaledNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.scaledNewW

/-- info: 'Rv64mc.Table.BoolB1bI.scalerNewB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.scalerNewB

/-- info: 'Rv64mc.Table.BoolB1bI.scalerNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.scalerNewW

/-- info: 'Rv64mc.Table.BoolB1bI.eqKernelB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.eqKernelB

/-- info: 'Rv64mc.Table.BoolB1bI.eqKernelW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.eqKernelW

/-- info: 'Rv64mc.Table.BoolB1bI.multilinearEvalKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.multilinearEvalKB

/-- info: 'Rv64mc.Table.BoolB1bI.multilinearEvalKW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.multilinearEvalKW

/-- info: 'Rv64mc.Table.BoolB1bI.multilinearEvalEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.multilinearEvalEB

/-- info: 'Rv64mc.Table.BoolB1bI.multilinearEvalEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1bI.multilinearEvalEW
