/-
  Rv64mc.Table.BoolB2c3E

  Wave 8's track B2c, third batch: the error word's contracts at the image (`liftProg Gen.fns`), over `NEXT`'s data
  reference (`hnext`), `Scaled::new`'s divisor (`hdiv`) and the clmul table (`hd`), as `BoolB1bI` and `BoolB1b3`:

  * `multilinearEvalEBE`: `multilinear_eval::<E>` (90) with no abort, an `Err`'s first word not `usize::MAX`
    (`MultilinearEvalEBE.specBE`), from `MultilinearEvalEBE.totalE` with `BoolB1bI.multilinearEvalEB`'s callees.
  * `shuntEvalBR`: the `multilinear_eval` collect's `GenericShunt::next` (172) with no abort, its residual holding
    that error where it stops early (`ShuntEvalBR.specBR`), over `multilinearEvalEBE`; with its heap use
    (`shuntEvalWR`, `HoldsT.within`).

  ## Main results

  * `multilinearEvalEBE`, `shuntEvalBR`, `shuntEvalWR`
-/

import Rv64mc.Table.BoolB1b3
import Rv64mc.Proof.Multilinear.ShuntEvalBR

namespace Rv64mc.Table.BoolB2c3E

open MachineChecked.RiscV.Lift LeanVM.Parameters Rv64mc.Gen Rv64mc.Proof.Field Rv64mc.Proof.Multilinear
open RiscvZkvm.Rv64

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hd : FieldT.ClmulTable env)
include hnext hdiv hd

/-- **`multilinear_eval::<E>` with no abort and an `Err`'s first word not `usize::MAX`** (function 90). -/
theorem multilinearEvalEBE :
    MultilinearEvalEBE.specBE env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  MultilinearEvalEBE.totalE env _ _ _ Verifier.Multilinear.MultilinearEvalE.tmpl_eq
    Verifier.Multilinear.MultilinearEvalE.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1b2.allocW env hnext) (BoolB1b2.reserveW env (fun e h => BoolB1a.reserveEB e h) hnext)
    (BoolB1bI.scalerNewW env hnext hdiv) (BoolB1b.scalerMulSafeW env hd)
    (RuntimeT.panicBoundsCheck env) (RuntimeT.handleError env)

/-- **The `multilinear_eval` collect's shunt with no abort and the residual's error word** (function 172). -/
theorem shuntEvalBR :
    ShuntEvalBR.specBR env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next :=
  ShuntEvalBR.totalBR env _ _ _ Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.wf (by decide)
    (multilinearEvalEBE env hnext hdiv hd)

/-- `shuntEvalBR` with its heap use, `shBudget`. -/
theorem shuntEvalWR :
    HoldsT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next (ShuntEvalB.PreB env)
      (fun regs m r' m' => (ShuntEvalT.PostT regs m r' m' ∧ ShuntEvalBR.ResOkE regs m m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + ShuntEvalB.shBudget regs m) ShuntEvalT.OutT :=
  HoldsT.within (Pre := ShuntEvalB.PreB) (B := ShuntEvalB.shBudget) (shuntEvalBR env hnext hdiv hd)
    (fun hE => shuntEvalBR (env.lowerHeap hE) hnext hdiv hd) fun _ _ _ _ _ h hE => ShuntEvalB.preB_lower h hE

end Rv64mc.Table.BoolB2c3E

/--
info: 'Rv64mc.Proof.Multilinear.MultilinearEvalEBE.totalE' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.MultilinearEvalEBE.totalE

/-- info: 'Rv64mc.Proof.Multilinear.ShuntEvalBR.totalBR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ShuntEvalBR.totalBR

/--
info: 'Rv64mc.Table.BoolB2c3E.multilinearEvalEBE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3E.multilinearEvalEBE

/-- info: 'Rv64mc.Table.BoolB2c3E.shuntEvalBR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3E.shuntEvalBR

/-- info: 'Rv64mc.Table.BoolB2c3E.shuntEvalWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3E.shuntEvalWR
