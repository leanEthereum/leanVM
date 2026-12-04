/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerS2

  **Labels 666 to 839 of one plain step** (`InnerGoal`, see `Inner.lean`): the high product into the slots, the
  middle product of the limbs' sums and its reversed one.

  ## Main results

  * `inner_s2`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerS3

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Keccak.Open (clZ0 clZ1 clZ2 clZ3)
open Rv64mc.Spec.Field

-- the stage's long symbolic run builds terms deeper than the default recursion limit
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Labels 666 to 839**: from the high limb's products to the middle product's. -/
theorem inner_s2 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat}
    {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link} {nN nM need : Nat} {X : Ctx} {Q : State rvIsa → Prop}
    {ret : Word} {rest : List Frame} {bO : Hole} {k j : Nat} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hI : InAt X bO k j r M)
    (kI : ∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 666 r' M')
    (kL : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 210 r' M')
    {A0 A1 B0 B1 R0 R1 : Word}
    (hA0 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j) 0)).1 = A0)
    (hA1 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j) 0)).2 = A1)
    (hB0 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j + 1) 0)).1 = B0)
    (hB1 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j + 1) 0)).2 = B1)
    (hR0 : (Model.limbs (X.pt.getD k 0)).1 = R0) (hR1 : (Model.limbs (X.pt.getD k 0)).2 = R1)
    {R : Reg → Word} {a1 a2 a3 a4 : Word}
    (hR : R .x2 = X.sp ∧ R .x6 = B1 ^^^ A1 ∧ R .x7 = M.getMem (X.sp + 424#64) ∧
      R .x11 = Model.clmulLow (B1 ^^^ A1).reverse R1.reverse ∧
      R .x13 = (clZ2 (B1 ^^^ A1) R1 &&& M.getMem (X.sp + 432#64)) ∧ R .x14 = M.getMem (X.sp + 432#64) ∧
      R .x15 = (clZ3 (B1 ^^^ A1) R1 &&& M.getMem (X.sp + 464#64)) ∧
      R .x18 = (clZ0 (B1 ^^^ A1) R1 &&& M.getMem (X.sp + 416#64) |||
        clZ1 (B1 ^^^ A1) R1 &&& M.getMem (X.sp + 424#64)) ∧
      R .x27 = M.getMem (X.sp + 464#64) ∧ R .x30 = M.getMem (X.sp + 416#64)) :
    AtO p i Q ret X.top rest 1332 R
      ((((((((((((M.setMem (X.sp + 392#64) (r .x12)).setMem (X.sp + 376#64) A0).setMem (X.sp + 368#64) A1).setMem
        (X.sp + 384#64) (r .x11)).setMem (X.sp + 352#64) a1).setMem (X.sp + 360#64) a2).setMem (X.sp + 328#64)
        (B0 ^^^ A0)).setMem (X.sp + 360#64) (Model.clmulLow (B0 ^^^ A0) R0)).setMem (X.sp + 352#64)
        (Model.clmulLow (B0 ^^^ A0).reverse R0.reverse).reverse).setMem (X.sp + 344#64) a3).setMem (X.sp + 336#64)
        a4).setMem (X.sp + 344#64) (clZ3 (B1 ^^^ A1) R1 &&& M.getMem (X.sp + 464#64))) := by
  in_pre
  unfold AtO at kI kL ⊢
  rv_introT hR
  rv_symTH hp stop [1382]
  refine total_upd .x13 (v := Model.clmulLow (B1 ^^^ A1) R1) ?_ ?_
  · cz_name (B1 ^^^ A1) R1
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [1458]
  refine total_upd .x10 (v := swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
    (bswap (Model.clmulLow (B1 ^^^ A1).reverse R1.reverse)))) ?_ ?_
  · rev_name
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1462]
  refine total_upd .x13 (v := clZ0 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)) ?_ ?_
  · cz_name (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [1474]
  refine total_upd .x10 (v := clZ1 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)) ?_ ?_
  · cz_name (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1478]
  refine total_upd .x13 (v := clZ2 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)) ?_ ?_
  · cz_name (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)
  rw [Tactic.rf_set_x13]
  rv_symTH hp stop [1570]
  refine total_upd .x11 (v := (B1 ^^^ A1 ^^^ (B0 ^^^ A0)).reverse) ?_ ?_
  · rev_name
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1632]
  refine total_upd .x19 (v := clZ3 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)) ?_ ?_
  · cz_name (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)
  rw [Tactic.rf_set_x19]
  rv_symTH hp stop [1676]
  refine total_upd .x11 (v := Model.clmulLow (B1 ^^^ A1 ^^^ (B0 ^^^ A0)).reverse (R0 ^^^ R1).reverse) ?_ ?_
  · cz_name (B1 ^^^ A1 ^^^ (B0 ^^^ A0)).reverse (R0 ^^^ R1).reverse
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1678]
  refine inner_s3 he F hE hI0 kI kL hA0 hA1 hB0 hB1 hR0 hR1 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem; rfl

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
