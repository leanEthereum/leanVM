/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerS3

  **Labels 839 to 947 of one plain step** (`InnerGoal`, see `Inner.lean`): the reversed products completed, Karatsuba
  and the reduction, element `j` stored (`row_c0`, `row_c1`), the index stepped; to the loop's head or the latch
  (`inner_back`, `inner_lt`).

  ## Main results

  * `inner_s3`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerTac

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Keccak.Open (clZ0 clZ1 clZ2 clZ3)
open Rv64mc.Spec.Field

-- the executor's runs over labels 839 to 947, the two words by `row_c0`, `row_c1`, the exits, about 1.5 times the
-- measured use
set_option maxHeartbeats 650000 in
-- the stage's long symbolic run builds terms deeper than the default recursion limit
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Labels 839 to the exits**: the two words, the stores, the branch. -/
theorem inner_s3 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat}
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
    {R : Reg → Word} {a1 a2 a3 a4 a5 a6 a7 : Word}
    (hR : R .x2 = X.sp ∧ R .x6 = M.getMem (X.sp + 464#64) ∧ R .x7 = M.getMem (X.sp + 472#64) ∧
      R .x11 = Model.clmulLow (B1 ^^^ A1 ^^^ (B0 ^^^ A0)).reverse (R0 ^^^ R1).reverse ∧
      R .x12 = (clZ0 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1) &&& M.getMem (X.sp + 416#64) |||
        clZ1 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1) &&& M.getMem (X.sp + 424#64)) ∧
      R .x19 = clZ3 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1) ∧ R .x28 = M.getMem (X.sp + 432#64) ∧
      R .x30 = M.getMem (X.sp + 448#64) ∧ R .x31 = M.getMem (X.sp + 408#64)) :
    AtO p i Q ret X.top rest 1678 R
      (((((((((((((((((M.setMem (X.sp + 392#64) (r .x12)).setMem (X.sp + 376#64) A0).setMem (X.sp + 368#64)
        A1).setMem (X.sp + 384#64) (r .x11)).setMem (X.sp + 352#64) a1).setMem (X.sp + 360#64) a2).setMem
        (X.sp + 328#64) a7).setMem (X.sp + 360#64) (Model.clmulLow (B0 ^^^ A0) R0)).setMem (X.sp + 352#64)
        (Model.clmulLow (B0 ^^^ A0).reverse R0.reverse).reverse).setMem (X.sp + 344#64) a3).setMem (X.sp + 336#64)
        a4).setMem (X.sp + 344#64) (clZ3 (B1 ^^^ A1) R1 &&& M.getMem (X.sp + 464#64))).setMem (X.sp + 336#64)
        (Model.clmulLow (B1 ^^^ A1) R1)).setMem (X.sp + 328#64)
        (swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
          (bswap (Model.clmulLow (B1 ^^^ A1).reverse R1.reverse))))).setMem (X.sp + 304#64) a5).setMem
        (X.sp + 312#64) a6).setMem (X.sp + 320#64) (clZ2 (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1))) := by
  in_pre
  have e472 : M.getMem (X.sp + 472#64) + 2#64 = BitVec.ofNat 64 (2 * (j + 1)) := by
    rw [show M.getMem (X.sp + 472#64) = M.getMem (X.at_ 472) from rfl, h1d8, BitVec.ofNat_add_ofNat]
    exact congrArg _ (by omega)
  have e296 : M.getMem (X.sp + 296#64) = BitVec.ofNat 64 (2 * 2 ^ (X.n - k - 1)) := h128
  unfold AtO at kI kL ⊢
  rv_introT hR
  rv_symTH hp stop [1740]
  refine total_upd .x14 (v := (Model.clmulLow (B1 ^^^ A1).reverse R1.reverse).reverse) ?_ ?_
  · rv_rev
  rw [Tactic.rf_set_x14]
  rv_symTH hp stop [1776]
  refine total_upd .x10 (v := Model.clmulLow (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)) ?_ ?_
  · cz_name (B1 ^^^ A1 ^^^ (B0 ^^^ A0)) (R0 ^^^ R1)
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1792]
  refine total_upd .x11 (v := (Model.clmulLow (B1 ^^^ A1 ^^^ (B0 ^^^ A0)).reverse (R0 ^^^ R1).reverse).reverse) ?_ ?_
  · rv_rev
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [1874]
  refine total_upd .x12 (v := A0 ^^^ (Model.eMul (R0, R1) (B0 ^^^ A0, B1 ^^^ A1)).1) ?_ ?_
  · rv_mem
    rw [← Rv64mc.ProofF.Keccak.Open.row_c0 (B0 ^^^ A0) (B1 ^^^ A1) R0 R1 A0]
    ac_rfl
  rw [Tactic.rf_set_x12]
  refine total_upd .x10 (v := A1 ^^^ (Model.eMul (R0, R1) (B0 ^^^ A0, B1 ^^^ A1)).2) ?_ ?_
  · rv_mem
    simp only [mm464, mm440]
    rw [← Rv64mc.ProofF.Keccak.Open.row_c1 (B0 ^^^ A0) (B1 ^^^ A1) R0 R1 A1 _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
      rfl rfl]
    simp only [clZ3]
    ac_rfl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [666, 210, 1896]
  all_goals try in_side
  · rw [e296, e472] at hc
    refine kI _ _ (inner_back he F hE hI0 ?_ (by simp only [MachineState.code_setMem]) rfl rfl rfl h120
      (by rw [newAt_limbs hA0 hA1 hB0 hB1 hR0 hR1]) (by rw [newAt_limbs hA0 hA1 hB0 hB1 hR0 hR1]) e472 hc)
    rv_frameTH
  · rw [e296, e472] at hc_1
    refine kL _ _ (inner_lt he F hE hI0 ?_ (by simp only [MachineState.code_setMem]) rfl
      (by rw [newAt_limbs hA0 hA1 hB0 hB1 hR0 hR1]) (by rw [newAt_limbs hA0 hA1 hB0 hB1 hR0 hR1]) e472 hc_1)
    rv_frameTH
  · exfalso
    rw [show M.getMem (X.sp + 80#64) = M.getMem (X.at_ 80) from rfl, h50] at hc
    revert hc
    decide

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
