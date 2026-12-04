/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerB

  **The plain step from label 536** (`InnerGoal`): the low products' words, the high word's product and its reversed
  one, to `inner_c`.

  ## Main results

  * `inner_b`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerC

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.Spec.Field

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

/-! ## From label 536: the low products' words, the high word's product and its reversed one -/

set_option maxRecDepth 20000 in -- the executor's nested chain of register updates and stores over the stretch
set_option rv_sym.heap true in
/-- **Label 536 to the exits.** -/
theorem inner_b {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {bO : Hole} {k j : Nat}
    {r : Reg → Word} {M : MachineState} {A T : Word} {w : Model.Limbs}
    (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hI : InAt X bO k j r M)
    (hk1 : ∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 714 r' M')
    (hk2 : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M')
    (hAe : pw bO + BitVec.ofNat 64 (8 + 16 * j) = A) (hTe : pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) = T)
    (hw : w = Model.limbs ((stepAt X.pt k j).getD j 0)) {R : Reg → Word} {a1 a2 : Word}
    (hR : R .x2 = X.sp ∧
      R .x10 = (clZ0 w.1 (Model.limbs (X.pt.getD k 0)).1 &&& 0x1111111111111111#64 |||
        clZ1 w.1 (Model.limbs (X.pt.getD k 0)).1 &&& 0x2222222222222222#64) ∧
      R .x11 = (clZ2 w.1 (Model.limbs (X.pt.getD k 0)).1 &&& 0x4444444444444444#64 |||
        clZ3 w.1 (Model.limbs (X.pt.getD k 0)).1 &&& 0x8888888888888888#64) ∧
      R .x15 = swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
        (bswap (Model.clmulLow w.1.reverse (Model.limbs (X.pt.getD k 0)).1.reverse))) ∧
      R .x28 = w.1 ∧ R .x29 = w.2 ∧ R .x30 = 0x3333333333333333#64) :
    AtO p i Q ret X.top rest 1072 R
      ((((M.setMem (X.sp + 360#64) A).setMem (X.sp + 336#64) T).setMem (X.sp + 320#64) a1).setMem (X.sp + 328#64)
        a2) := by
  inner_pre
  rw [hAe] at h11
  rw [hTe] at h6
  unfold AtO at hk1 hk2 ⊢
  rv_introT hR
  rv_symTH hp stop [1132]
  refine total_upd .x10 (v := Model.clmulLow w.1 (Model.limbs sc).1) ?_ ?_
  · cz_name w.1 (Model.limbs sc).1
  rv_symTH hp stop [1136]
  refine total_upd .x10 (v := (Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse).reverse) ?_ ?_
  · rev_of (Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse)
  rv_symTH hp stop [1148]
  refine total_upd .x10 (v := clZ0 w.2 (Model.limbs sc).2) ?_ ?_
  · cz_name w.2 (Model.limbs sc).2
  rv_symTH hp stop [1152]
  refine total_upd .x10 (v := clZ1 w.2 (Model.limbs sc).2) ?_ ?_
  · cz_name w.2 (Model.limbs sc).2
  rv_symTH hp stop [1256]
  refine total_upd .x11 (v := w.2.reverse) ?_ ?_
  · rev_of w.2
  rv_symTH hp stop [1368]
  refine inner_c he F hE hI0 hk1 hk2 hAe hTe hw ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rv_mem; rfl
  · cz_name w.2 (Model.limbs sc).2
  · cz_name w.2.reverse (Model.limbs sc).2.reverse
  · cz_name w.2 (Model.limbs sc).2
  · cz_name w.2 (Model.limbs sc).2
  · nm_mem
  · rv_mem; rfl
  · rv_mem; rfl
  · nm_mem

end Rv64mc.ProofF.Multilinear.EqKernel
