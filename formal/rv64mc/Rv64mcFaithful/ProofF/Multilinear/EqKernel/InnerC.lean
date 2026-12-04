/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerC

  **The plain step from label 684** (`InnerGoal`): the high product's reversed one, the high products' words and the
  middle product, to `inner_d`.

  ## Main results

  * `inner_c2`, `inner_c`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerD

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.Spec.Field

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

/-! ## From label 726: the high products' words, the middle product -/

set_option maxRecDepth 20000 in -- the executor's nested chain of register updates and stores over the stretch
set_option rv_sym.heap true in
/-- **Label 726 to the exits.** -/
theorem inner_c2 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {bO : Hole} {k j : Nat}
    {r : Reg → Word} {M : MachineState} {A T : Word} {w : Model.Limbs}
    (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hI : InAt X bO k j r M)
    (hk1 : ∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 714 r' M')
    (hk2 : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M')
    (hAe : pw bO + BitVec.ofNat 64 (8 + 16 * j) = A) (hTe : pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) = T)
    (hw : w = Model.limbs ((stepAt X.pt k j).getD j 0)) {R : Reg → Word}
    {a1 a2 v138 : Word} (h138 : v138 = (clZ3 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x8888888888888888#64))
    (hR : R .x1 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x2 = X.sp ∧
      R .x11 = swapBits 4 0x0f0f0f0f0f0f0f0f#64
        (bswap (Model.clmulLow w.2.reverse (Model.limbs (X.pt.getD k 0)).2.reverse)) ∧
      R .x12 = (clZ2 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x4444444444444444#64 |||
        clZ3 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x8888888888888888#64) ∧
      R .x19 = (clZ0 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x1111111111111111#64 |||
        clZ1 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x2222222222222222#64) ∧
      R .x21 = 0x3333333333333333#64 ∧ R .x28 = w.1 ∧ R .x29 = w.2) :
    AtO p i Q ret X.top rest 1452 R
      (((((((((M.setMem (X.sp + 360#64) A).setMem (X.sp + 336#64) T).setMem (X.sp + 320#64) a1).setMem
        (X.sp + 328#64) a2).setMem (X.sp + 328#64) (Model.clmulLow w.1 (Model.limbs (X.pt.getD k 0)).1)).setMem
        (X.sp + 320#64) (Model.clmulLow w.1.reverse (Model.limbs (X.pt.getD k 0)).1.reverse).reverse).setMem
        (X.sp + 304#64) (clZ0 w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 312#64)
        (clZ1 w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 312#64) v138)
 := by
  inner_pre
  rw [hAe] at h11
  rw [hTe] at h6
  subst h138
  unfold AtO at hk1 hk2 ⊢
  rv_introT hR
  rv_symTH hp stop [1514]
  refine total_upd .x12 (v := Model.clmulLow w.2 (Model.limbs sc).2) ?_ ?_
  · cz_name w.2 (Model.limbs sc).2
  rv_symTH hp stop [1518]
  refine total_upd .x12 (v := swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
    (bswap (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse)))) ?_ ?_
  · rv_name (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse)
  rv_symTH hp stop [1532]
  refine total_upd .x12 (v := clZ1 (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)) ?_ ?_
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  rv_symTH hp stop [1634]
  refine total_upd .x10 (v := (w.2 ^^^ w.1).reverse) ?_ ?_
  · rev_of (w.2 ^^^ w.1)
  rv_symTH hp stop [1748]
  refine inner_d he F hE hI0 hk1 hk2 hAe hTe hw rfl
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nm_mem
  · rv_mem; rfl
  · nm_mem
  · cz_name (w.2 ^^^ w.1).reverse ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  · nm_mem
  · nm_mem
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  · rv_mem; rfl
  · nm_mem
  · nm_mem
  · nm_mem
  · nm_mem
  · nm_mem

/-! ## From label 684: the high product's reversed one, its first stages -/

set_option maxRecDepth 20000 in -- the executor's nested chain of register updates and stores over the stretch
set_option rv_sym.heap true in
/-- **Label 684 to the exits.** -/
theorem inner_c {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {bO : Hole} {k j : Nat}
    {r : Reg → Word} {M : MachineState} {A T : Word} {w : Model.Limbs}
    (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hI : InAt X bO k j r M)
    (hk1 : ∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 714 r' M')
    (hk2 : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M')
    (hAe : pw bO + BitVec.ofNat 64 (8 + 16 * j) = A) (hTe : pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) = T)
    (hw : w = Model.limbs ((stepAt X.pt k j).getD j 0)) {R : Reg → Word} {a1 a2 : Word}
    (hR : R .x2 = X.sp ∧ R .x10 = clZ3 w.2 (Model.limbs (X.pt.getD k 0)).2 ∧
      R .x11 = Model.clmulLow w.2.reverse (Model.limbs (X.pt.getD k 0)).2.reverse ∧
      R .x12 = (clZ0 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x1111111111111111#64) ∧
      R .x20 = clZ2 w.2 (Model.limbs (X.pt.getD k 0)).2 ∧ R .x21 = 0x3333333333333333#64 ∧
      R .x28 = w.1 ∧ R .x29 = w.2 ∧ R .x31 = 0x0f0f0f0f0f0f0f0f#64) :
    AtO p i Q ret X.top rest 1368 R
      ((((((((M.setMem (X.sp + 360#64) A).setMem (X.sp + 336#64) T).setMem (X.sp + 320#64) a1).setMem (X.sp + 328#64)
        a2).setMem (X.sp + 328#64) (Model.clmulLow w.1 (Model.limbs (X.pt.getD k 0)).1)).setMem (X.sp + 320#64)
        (Model.clmulLow w.1.reverse (Model.limbs (X.pt.getD k 0)).1.reverse).reverse).setMem (X.sp + 304#64)
        (clZ0 w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 312#64) (clZ1 w.2 (Model.limbs (X.pt.getD k 0)).2))
 := by
  inner_pre
  rw [hAe] at h11
  rw [hTe] at h6
  unfold AtO at hk1 hk2 ⊢
  rv_introT hR
  rv_symTH hp stop [1452]
  refine inner_c2 he F hE hI0 hk1 hk2 hAe hTe hw (by rw [mm408]) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_name (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse)
  · nm_mem; rfl
  · nm_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl

end Rv64mc.ProofF.Multilinear.EqKernel
