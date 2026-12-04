/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerD

  **The plain step from label 874** (`InnerGoal`): the middle product's words, the reduction modulo the field's
  polynomial to the words of `r · v` (`Model.eMul`), the stores `out[j + 2^k] = v · r`, `out[j] = v + v · r`, and
  the loop's test, closed by `inner_next` or `inner_last`.

  ## Main results

  * `inner_f`, `fr_e`, `inner_e`, `inner_d`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerTac
import Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerKeep

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.Spec.Field

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

/-! ## From label 979: the loop's test -/

set_option rv_sym.heap true in
/-- **Label 979, the loop's test**: to the next step (`inner_next`) or the pass latch (`inner_last`), from the step's
frame, buffer and registers. -/
theorem inner_f {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {bO : Hole} {k j : Nat}
    {r R : Reg → Word} {M M' : MachineState}
    (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hI : InAt X bO k j r M)
    (hk1 : ∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 714 r' M')
    (hk2 : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M')
    (hF : FrameW (InnerW X bO k j) M M') (hcd : M'.code = M.code) (g2 : R .x2 = X.sp) (hm : Masks R)
    (hv0 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j))
      (Model.limbs ((stepAt X.pt k j).getD j 0 + (stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hv1 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (j + 2 ^ k)))
      (Model.limbs ((stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (g11 : R .x11 = pw bO + BitVec.ofNat 64 (8 + 16 * (j + 1)))
    (g6 : R .x6 = pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + (j + 1)))) (g9 : R .x9 = 0xff00#64)
    (g25 : R .x25 = 0xff000000#64) (g6c : R .x6 = pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) + 16#64)
    (g68 : M'.getMem (X.sp + 104#64) = pw bO + BitVec.ofNat 64 (8 + 32 * 2 ^ k)) :
    AtO p i Q ret X.top rest 1958 R M' := by
  generalize hAe : pw bO + BitVec.ofNat 64 (8 + 16 * j) = A
  generalize hTe : pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) = T
  inner_pre
  unfold AtO at hk1 hk2 ⊢
  rv_symTH hp stop [714, 220]
  all_goals rw [g6c, g2, g68] at hc
  · exact hk1 _ _ (inner_next he F hE hI0 hF hcd g2 hm hv0 hv1
      (lt_of_le_of_ne hj fun e => hc ((inner_cond hk8 hj hpw).2 e)) g11 g6 g9 g25)
  · exact hk2 _ _ (inner_last he F hE hI0 hF hcd g2 hm hv0 hv1 ((inner_cond hk8 hj hpw).1 hc))


-- sixteen stores, each placed by `omega` through the four ranges of `InnerW`
set_option maxHeartbeats 1020000 in
/-- **The step's stores are in `InnerW`**: the loop's scratch words and the two entries, whatever is stored. -/
theorem fr_e {X : Ctx} {bO : Hole} {k j : Nat} {M : MachineState}
    {A T v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : Word} (htop : 0x220 ≤ X.top.toNat)
    (hA1 : A.toNat = bO.addr + 8 + 16 * j) (hA0 : (A + 18446744073709551608#64).toNat = bO.addr + 16 * j)
    (hT1 : T.toNat = bO.addr + 8 + 16 * (2 ^ k + j))
    (hT0 : (T + 18446744073709551608#64).toNat = bO.addr + 16 * (2 ^ k + j)) :
    FrameW (InnerW X bO k j) M
      ((((((((((((((((M.setMem (X.sp + 360#64) v1).setMem (X.sp + 336#64) v2).setMem (X.sp + 320#64) v3).setMem
        (X.sp + 328#64) v4).setMem (X.sp + 328#64) v5).setMem (X.sp + 320#64) v6).setMem (X.sp + 304#64) v7).setMem
        (X.sp + 312#64) v8).setMem (X.sp + 312#64) v9).setMem (X.sp + 304#64) v10).setMem (X.sp + 296#64) v11).setMem
        (X.sp + 288#64) v12).setMem (T + 18446744073709551608#64) v13).setMem T v14).setMem
        (A + 18446744073709551608#64) v15).setMem A v16) := by
  have hs := sp_toNat (X := X) htop
  repeat' (first | exact FrameW.refl _ _ | refine FrameW.setMem ?_ ?_)
  all_goals unfold InnerW
  all_goals first
    | (left; rw [fr_toNat htop (by norm_num)]; omega)
    | (right; left; rw [fr_toNat htop (by norm_num)]; omega)
    | (right; right; left; first | (rw [hA1]; omega) | (rw [hA0]; omega))
    | (right; right; right; first | (rw [hT1]; omega) | (rw [hT0]; omega))

/-! ## From label 965: the stores, the exits -/

-- the executor's run over the stores, their side goals and the step's frame and buffer
set_option maxHeartbeats 1350000 in
set_option maxRecDepth 20000 in -- the executor's nested chain of register updates and stores over the stretch
set_option rv_sym.heap true in
/-- **Label 965 to the exits**: `out[2^k + j] = h`, `out[j] = v + h` for `h = v · r`, the cursors stepped. -/
theorem inner_e {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {bO : Hole} {k j : Nat}
    {r : Reg → Word} {M : MachineState} {A T : Word} {w : Model.Limbs}
    (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hI : InAt X bO k j r M)
    (hk1 : ∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 714 r' M')
    (hk2 : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M')
    (hAe : pw bO + BitVec.ofNat 64 (8 + 16 * j) = A) (hTe : pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) = T)
    (hw : w = Model.limbs ((stepAt X.pt k j).getD j 0)) {R : Reg → Word}
    {a1 a2 v138 : Word} (h138 : v138 = (clZ3 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x8888888888888888#64))
    {h0 h1 : Word}
    (hh : Model.eMul ((Model.limbs (X.pt.getD k 0)).1, (Model.limbs (X.pt.getD k 0)).2) (w.1, w.2) = (h0, h1))
    (hR : R .x2 = X.sp ∧ R .x6 = T ∧ R .x9 = 0xff00#64 ∧ R .x10 = h1 ∧ R .x12 = h0 ∧
      R .x18 = 0x1111111111111111#64 ∧ R .x23 = 0xff0000#64 ∧ R .x25 = 0xff000000#64 ∧
      R .x26 = 0x4444444444444444#64 ∧ R .x27 = 0x2222222222222222#64) :
    AtO p i Q ret X.top rest 1930 R
      ((((((((((((M.setMem (X.sp + 360#64) A).setMem (X.sp + 336#64) T).setMem (X.sp + 320#64) a1).setMem
        (X.sp + 328#64) a2).setMem (X.sp + 328#64) (Model.clmulLow w.1 (Model.limbs (X.pt.getD k 0)).1)).setMem
        (X.sp + 320#64) (Model.clmulLow w.1.reverse (Model.limbs (X.pt.getD k 0)).1.reverse).reverse).setMem
        (X.sp + 304#64) (clZ0 w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 312#64)
        (clZ1 w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 312#64) v138).setMem (X.sp + 304#64)
        (Model.clmulLow w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 296#64)
        (swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
          (bswap (Model.clmulLow w.2.reverse (Model.limbs (X.pt.getD k 0)).2.reverse))))).setMem (X.sp + 288#64)
        (clZ1 (w.2 ^^^ w.1) ((Model.limbs (X.pt.getD k 0)).1 ^^^ (Model.limbs (X.pt.getD k 0)).2)))
:= by
  inner_pre
  rw [hAe] at h11
  rw [hTe] at h6
  subst h138
  simp only [Ctx.at_] at h68
  clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
  unfold AtO at hk1 hk2 ⊢
  rv_introT hR
  rv_symTH hp stop [1958]
  all_goals try (rw [inWindow_iff, hT0]; omega)
  all_goals try (rw [inWindow_iff, hT1]; omega)
  all_goals try (rw [inWindow_iff, hA0]; omega)
  all_goals try (rw [inWindow_iff, hA1]; omega)
  all_goals try (rw [hT0]; omega)
  all_goals try (rw [hT1]; omega)
  all_goals try (rw [hA0]; omega)
  all_goals try (rw [hA1]; omega)
  all_goals try (exact (WindowsH.after hwin (by simp only [MachineState.code_setMem]; exact hcode)).noCodeAt
                    (by rw [inWindow_iff, hT0]; omega) (by decide))
  all_goals try (exact (WindowsH.after hwin (by simp only [MachineState.code_setMem]; exact hcode)).noCodeAt
                    (by rw [inWindow_iff, hT1]; omega) (by decide))
  all_goals try (exact (WindowsH.after hwin (by simp only [MachineState.code_setMem]; exact hcode)).noCodeAt
                    (by rw [inWindow_iff, hA0]; omega) (by decide))
  all_goals try (exact (WindowsH.after hwin (by simp only [MachineState.code_setMem]; exact hcode)).noCodeAt
                    (by rw [inWindow_iff, hA1]; omega) (by decide))
  -- the weight `out[j]` and the entry `out[2^k + j]`'s place, after the run
  have hjl : j < (stepAt X.pt k j).length := by
    rw [stepAt_len, Nat.mod_eq_of_lt (show X.pt.length < 64 from hE.n_lt)]
    exact lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (show k ≤ X.pt.length from hkn.le))
  have hv := hel.2 j (by simpa using hjl)
  simp only [List.getElem_map, EAtH] at hv
  have hwj : Model.limbs (stepAt X.pt k j)[j] = w := by
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
  rw [hwj] at hv
  have e0 : A + 18446744073709551608#64 =
      pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 := by
    apply BitVec.eq_of_toNat_eq; rw [hA0]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, BitVec.toNat_add, BitVec.toNat_ofNat, hpw]; omega
  have e1 : A = pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 := by
    apply BitVec.eq_of_toNat_eq; rw [hA1]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, BitVec.toNat_add, BitVec.toNat_ofNat, hpw]; omega
  have e2 : T + 18446744073709551608#64 =
      pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (j + 2 ^ k)) + BitVec.ofNat 64 GenF.Layouts.E.c0 := by
    apply BitVec.eq_of_toNat_eq; rw [hT0]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, BitVec.toNat_add, BitVec.toNat_ofNat, hpw]; omega
  have e3 : T = pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (j + 2 ^ k)) +
      BitVec.ofNat 64 GenF.Layouts.E.c1 := by
    apply BitVec.eq_of_toNat_eq; rw [hT1]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, BitVec.toNat_add, BitVec.toNat_ofNat, hpw]; omega
  have hw0 : M.getMem (A + 18446744073709551608#64) = w.1 := by rw [e0]; exact hv.1
  have hw1 : M.getMem A = w.2 := by rw [e1]; exact hv.2
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  refine inner_f he F hE hI0 hk1 hk2 (fr_e htop hA1 hA0 hT1 hT0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [MachineState.code_setMem]
  · rv_mem
    rfl
  · unfold Masks
    nm_mask
    exact ⟨trivial, trivial, trivial, trivial⟩
  · unfold EAtH
    rw [← e0, ← e1, step_limbs_v, step_limbs_h, ← hw, ← hsc, hh]
    rv_mem
    simp only [hw0, hw1]
    exact ⟨trivial, trivial⟩
  · unfold EAtH
    rw [← e2, ← e3, step_limbs_h, ← hw, ← hsc, hh]
    rv_mem
    exact ⟨rfl, rfl⟩
  · rv_mem
    rw [← hAe]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]
    omega
  · rv_mem
    rw [← hTe]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]
    omega
  · nm_mask
  · nm_mask
  · rv_mem
    rw [← hTe]
  · rv_mem
    exact h68

/-! ## From label 874: the middle product's words, the reduction -/

set_option maxRecDepth 20000 in -- the executor's nested chain of register updates and stores over the stretch
set_option rv_sym.heap true in
/-- **Label 874 to the exits.** -/
theorem inner_d {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {bO : Hole} {k j : Nat}
    {r : Reg → Word} {M : MachineState} {A T : Word} {w : Model.Limbs}
    (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hI : InAt X bO k j r M)
    (hk1 : ∀ r' M', InAt X bO k (j + 1) r' M' → AtO p i Q ret X.top rest 714 r' M')
    (hk2 : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M')
    (hAe : pw bO + BitVec.ofNat 64 (8 + 16 * j) = A) (hTe : pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) = T)
    (hw : w = Model.limbs ((stepAt X.pt k j).getD j 0)) {R : Reg → Word}
    {a1 a2 v138 : Word} (h138 : v138 = (clZ3 w.2 (Model.limbs (X.pt.getD k 0)).2 &&& 0x8888888888888888#64))
    (hR : R .x1 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x2 = X.sp ∧ R .x9 = 0xff00#64 ∧
      R .x10 = Model.clmulLow (w.2 ^^^ w.1).reverse
        ((Model.limbs (X.pt.getD k 0)).1 ^^^ (Model.limbs (X.pt.getD k 0)).2).reverse ∧
      R .x11 = (clZ0 (w.2 ^^^ w.1) ((Model.limbs (X.pt.getD k 0)).1 ^^^ (Model.limbs (X.pt.getD k 0)).2) &&&
        0x1111111111111111#64) ∧
      R .x13 = clZ3 (w.2 ^^^ w.1) ((Model.limbs (X.pt.getD k 0)).1 ^^^ (Model.limbs (X.pt.getD k 0)).2) ∧
      R .x14 = 0x8888888888888888#64 ∧ R .x18 = 0x1111111111111111#64 ∧
      R .x19 = clZ2 (w.2 ^^^ w.1) ((Model.limbs (X.pt.getD k 0)).1 ^^^ (Model.limbs (X.pt.getD k 0)).2) ∧
      R .x23 = 0xff0000#64 ∧ R .x25 = 0xff000000#64 ∧ R .x26 = 0x4444444444444444#64 ∧
      R .x27 = 0x2222222222222222#64 ∧ R .x29 = 0x5555555555555555#64 ∧ R .x31 = 0x3333333333333333#64) :
    AtO p i Q ret X.top rest 1748 R
      ((((((((((((M.setMem (X.sp + 360#64) A).setMem (X.sp + 336#64) T).setMem (X.sp + 320#64) a1).setMem
        (X.sp + 328#64) a2).setMem (X.sp + 328#64) (Model.clmulLow w.1 (Model.limbs (X.pt.getD k 0)).1)).setMem
        (X.sp + 320#64) (Model.clmulLow w.1.reverse (Model.limbs (X.pt.getD k 0)).1.reverse).reverse).setMem
        (X.sp + 304#64) (clZ0 w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 312#64)
        (clZ1 w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 312#64) v138).setMem (X.sp + 304#64)
        (Model.clmulLow w.2 (Model.limbs (X.pt.getD k 0)).2)).setMem (X.sp + 296#64)
        (swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
          (bswap (Model.clmulLow w.2.reverse (Model.limbs (X.pt.getD k 0)).2.reverse))))).setMem (X.sp + 288#64)
        (clZ1 (w.2 ^^^ w.1) ((Model.limbs (X.pt.getD k 0)).1 ^^^ (Model.limbs (X.pt.getD k 0)).2)))
 := by
  inner_pre
  rw [hAe] at h11
  rw [hTe] at h6
  subst h138
  unfold AtO at hk1 hk2 ⊢
  rv_introT hR
  rv_symTH hp stop [1810]
  refine total_upd .x5 (v := (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse).reverse) ?_ ?_
  · rev_of (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse)
  rv_symTH hp stop [1832]
  refine total_upd .x11 (v := Model.clmulLow (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)) ?_ ?_
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  rv_symTH hp stop [1860]
  refine total_upd .x12 (v := (Model.clmulLow (w.2 ^^^ w.1).reverse
    ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse).reverse) ?_ ?_
  · rev_of (Model.clmulLow (w.2 ^^^ w.1).reverse ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse)
  rv_symTH hp stop [1930]
  refine inner_e he F hE hI0 hk1 hk2 hAe hTe hw rfl Prod.mk.eta.symm
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · h_name
  · h_name
  all_goals rfl

end Rv64mc.ProofF.Multilinear.EqKernel
