/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Inner

  **The plain inner loop** (labels 357 to 357 or 110, `InnerGoal`): one step
  `out[j + 2^k] = v · r`, `out[j] = v + v · r` with `v = out[j]` and `r = point[k]`, the product inlined as
  Karatsuba over `clmul_low` of the limbs and their reversals and reduced modulo the field's polynomial; the stages
  `inner_b` .. `inner_f`, closed by `inner_next` and `inner_last`.

  ## Main results

  * `inner`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerB

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.Spec.Field

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

/-! ## Labels 357 to 536: the weight's limbs, the low word's product and its reversed one's classes -/

-- the executor's run over the low word's products and their reversed ones
set_option maxHeartbeats 360000 in
set_option maxRecDepth 20000 in -- the executor's nested chain of register updates and stores over the stretch
set_option rv_sym.heap true in
theorem inner : InnerGoal env p i L nN nM need := by
  intro X Q ret rest bO k j r M he F hE hI hk1 hk2
  generalize hAe : pw bO + BitVec.ofNat 64 (8 + 16 * j) = A
  generalize hTe : pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) = T
  inner_pre
  rw [hAe] at h11
  rw [hTe] at h6
  -- the weight `out[j]`
  have hjl : j < (stepAt X.pt k j).length := by
    rw [stepAt_len, Nat.mod_eq_of_lt (show X.pt.length < 64 from hE.n_lt)]
    exact lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (show k ≤ X.pt.length from hkn.le))
  have hv := hel.2 j (by simpa using hjl)
  simp only [List.getElem_map, EAtH] at hv
  set w := Model.limbs ((stepAt X.pt k j).getD j 0) with hw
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
  have hw0 : M.getMem (A + 18446744073709551608#64) = w.1 := by rw [e0]; exact hv.1
  have hw1 : M.getMem A = w.2 := by rw [e1]; exact hv.2
  have n1 : X.sp + 360#64 ≠ A + 18446744073709551608#64 :=
    Rv64mc.Tactic.ne_of_toNat (by rw [hA0, fr_toNat (o := 360) htop (by norm_num)]; omega)
  have n2 : X.sp + 336#64 ≠ A + 18446744073709551608#64 :=
    Rv64mc.Tactic.ne_of_toNat (by rw [hA0, fr_toNat (o := 336) htop (by norm_num)]; omega)
  have n3 : X.sp + 360#64 ≠ A :=
    Rv64mc.Tactic.ne_of_toNat (by rw [hA1, fr_toNat (o := 360) htop (by norm_num)]; omega)
  have n4 : X.sp + 336#64 ≠ A :=
    Rv64mc.Tactic.ne_of_toNat (by rw [hA1, fr_toNat (o := 336) htop (by norm_num)]; omega)
  have hR := And.intro h2 (And.intro h11 (And.intro h6 (And.intro h9 (And.intro h25 hMk))))
  unfold AtO at hk1 hk2 ⊢
  rv_introT hR
  rv_symTH hp stop [722]
  all_goals try (rw [inWindow_iff, hA0]; omega)
  all_goals try (rw [inWindow_iff, hA1]; omega)
  all_goals try (rw [hA0]; omega)
  all_goals try (rw [hA1]; omega)
  refine total_upd .x28 (v := w.1) ?_ ?_
  · rv_mem; exact hw0
  refine total_upd .x29 (v := w.2) ?_ ?_
  · rv_mem; exact hw1
  rv_symTH hp stop [874]
  refine total_upd .x15 (v := w.1.reverse) ?_ ?_
  · rev_of w.1
  rv_symTH hp stop [952]
  refine total_upd .x10 (v := clZ0 w.1.reverse (Model.limbs sc).1.reverse) ?_ ?_
  · cz_name w.1.reverse (Model.limbs sc).1.reverse
  refine total_upd .x8 (v := clZ1 w.1.reverse (Model.limbs sc).1.reverse) ?_ ?_
  · cz_name w.1.reverse (Model.limbs sc).1.reverse
  refine total_upd .x17 (v := clZ2 w.1.reverse (Model.limbs sc).1.reverse) ?_ ?_
  · cz_name w.1.reverse (Model.limbs sc).1.reverse
  refine total_upd .x15 (v := clZ3 w.1.reverse (Model.limbs sc).1.reverse) ?_ ?_
  · cz_name w.1.reverse (Model.limbs sc).1.reverse
  refine total_upd .x19 (v := clZ2 w.1 (Model.limbs sc).1) ?_ ?_
  · cz_name w.1 (Model.limbs sc).1
  refine total_upd .x11 (v := clZ3 w.1 (Model.limbs sc).1) ?_ ?_
  · cz_name w.1 (Model.limbs sc).1
  rv_symTH hp stop [980]
  refine total_upd .x15 (v := Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse) ?_ ?_
  · cz_name w.1.reverse (Model.limbs sc).1.reverse
  rv_symTH hp stop [1072]
  refine inner_b he F hE hI0 hk1 hk2 hAe hTe hw ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rv_mem; rfl
  · cz_name w.1 (Model.limbs sc).1
  · cz_name w.1 (Model.limbs sc).1
  · rv_name (Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse)
  · rv_mem; rfl
  · rv_mem; rfl
  · nm_mem

end Rv64mc.ProofF.Multilinear.EqKernel

/-- info: 'Rv64mc.ProofF.Multilinear.EqKernel.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.inner
