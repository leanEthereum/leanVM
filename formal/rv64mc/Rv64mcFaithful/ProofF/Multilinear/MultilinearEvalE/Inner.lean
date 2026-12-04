/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Inner

  **`InnerGoal`: one step of a plain pass** (labels 333 to 947, 613 straight-line instructions): `cur[2j]` and
  `cur[2j + 1]` loaded, their sum `u` multiplied by `r = point[k]` with `clmul` inlined (three carry-less products,
  each `clmul_low` of the operands and of their bit reversals, against `r`'s 24 pieces in the frame), reduced, added
  to `cur[2j]` and stored as element `j`; then to the next step or the latch.

  The step runs in four stages, cut where few registers are live: `inner` to label 485, `inner_s1` to 666, `inner_s2`
  to 839, `inner_s3` to the exits (`InnerS1.lean` to `InnerS3.lean`). Each stage lemma starts from the executor's state
  at its cut: the stores so far (the dead ones as variables) and the live registers by their values. Within a stage
  the executor stops where a register holds a whole `clmul_low`, a class sum (`clZ0` .. `clZ3`, `Keccak/Open/ModelCl`)
  or a bit reversal, and names it (`total_upd`). The two words stored are `keccak::open`'s same product (`row_c0`,
  `row_c1`, `Keccak/Open/ModelProd`), and `InnerClose.lean` gives the next cut.

  ## Main results

  * `inner`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerS1

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Keccak.Open (clZ0 clZ1 clZ2 clZ3)
open Rv64mc.Spec.Field

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
  {nN nM need : Nat}

-- the executor's runs over labels 333 to 485 and the stage's names, about 1.5 times the measured use
set_option maxHeartbeats 780000 in
-- the stage's long symbolic run builds terms deeper than the default recursion limit
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **One step of a plain pass**, labels 333 to 485: the elements' limbs, `u`'s low limb's product and its reversed
one. -/
theorem inner : InnerGoal env p i L nN nM need := by
  intro X Q ret rest bO k j r M he F hE hI kI kL
  generalize hR0 : (Model.limbs (X.pt.getD k 0)).1 = R0
  generalize hR1 : (Model.limbs (X.pt.getD k 0)).2 = R1
  in_pre
  generalize hA0 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j) 0)).1 = A0 at rd0
  generalize hA1 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j) 0)).2 = A1 at rd1
  generalize hB0 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j + 1) 0)).1 = B0 at rd2
  generalize hB1 : (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j + 1) 0)).2 = B1 at rd3
  unfold AtO at kI kL ⊢
  have hR := And.intro h2 h20
  rv_introT hR
  rv_symTH hp stop [674, 1990]
  · exfalso
    have hP2 : 2 ^ (X.n - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hP.2.2.1.1; omega)
    have := pow_half (n := X.n) hP.2.2.2.2.2.1
    rw [show M.getMem (X.sp + 472#64) = M.getMem (X.at_ 0x1d8) from rfl, h1d8] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  all_goals try in_side
  refine total_upd .x10 (v := A0) ?_ ?_
  · rv_mem; exact rd0
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [680]
  all_goals try in_side
  refine total_upd .x18 (v := A1) ?_ ?_
  · rv_mem; exact rd1
  rw [Tactic.rf_set_x18]
  refine total_upd .x5 (v := B0) ?_ ?_
  · rv_mem; exact rd2
  rw [Tactic.rf_set_x5]
  rv_symTH hp stop [684]
  all_goals try in_side
  refine total_upd .x6 (v := B1) ?_ ?_
  · rv_mem; exact rd3
  rw [Tactic.rf_set_x6]
  rv_symTH hp stop [754]
  refine total_upd .x29 (v := clZ0 (B0 ^^^ A0) R0) ?_ ?_
  · cz_name (B0 ^^^ A0) R0
  rw [Tactic.rf_set_x29]
  refine total_upd .x10 (v := clZ1 (B0 ^^^ A0) R0) ?_ ?_
  · cz_name (B0 ^^^ A0) R0
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [758]
  refine total_upd .x12 (v := clZ2 (B0 ^^^ A0) R0) ?_ ?_
  · cz_name (B0 ^^^ A0) R0
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [858]
  refine total_upd .x11 (v := (B0 ^^^ A0).reverse) ?_ ?_
  · rev_name
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [914]
  refine total_upd .x18 (v := clZ3 (B0 ^^^ A0) R0) ?_ ?_
  · cz_name (B0 ^^^ A0) R0
  rw [Tactic.rf_set_x18]
  rv_symTH hp stop [968]
  refine total_upd .x11 (v := Model.clmulLow (B0 ^^^ A0).reverse R0.reverse) ?_ ?_
  · cz_name (B0 ^^^ A0).reverse R0.reverse
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [970]
  refine inner_s1 he F hE hI0 kI kL hA0 hA1 hB0 hB1 hR0 hR1 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem; rfl

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.inner
