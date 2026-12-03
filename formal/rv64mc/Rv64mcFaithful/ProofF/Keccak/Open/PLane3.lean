/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLane3

  **The high product of a lane's scale** (`LaneGoal`, labels 683 to 807): the high product's reversed one from the
  reversed high limb, its network begun; the high product from its classes; the middle product's operand and its
  first products; the lane cursor's end, the weight cursor stepped.

  ## Main results

  * `lane_s3`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PLane4

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

/-! ## From label 683: the high product -/

-- two executor runs (125 instructions)
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 683 to 808**: the reversed high limb in `x10`; the high product's classes (the fourth in two parts), the
low product, the low product's reversed one, the two limbs in the slots. -/
theorem lane_s3 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
    {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {slot : List E} {v' : E}
    {t' : Model.TState} {seg lane : Nat} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hI : LaneAt X slot v' t' seg lane r M)
    (hk : ∀ r' M', InnerAt X slot v' t' seg lane 0 r' M' → AtO p i Q ret X.top rest 2376 r' M')
    {sa tb : E} (hsa : sa = X.S.getD seg 0) (htb : tb = (Model.eqKernelRust slot).getD (25 * (X.first + seg) + lane) 0)
    {a b : Model.Limbs} (ha : a = Model.limbs sa) (hb : b = Model.limbs tb)
    {R : Reg → Word} {M1 : MachineState} (hF : FrameW (LaneR X) M M1) (hc : M1.code = M.code)
    (w170 : M1.getMem (X.sp + 368#64) = r .x12) (w178 : M1.getMem (X.sp + 376#64) = r .x11)
    (w270 : M1.getMem (X.sp + 624#64) = r .x15) (w280 : M1.getMem (X.sp + 640#64) = r .x14)
    (w290 : M1.getMem (X.sp + 656#64) = r .x6)
    (w238 : M1.getMem (X.sp + 568#64) = (b.2 &&& 0x1111111111111111#64) * (a.2 &&& 0x8888888888888888#64) ^^^
      (b.2 &&& 0x2222222222222222#64) * (a.2 &&& 0x4444444444444444#64))
    (w240 : M1.getMem (X.sp + 576#64) = (b.2 &&& 0x4444444444444444#64) * (a.2 &&& 0x2222222222222222#64) ^^^
      (b.2 &&& 0x8888888888888888#64) * (a.2 &&& 0x1111111111111111#64))
    (w248 : M1.getMem (X.sp + 584#64) = clZ2 b.2 a.2) (w250 : M1.getMem (X.sp + 592#64) = clZ0 b.2 a.2)
    (w258 : M1.getMem (X.sp + 600#64) = clZ1 b.2 a.2)
    (w260 : M1.getMem (X.sp + 608#64) = (Model.clmulLow b.1.reverse a.1.reverse).reverse)
    (w268 : M1.getMem (X.sp + 616#64) = b.1) (w278 : M1.getMem (X.sp + 632#64) = Model.clmulLow b.1 a.1)
    (w288 : M1.getMem (X.sp + 648#64) = b.2)
    (hR : R .x2 = X.sp ∧ R .x7 = 0x8888888888888888#64 ∧ R .x10 = b.2.reverse ∧ R .x19 = 0xff000000#64 ∧
      R .x23 = 0x4444444444444444#64 ∧ R .x24 = 0x2222222222222222#64 ∧ R .x25 = 0x1111111111111111#64) :
    AtO p i Q ret X.top rest 1366 R M1 := by
  lane_pre1
  lane_pieces
  rw [← ha] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
  lane_hide
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1476] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine total_upd .x10 (v := Model.clmulLow b.2.reverse a.2.reverse) ?_ ?_
  · rv_mem
    simp only [mm720, mm384, q12, q13, q14, q15]
    generalize b.2.reverse = A
    generalize a.2.reverse = B
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1616] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine lane_s4 hTK rfl F (hE' trivial) hI0 hk hsa htb ha hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hF0 := hF
    rv_frameTH
    all_goals exact laneR_at (G trivial) (by norm_num) (by norm_num) (by norm_num)
  · simp only [MachineState.code_setMem]; exact hc
  all_goals rv_mem
  · exact w270
  · exact w170
  · exact w178
  · exact w280
  · rw [w290]
  · simp only [mm664, mm672, mm688]; rfl
  · simp only [w288, w268, mm384, mm720, q16, q17]
  · exact w260
  · simp only [w288, w268, mm720, mm384, q16, q17, q18, q19, clZ0]; ac_rfl
  · rw [w240, w238]; simp only [clZ3]; ac_rfl
  · exact w278
  · simp only [w250, w258, w248, w240, w238, mm720, mm384]
    rw [clmulLow_cls]
    simp only [clZ3]
    ac_rfl
  · exact mm664
  · rfl
  · exact q18
  · exact q19
  · rfl
  · exact q16
  · simp only [w288, w268, mm720]
  · exact q17
  iterate 4 rfl
  · exact mm688
  · simp only [w288, w268, mm384]
  · rw [w288, w268]
  · rw [w288, w268]
  · rw [w288, w268]

end Rv64mc.ProofF.Keccak.Open
