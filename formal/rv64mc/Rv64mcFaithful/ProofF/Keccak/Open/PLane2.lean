/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLane2

  **The low product of a lane's scale** (`LaneGoal`, labels 540 to 682): the low product and its reversed one from
  their classes, the reversed one's network; the high limb's products against the high pieces (the classes of the
  high product), the high limb reversed.

  ## Main results

  * `lane_s2`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PLane3

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

/-! ## From label 540: the low product -/

-- two executor runs (143 instructions)
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 540 to 683**: the low product's reversed one's classes in `x10`, `x12`; its classes (the third in `x16`)
in the slots, the two limbs in the slots. -/
theorem lane_s2 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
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
    (w258 : M1.getMem (X.sp + 600#64) = clZ3 b.1 a.1) (w260 : M1.getMem (X.sp + 608#64) = clZ0 b.1 a.1)
    (w268 : M1.getMem (X.sp + 616#64) = b.1) (w278 : M1.getMem (X.sp + 632#64) = clZ1 b.1 a.1)
    (w288 : M1.getMem (X.sp + 648#64) = b.2)
    (hR : R .x2 = X.sp ∧ R .x7 = 0x8888888888888888#64 ∧
      R .x10 = (clZ2 b.1.reverse a.1.reverse &&& 0x4444444444444444#64 |||
        clZ3 b.1.reverse a.1.reverse &&& 0x8888888888888888#64) ∧
      R .x12 = (clZ0 b.1.reverse a.1.reverse &&& 0x1111111111111111#64 |||
        clZ1 b.1.reverse a.1.reverse &&& 0x2222222222222222#64) ∧
      R .x16 = clZ2 b.1 a.1 ∧ R .x23 = 0x4444444444444444#64 ∧ R .x24 = 0x2222222222222222#64 ∧
      R .x25 = 0x1111111111111111#64 ∧ R .x26 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x28 = 0x2222222222222222#64) :
    AtO p i Q ret X.top rest 1080 R M1 := by
  lane_pre1
  lane_pieces
  rw [← ha] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
  lane_hide
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1086] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine total_upd .x10 (v := Model.clmulLow b.1.reverse a.1.reverse) ?_ ?_
  · rv_mem
    rw [clmulLow_cls]
    ac_rfl
  rv_symTH hp stop [1366] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine lane_s3 hTK rfl F (hE' trivial) hI0 hk hsa htb ha hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hF0 := hF
    rv_frameTH
    all_goals exact laneR_at (G trivial) (by norm_num) (by norm_num) (by norm_num)
  · simp only [MachineState.code_setMem]; exact hc
  all_goals rv_mem
  · exact w170
  · exact w178
  · exact w270
  · exact w280
  · exact w290
  · simp only [w288, q10, q11]; ac_rfl
  · simp only [w288, q8, q9]; ac_rfl
  · simp only [w288, q8, q9, q10, q11, clZ2]; ac_rfl
  · simp only [w288, q8, q9, q10, q11, clZ0]; ac_rfl
  · simp only [w288, q8, q9, q10, q11, clZ1]; ac_rfl
  · lane_mm
    rw [← reverse_net (Model.clmulLow _ _)]
    rfl
  · exact w268
  · rw [w260, w278, w258, clmulLow_cls]; ac_rfl
  · exact w288
  iterate 2 rfl
  · rw [w288]
    lane_mm
    rw [← reverse_net]
    rfl
  · exact mm680
  iterate 3 rfl

end Rv64mc.ProofF.Keccak.Open
