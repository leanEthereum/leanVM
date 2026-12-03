/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLane6

  **The last stage of a lane's scale** (`LaneGoal`, labels 1061 to 1187): the scale's limbs in `x10`, `x11`, the
  low limb's reversal through three stages in `x12`; the remaining 21 of its pieces stored at `0x230` down to
  `0x190`, the lane cursor's end at `0x188`, the row and weight cursors; then the inner loop's head (`lane_close`).

  The macros `lane_pre1`, `lane_pieces` and `lane_hide` read what every stage of the lane needs off `LaneAt`, `Fx`
  and the frame (`LaneR`): the windows, the masks and the segment weight's pieces as the stage's memory holds them,
  and hide the entry's facts from the executor.

  ## Main results

  * `lane_s6`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PLaneClose
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- What every stage of the lane reads off `LaneAt`, `Fx` and the frame `hF : FrameW (LaneR X) M M1`. -/
macro "lane_pre1" : tactic => `(tactic| (
  have G : Geo X := Geo.of he F hE
  subst he
  have hI0 := hI
  obtain ⟨⟨⟨h2, hfr⟩, hal, hhd, hW, hmk, hmid, hWne⟩, hseg, hlane, h88, h90, hpS, r13, r12, r6, r14, r15, r11,
    hrow⟩ := hI
  obtain ⟨m298, m2a0, m2a8, m2b0, m2b8, m2c0, m2c8, m2d0, m180, h7, h23, h24, h25⟩ := hmk
  have hp := F.hp
  have hL := F.hL
  have hwin := F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  have hal16 := F.al
  have htop : 0x770 ≤ X.top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFW, hSt, hcode, -⟩ := hfr
  have hcode1 : M1.code = X.m.code := hc.trans hcode
  have mm664 : M1.getMem (X.sp + 664#64) = 0xff00#64 :=
    (laneR_out G hF (o := 0x298) (by norm_num) (by norm_num)).trans m298
  have mm672 : M1.getMem (X.sp + 672#64) = 0x0f0f0f0f0f0f0f0f#64 :=
    (laneR_out G hF (o := 0x2a0) (by norm_num) (by norm_num)).trans m2a0
  have mm680 : M1.getMem (X.sp + 680#64) = 0xff000000#64 :=
    (laneR_out G hF (o := 0x2a8) (by norm_num) (by norm_num)).trans m2a8
  have mm688 : M1.getMem (X.sp + 688#64) = 0x3333333333333333#64 :=
    (laneR_out G hF (o := 0x2b0) (by norm_num) (by norm_num)).trans m2b0
  have mm696 : M1.getMem (X.sp + 696#64) = 0x5555555555555555#64 :=
    (laneR_out G hF (o := 0x2b8) (by norm_num) (by norm_num)).trans m2b8
  have mm704 : M1.getMem (X.sp + 704#64) = 0x8888888888888888#64 :=
    (laneR_out G hF (o := 0x2c0) (by norm_num) (by norm_num)).trans m2c0
  have mm712 : M1.getMem (X.sp + 712#64) = 0x4444444444444444#64 :=
    (laneR_out G hF (o := 0x2c8) (by norm_num) (by norm_num)).trans m2c8
  have mm720 : M1.getMem (X.sp + 720#64) = 0x1111111111111111#64 :=
    (laneR_out G hF (o := 0x2d0) (by norm_num) (by norm_num)).trans m2d0
  have mm384 : M1.getMem (X.sp + 384#64) = 0x2222222222222222#64 :=
    (laneR_out G hF (o := 0x180) (by norm_num) (by norm_num)).trans m180))

set_option hygiene false in
/-- The segment weight's pieces as the stage's memory `M1` holds them, `sa` the segment weight. -/
macro "lane_pieces" : tactic => `(tactic| (
  rw [← hsa] at hpS
  have q0 : M1.getMem (X.sp + 352#64) = (pieces sa).getD 0 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 0 (by decide))
  have q1 : M1.getMem (X.sp + 344#64) = (pieces sa).getD 1 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 1 (by decide))
  have q2 : M1.getMem (X.sp + 336#64) = (pieces sa).getD 2 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 2 (by decide))
  have q3 : M1.getMem (X.sp + 328#64) = (pieces sa).getD 3 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 3 (by decide))
  have q4 : M1.getMem (X.sp + 320#64) = (pieces sa).getD 4 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 4 (by decide))
  have q5 : M1.getMem (X.sp + 312#64) = (pieces sa).getD 5 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 5 (by decide))
  have q6 : M1.getMem (X.sp + 304#64) = (pieces sa).getD 6 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 6 (by decide))
  have q7 : M1.getMem (X.sp + 296#64) = (pieces sa).getD 7 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 7 (by decide))
  have q8 : M1.getMem (X.sp + 288#64) = (pieces sa).getD 8 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 8 (by decide))
  have q9 : M1.getMem (X.sp + 280#64) = (pieces sa).getD 9 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 9 (by decide))
  have q10 : M1.getMem (X.sp + 272#64) = (pieces sa).getD 10 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 10 (by decide))
  have q11 : M1.getMem (X.sp + 264#64) = (pieces sa).getD 11 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 11 (by decide))
  have q12 : M1.getMem (X.sp + 256#64) = (pieces sa).getD 12 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 12 (by decide))
  have q13 : M1.getMem (X.sp + 248#64) = (pieces sa).getD 13 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 13 (by decide))
  have q14 : M1.getMem (X.sp + 240#64) = (pieces sa).getD 14 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 14 (by decide))
  have q15 : M1.getMem (X.sp + 232#64) = (pieces sa).getD 15 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 15 (by decide))
  have q16 : M1.getMem (X.sp + 224#64) = (pieces sa).getD 16 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 16 (by decide))
  have q17 : M1.getMem (X.sp + 216#64) = (pieces sa).getD 17 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 17 (by decide))
  have q18 : M1.getMem (X.sp + 208#64) = (pieces sa).getD 18 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 18 (by decide))
  have q19 : M1.getMem (X.sp + 200#64) = (pieces sa).getD 19 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 19 (by decide))
  have q20 : M1.getMem (X.sp + 192#64) = (pieces sa).getD 20 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 20 (by decide))
  have q21 : M1.getMem (X.sp + 184#64) = (pieces sa).getD 21 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 21 (by decide))
  have q22 : M1.getMem (X.sp + 176#64) = (pieces sa).getD 22 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 22 (by decide))
  have q23 : M1.getMem (X.sp + 168#64) = (pieces sa).getD 23 0#64 :=
    (laneR_out G hF (by norm_num) (by norm_num)).trans (hpS 23 (by decide))
  simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.getD_cons_succ, List.getD_cons_zero]
        at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23))

set_option hygiene false in
/-- The entry's facts hidden from the executor. -/
macro "lane_hide" : tactic => `(tactic| (
  replace G : True → Geo X := fun _ => G
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE))

/-! ## From label 1061: the pieces, the cursors -/

-- one executor run (127 instructions) and the close
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 1061 to the inner loop**: the scale's limbs in `x10`, `x11`, the low limb's reversal through three
stages in `x12`, its first three pieces stored. -/
theorem lane_s6 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
    {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {slot : List E} {v' : E}
    {t' : Model.TState} {seg lane : Nat} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hI : LaneAt X slot v' t' seg lane r M)
    (hk : ∀ r' M', InnerAt X slot v' t' seg lane 0 r' M' → AtO p i Q ret X.top rest 2376 r' M')
    {sc : E} (hsc : sc = scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)
    {R : Reg → Word} {M1 : MachineState} (hF : FrameW (LaneR X) M M1) (hc : M1.code = M.code)
    (w168 : M1.getMem (X.sp + 360#64) = r .x15) (w170 : M1.getMem (X.sp + 368#64) = r .x12)
    (w178 : M1.getMem (X.sp + 376#64) = r .x11) (w280 : M1.getMem (X.sp + 640#64) = r .x14)
    (w290 : M1.getMem (X.sp + 656#64) = r .x6 + 8#64)
    (w248 : M1.getMem (X.sp + 584#64) = (Model.limbs sc).1 &&& 0x1111111111111111#64)
    (w240 : M1.getMem (X.sp + 576#64) = (Model.limbs sc).1 &&& 0x2222222222222222#64)
    (w238 : M1.getMem (X.sp + 568#64) = (Model.limbs sc).1 &&& 0x4444444444444444#64)
    (hR : R .x2 = X.sp ∧ R .x5 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x6 = 0x3333333333333333#64 ∧
      R .x7 = 0x8888888888888888#64 ∧ R .x10 = (Model.limbs sc).1 ∧ R .x11 = (Model.limbs sc).2 ∧
      R .x12 = swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap (Model.limbs sc).1)) ∧
      R .x13 = 0xff00#64 ∧ R .x17 = 0xff000000#64 ∧ R .x18 = 0xff0000#64 ∧ R .x20 = 0x5555555555555555#64 ∧
      R .x21 = 0x2222222222222222#64 ∧ R .x23 = 0x4444444444444444#64 ∧ R .x24 = 0x2222222222222222#64 ∧
      R .x25 = 0x1111111111111111#64 ∧ R .x27 = 0x1111111111111111#64) :
    AtO p i Q ret X.top rest 2122 R M1 := by
  lane_pre1
  lane_hide
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2376] with [hL]
  all_goals try fr_side htop hwin hcode1
  subst hsc
  refine hk _ _ (lane_close (G trivial) hTK hI0 ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ (piecesAt_of248 ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_)
  · have hF0 := hF
    rv_frameTH
    all_goals exact laneR_at (G trivial) (by norm_num) (by norm_num) (by norm_num)
  · simp only [MachineState.code_setMem]; exact hc
  all_goals rv_mem
  iterate 5 rfl
  · exact w168
  · exact w170
  · exact w178
  · rw [w290, w280]
  · exact w248
  · exact w240
  · exact w238
  · rfl
  iterate 4 (rw [← reverse_net]; rfl)
  iterate 4 rfl
  iterate 4 (rw [← reverse_net]; rfl)
  iterate 4 rw [BitVec.xor_comm (Model.limbs _).2]
  iterate 4 (rw [BitVec.xor_comm (Model.limbs _).2, ← reverse_net]; rfl)
  · rfl
  · exact w290

end Rv64mc.ProofF.Keccak.Open
