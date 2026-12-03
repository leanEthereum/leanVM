/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLane4

  **The middle product of a lane's scale** (`LaneGoal`, labels 808 to 931): the middle product's classes finished,
  its register operand reversed and multiplied against the reversed pieces, the high product's reversed one
  finished, the low product's shifted.

  ## Main results

  * `lane_s4`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PLane5

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

/-! ## From label 808: the middle product -/

-- two executor runs (124 instructions)
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 808 to 932**: the middle product's register operand `b.2 ^ b.1` in `x29` and its four classes in `x14`,
`x28`, `x30`, `x31`, the segment weight's middle pieces in `x13`, `x17`, `x5`, `x6`; the high product's reversed one
through three stages, the middle product's first two classes (the second in part) in the slots. -/
theorem lane_s4 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
    {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {slot : List E} {v' : E}
    {t' : Model.TState} {seg lane : Nat} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hI : LaneAt X slot v' t' seg lane r M)
    (hk : ∀ r' M', InnerAt X slot v' t' seg lane 0 r' M' → AtO p i Q ret X.top rest 2376 r' M')
    {sa tb : E} (hsa : sa = X.S.getD seg 0) (htb : tb = (Model.eqKernelRust slot).getD (25 * (X.first + seg) + lane) 0)
    {a b : Model.Limbs} (ha : a = Model.limbs sa) (hb : b = Model.limbs tb)
    {R : Reg → Word} {M1 : MachineState} (hF : FrameW (LaneR X) M M1) (hc : M1.code = M.code)
    (w168 : M1.getMem (X.sp + 360#64) = r .x15) (w170 : M1.getMem (X.sp + 368#64) = r .x12)
    (w178 : M1.getMem (X.sp + 376#64) = r .x11) (w280 : M1.getMem (X.sp + 640#64) = r .x14)
    (w290 : M1.getMem (X.sp + 656#64) = r .x6 + 8#64)
    (w250 : M1.getMem (X.sp + 592#64) = swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
      (bswap (Model.clmulLow b.2.reverse a.2.reverse))))
    (w258 : M1.getMem (X.sp + 600#64) = ((b.2 ^^^ b.1) &&& 0x2222222222222222#64) * ((a.1 ^^^ a.2) &&&
      0x1111111111111111#64) ^^^ ((b.2 ^^^ b.1) &&& 0x1111111111111111#64) * ((a.1 ^^^ a.2) &&& 0x2222222222222222#64))
    (w260 : M1.getMem (X.sp + 608#64) = (Model.clmulLow b.1.reverse a.1.reverse).reverse)
    (w268 : M1.getMem (X.sp + 616#64) = clZ0 (b.2 ^^^ b.1) (a.1 ^^^ a.2))
    (w270 : M1.getMem (X.sp + 624#64) = (clZ3 b.2 a.2 &&& 0x8888888888888888#64))
    (w278 : M1.getMem (X.sp + 632#64) = Model.clmulLow b.1 a.1)
    (w288 : M1.getMem (X.sp + 648#64) = Model.clmulLow b.2 a.2)
    (hR : R .x1 = 0xff00#64 ∧ R .x2 = X.sp ∧ R .x5 = ((a.1 ^^^ a.2) &&& 0x4444444444444444#64) ∧
      R .x6 = ((a.1 ^^^ a.2) &&& 0x8888888888888888#64) ∧ R .x7 = 0x8888888888888888#64 ∧
      R .x13 = ((a.1 ^^^ a.2) &&& 0x1111111111111111#64) ∧ R .x14 = ((b.2 ^^^ b.1) &&& 0x1111111111111111#64) ∧
      R .x17 = ((a.1 ^^^ a.2) &&& 0x2222222222222222#64) ∧ R .x23 = 0x4444444444444444#64 ∧
      R .x24 = 0x2222222222222222#64 ∧ R .x25 = 0x1111111111111111#64 ∧ R .x26 = 0xff000000#64 ∧
      R .x27 = 0x3333333333333333#64 ∧ R .x28 = ((b.2 ^^^ b.1) &&& 0x2222222222222222#64) ∧
      R .x29 = (b.2 ^^^ b.1) ∧ R .x30 = ((b.2 ^^^ b.1) &&& 0x4444444444444444#64) ∧
      R .x31 = ((b.2 ^^^ b.1) &&& 0x8888888888888888#64)) :
    AtO p i Q ret X.top rest 1616 R M1 := by
  lane_pre1
  lane_pieces
  rw [← ha] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
  lane_hide
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1722] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine total_upd .x10 (v := (b.2 ^^^ b.1).reverse) ?_ ?_
  · rv_mem
    lane_mm
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [1864] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine lane_s5 hTK rfl F (hE' trivial) hI0 hk hsa htb ha hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hF0 := hF
    rv_frameTH
    all_goals exact laneR_at (G trivial) (by norm_num) (by norm_num) (by norm_num)
  · simp only [MachineState.code_setMem]; exact hc
  all_goals rv_mem
  · exact w168
  · exact w170
  · exact w178
  · exact w280
  · exact w290
  · rw [w258]; simp only [clZ1]; ac_rfl
  · simp only [clZ2]; ac_rfl
  · rw [w260]
  · exact w268
  · exact w270
  · exact w278
  · exact w288
  iterate 2 rfl
  · rw [w250, mm696, ← reverse_net (Model.clmulLow _ _)]; rfl
  · simp only [mm720, mm384, q20, q21, q22, q23]
    generalize (b.2 ^^^ b.1).reverse = A
    generalize (a.1 ^^^ a.2).reverse = B
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  · simp only [clZ3]; ac_rfl
  · rw [w250, mm696, ← reverse_net (Model.clmulLow _ _)]; rfl
  · exact mm696
  iterate 3 rfl
  · exact mm720
  · rw [w250, mm696]
  · exact mm384

end Rv64mc.ProofF.Keccak.Open
