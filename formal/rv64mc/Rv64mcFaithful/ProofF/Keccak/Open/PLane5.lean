/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLane5

  **The reduction of a lane's scale** (`LaneGoal`, labels 932 to 1060): the middle product and its reversed one
  assembled from their classes, the three products reduced to the scale's limbs (`ModelLane.lean`'s `lane_c0`,
  `lane_c1`), the low limb's first three pieces stored, its reversal begun.

  ## Main results

  * `lane_s5`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PLane6
import Rv64mcFaithful.ProofF.Keccak.Open.ModelLane

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- The masks the stage loaded, read. -/
macro "lane_mm" : tactic => `(tactic| (
  try simp only [mm664, mm672, mm680, mm688, mm696, mm704, mm712, mm720, mm384]))

/-! ## From label 932: the middle product, the reduction -/

-- five executor runs (129 instructions)
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 932 to 1061**: the high product's reversed one in `x9` (and shifted in `x12`, its third network stage's
low bits in `x30`), the middle product's reversed one in `x10`, its classes in `x11` and the slots, the low and high
products in the slots, the low product's reversed one shifted. -/
theorem lane_s5 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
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
    (w250 : M1.getMem (X.sp + 592#64) = clZ1 (b.2 ^^^ b.1) (a.1 ^^^ a.2))
    (w258 : M1.getMem (X.sp + 600#64) = clZ2 (b.2 ^^^ b.1) (a.1 ^^^ a.2))
    (w260 : M1.getMem (X.sp + 608#64) = (Model.clmulLow b.1.reverse a.1.reverse).reverse >>> 1)
    (w268 : M1.getMem (X.sp + 616#64) = clZ0 (b.2 ^^^ b.1) (a.1 ^^^ a.2))
    (w270 : M1.getMem (X.sp + 624#64) = (clZ3 b.2 a.2 &&& 0x8888888888888888#64))
    (w278 : M1.getMem (X.sp + 632#64) = Model.clmulLow b.1 a.1)
    (w288 : M1.getMem (X.sp + 648#64) = Model.clmulLow b.2 a.2)
    (hR : R .x2 = X.sp ∧ R .x7 = 0x8888888888888888#64 ∧
      R .x9 = (Model.clmulLow b.2.reverse a.2.reverse).reverse ∧
      R .x10 = Model.clmulLow (b.2 ^^^ b.1).reverse (a.1 ^^^ a.2).reverse ∧
      R .x11 = clZ3 (b.2 ^^^ b.1) (a.1 ^^^ a.2) ∧
      R .x12 = (Model.clmulLow b.2.reverse a.2.reverse).reverse >>> 1 ∧ R .x20 = 0x5555555555555555#64 ∧
      R .x23 = 0x4444444444444444#64 ∧ R .x24 = 0x2222222222222222#64 ∧ R .x25 = 0x1111111111111111#64 ∧
      R .x27 = 0x1111111111111111#64 ∧
      R .x30 = (swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
        (bswap (Model.clmulLow b.2.reverse a.2.reverse))) &&& 0x5555555555555555#64) <<< 1 ∧
      R .x31 = 0x2222222222222222#64) :
    AtO p i Q ret X.top rest 1864 R M1 := by
  lane_pre1
  have hE1 : Model.eMul (a.1, a.2) (b.1, b.2) =
      Model.limbs (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane) := by
    rw [ha, hb, hsa, htb]; exact Model.eMul_eq _ _
  lane_hide
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1962] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine total_upd .x11 (v := Model.clmulLow (b.2 ^^^ b.1) (a.1 ^^^ a.2)) ?_ ?_
  · rv_mem
    rw [w268, w250, w258, clmulLow_cls]
    ac_rfl
  rv_symTH hp stop [1980] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine total_upd .x10 (v := (Model.clmulLow (b.2 ^^^ b.1).reverse (a.1 ^^^ a.2).reverse).reverse) ?_ ?_
  · rv_mem
    lane_mm
    rw [← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  rv_symTH hp stop [2010] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine total_upd .x10 (v := (Model.limbs (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)).1) ?_ ?_
  · rv_mem
    exact (lane_c0 _ _ _ _ _ _ _ _ rfl w260 w288 w278).trans (congrArg Prod.fst hE1)
  rv_symTH hp stop [2054] with [hL]
  refine total_upd .x11 (v := (Model.limbs (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)).2) ?_ ?_
  · rv_mem
    exact (lane_c1 _ _ _ _ _ _ _ _ _ _ _ _ rfl w260 rfl w270 rfl w288 w278 rfl).trans (congrArg Prod.snd hE1)
  rv_symTH hp stop [2122] with [hL]
  all_goals try fr_side htop hwin hcode1
  refine lane_s6 hTK rfl F (hE' trivial) hI0 hk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  iterate 3 rfl
  · rfl
  · exact mm672
  · exact mm688
  iterate 3 rfl
  · simp only [mm664, mm672, mm680, mm688]; rfl
  · exact mm664
  · exact mm680
  iterate 7 rfl

end Rv64mc.ProofF.Keccak.Open
