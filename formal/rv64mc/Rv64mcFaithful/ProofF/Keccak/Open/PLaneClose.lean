/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLaneClose

  **The end of a lane's scale** (`LaneGoal`), as facts the executor's runs leave: the memory changed only in the
  lane's slots `[sp + 0x168, sp + 0x298)` but the mask at `0x180` (`LaneR`), the lane cursor in `0x168 .. 0x188`,
  the scale's 24 pieces at `0x248` down to `0x190`, the row and weight cursors in `x13`, `x11`. `lane_close` gives the
  inner loop's head at position `0` (`InnerAt`).

  ## Main definitions

  * `LaneR`

  ## Main results

  * `laneR_at`, `laneR_frr`, `piecesAt_of248`, `lane_close`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PInnerClose
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)

/-- **What a lane's scale stores into**: `[sp + 0x168, sp + 0x298)` without the mask slot `0x180`. -/
def LaneR (X : Ctx) (a : Word) : Prop :=
  X.sp.toNat + 0x168 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x298 ∧ a ≠ X.at_ 0x180

theorem laneR_frr {X : Ctx} (G : Geo X) {a : Word} (h : LaneR X a) : FrR X a := by
  have e1 := G.at (o := 0x98) (by norm_num)
  have e2 := G.at (o := 0xa0) (by norm_num)
  obtain ⟨h1, h2, h3⟩ := h
  exact .inl ⟨by omega, h2, fun e => by rw [e] at h1; omega, fun e => by rw [e] at h1; omega, h3⟩

/-- A store of the lane's scale. -/
theorem laneR_at {X : Ctx} (G : Geo X) {k : Nat} (h1 : 0x168 ≤ k) (h2 : k < 0x298) (h3 : k ≠ 0x180) :
    LaneR X (X.sp + BitVec.ofNat 64 k) := by
  have e := G.at (o := k) (by omega)
  have e1 := G.at (o := 0x180) (by omega)
  unfold Ctx.at_ at e e1
  refine ⟨by omega, by omega, fun h => ?_⟩
  unfold Ctx.at_ at h; rw [h] at e; omega

/-- A frame slot the lane's scale does not store into. -/
theorem laneR_out {X : Ctx} (G : Geo X) {M M' : MachineState} (hF : FrameW (LaneR X) M M') {o : Nat}
    (ho : o + 8 ≤ 0x168 ∨ o = 0x180 ∨ 0x298 ≤ o) (h : o < 0x770) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hF _ fun ⟨h1, h2, h3⟩ => by
    have := G.at h
    rcases ho with ho | rfl | ho
    · omega
    · exact h3 rfl
    · omega

/-- **The scale's pieces from their 24 words**, at `0x248` down to `0x190`. -/
theorem piecesAt_of248 {X : Ctx} {M : MachineState} {x : E}
    (h0 : M.getMem (X.sp + 584#64) = (Model.limbs x).1 &&& 0x1111111111111111#64)
    (h1 : M.getMem (X.sp + 576#64) = (Model.limbs x).1 &&& 0x2222222222222222#64)
    (h2 : M.getMem (X.sp + 568#64) = (Model.limbs x).1 &&& 0x4444444444444444#64)
    (h3 : M.getMem (X.sp + 560#64) = (Model.limbs x).1 &&& 0x8888888888888888#64)
    (h4 : M.getMem (X.sp + 552#64) = (Model.limbs x).1.reverse &&& 0x1111111111111111#64)
    (h5 : M.getMem (X.sp + 544#64) = (Model.limbs x).1.reverse &&& 0x2222222222222222#64)
    (h6 : M.getMem (X.sp + 536#64) = (Model.limbs x).1.reverse &&& 0x4444444444444444#64)
    (h7 : M.getMem (X.sp + 528#64) = (Model.limbs x).1.reverse &&& 0x8888888888888888#64)
    (h8 : M.getMem (X.sp + 520#64) = (Model.limbs x).2 &&& 0x1111111111111111#64)
    (h9 : M.getMem (X.sp + 512#64) = (Model.limbs x).2 &&& 0x2222222222222222#64)
    (h10 : M.getMem (X.sp + 504#64) = (Model.limbs x).2 &&& 0x4444444444444444#64)
    (h11 : M.getMem (X.sp + 496#64) = (Model.limbs x).2 &&& 0x8888888888888888#64)
    (h12 : M.getMem (X.sp + 488#64) = (Model.limbs x).2.reverse &&& 0x1111111111111111#64)
    (h13 : M.getMem (X.sp + 480#64) = (Model.limbs x).2.reverse &&& 0x2222222222222222#64)
    (h14 : M.getMem (X.sp + 472#64) = (Model.limbs x).2.reverse &&& 0x4444444444444444#64)
    (h15 : M.getMem (X.sp + 464#64) = (Model.limbs x).2.reverse &&& 0x8888888888888888#64)
    (h16 : M.getMem (X.sp + 456#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x1111111111111111#64)
    (h17 : M.getMem (X.sp + 448#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x2222222222222222#64)
    (h18 : M.getMem (X.sp + 440#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x4444444444444444#64)
    (h19 : M.getMem (X.sp + 432#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x8888888888888888#64)
    (h20 : M.getMem (X.sp + 424#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x1111111111111111#64)
    (h21 : M.getMem (X.sp + 416#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x2222222222222222#64)
    (h22 : M.getMem (X.sp + 408#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x4444444444444444#64)
    (h23 : M.getMem (X.sp + 400#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x8888888888888888#64) :
    PiecesAt X M 0x248 x := by
  intro j hj
  interval_cases j
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23]

variable {X : Ctx} {need : Nat} {ret : Word} {slot : List E} {v' : E} {t' : Model.TState} {seg lane : Nat}
  {r R : Reg → Word} {M M' : MachineState}

/-- **The inner loop's head at position `0`** from the lane's stores: `Loop` kept, the lane cursor, the scale's
pieces, the row and weight cursors. -/
theorem lane_close (G : Geo X) (hTK : TrKeepT) (hI : LaneAt X slot v' t' seg lane r M)
    (hF : FrameW (LaneR X) M M') (hc : M'.code = M.code)
    (hr : R .x2 = X.sp ∧ R .x7 = 0x8888888888888888#64 ∧ R .x23 = 0x4444444444444444#64 ∧
      R .x24 = 0x2222222222222222#64 ∧ R .x25 = 0x1111111111111111#64)
    (w168 : M'.getMem (X.sp + 360#64) = r .x15) (w170 : M'.getMem (X.sp + 368#64) = r .x12)
    (w178 : M'.getMem (X.sp + 376#64) = r .x11)
    (w188 : M'.getMem (X.sp + 392#64) = r .x6 + 8#64 + r .x14 <<< 4)
    (hP : PiecesAt X M' 0x248 (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane))
    (h13 : R .x13 = X.sp + 760#64) (h11 : R .x11 = r .x6 + 8#64) :
    InnerAt X slot v' t' seg lane 0 R M' := by
  obtain ⟨hL, hseg, hlane, h88, h90, hpS, r13, r12, r6, r14, r15, r11, hrow⟩ := hI
  have hL0 := hL
  obtain ⟨⟨h2, -⟩, -, -, ⟨-, -, hWt, -⟩, ⟨-, -, -, -, -, -, -, -, -, h7, h23, h24, h25⟩, -, hWne⟩ := hL
  have htop : 0x770 ≤ X.top.toNat := by have := G.lo; omega
  have hspN := sp_toNat htop
  have htl := X.top.isLt
  have k70 := laneR_out G hF (o := 0x70) (by norm_num) (by norm_num)
  have hPl := (M.getMem (X.at_ 0x70)).isLt
  have hlen := chunk_len X.W hlane
  have hWl : 64 * lane < X.W.length := by
    have := hlane
    unfold Ctx.nl at this
    rw [chunks_length] at this
    omega
  have hcl : (X.chunk lane).length = min 64 (X.W.length - 64 * lane) := hlen
  have hcl64 : (X.chunk lane).length ≤ 64 := by omega
  have hce := chunk_end_le X.W hlane
  refine ⟨Loop.keep G hTK hL0 (hF.mono fun a h => laneR_frr G h) hc hr.1 (hr.2.1.trans h7.symm)
      (hr.2.2.1.trans h23.symm) (hr.2.2.2.1.trans h24.symm) (hr.2.2.2.2.trans h25.symm), hseg, hlane,
      by omega, (laneR_out G hF (by norm_num) (by norm_num)).trans h88,
      (laneR_out G hF (by norm_num) (by norm_num)).trans h90,
      fun j hj => (laneR_out G hF (by omega) (by omega)).trans (hpS j hj), ?_, w170.trans r12, w178.trans r11,
      ?_, hP, ?_, ?_, ?_⟩
  · rw [k70, show X.at_ 0x168 = X.sp + 360#64 from rfl, w168, r15, r6, add_ofNat_ofNat]
  · rw [k70, show X.at_ 0x188 = X.sp + 392#64 from rfl, w188, r6, r14, shl4_eq (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [h13]; rfl
  · rw [h11, r6, k70]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have e : rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane 0 =
        rowLane X.S (Model.eqKernelRust slot) X.W X.first seg lane := by
      simp [rowInner, innerRow]
    rw [e]
    refine elistAtH_frame G (by simp [rowLane_length]) (fun a h => .inl ?_) hrow hF
    obtain ⟨-, h1, -⟩ := h; omega

end Rv64mc.ProofF.Keccak.Open
