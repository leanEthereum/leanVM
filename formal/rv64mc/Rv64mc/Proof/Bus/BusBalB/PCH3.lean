/-
  Rv64mc.Proof.Bus.BusBalB.PCH3

  The windows of the side loop's head's `eq_above` calls with no abort: every placement of side `k`'s bus layout (its
  framework's, `0`, `log_memory`, `log_bytecode`, or a block's `log_rows`) is at most the push stacking's depth, the
  point's length (`PtLenW`), below `64` (`DepthW`): so `eq_above`'s window lies within the point and its charge is at
  most `eqB = 64 * 63 + 160`. Read at the iteration's start `M1` from `LayW`'s bus layouts (`BLM`). With them,
  `BusBalT.SideT1L`'s `t1l_loop` with `eq_above`'s no-abort contract with heap use, `HX` within `c1B + j eqB` at
  element `j`; `side_t1B` chains the head from `LInvB k` to `T1Inv` and `HX` within `c1B + 3 eqB`.

  ## Main definitions

  * `fwOf`, `eqB`

  ## Main results

  * `framework_var`, `tables_var`, `tab_len`, `blm_side`, `tb_count`, `win_at`, `cur_eq`, `t1lB`, `side_t1B`
-/

import Rv64mc.Proof.Bus.BusBalB.PCH2
import Rv64mc.Proof.Whir.StackWeightEvaluateB

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK RW BLA T1LInv T1Inv linv_lframe bodyK_none bodyK_fresh bodyK_low rd_hf
  sls_keep kpf)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `eq_above`'s charge over a point shorter than `64`. -/
abbrev eqB : Nat := 64 * 63 + 160

/-- Side `k`'s framework sizes. -/
def fwOf (l : Model.LayoutRust) (k : Nat) : List Nat := if k = 2 then [] else [0, l.logMemory, l.logBytecode]

/-- **A framework placement's variables** are the framework's size. -/
theorem framework_var (fw : List Nat) (bs : List BusBlock) (j : Nat)
    (h : j < (Model.busLayoutRust fw bs).framework.length) :
    ((Model.busLayoutRust fw bs).framework[j]).variableCount =
      fw[j]'(by rw [Model.busLayoutRust_framework_length] at h; exact h) := by
  simp only [Model.busLayoutRust, List.getElem_take, List.getElem_map, List.getElem_zip]
  exact List.getElem_append_left _

/-- **A table placement's variables** are its block's `log_rows`. -/
theorem tables_var (fw : List Nat) (bs : List BusBlock) (j : Nat)
    (h : j < (Model.busLayoutRust fw bs).tables.length) :
    ((Model.busLayoutRust fw bs).tables[j]).variableCount =
      (bs[j]'(by simp [Model.busLayoutRust, Model.stackOffsetsRust_length] at h; omega)).logRows := by
  simp [Model.busLayoutRust, List.getElem_append_right]

theorem tab_len (fw : List Nat) (bs : List BusBlock) :
    (Model.busLayoutRust fw bs).tables.length = bs.length := by
  simp [Model.busLayoutRust, Model.stackOffsetsRust_length]

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **Side `k`'s bus layout** in the frame, of the Model layout `l`. -/
theorem blm_side {l : Model.LayoutRust} {M : MachineState} {k : Nat} (h : BLM top l M) (hk : k < 3) :
    BLOne M (BLA top k) (fwOf l k) (sideBl l k) := by
  obtain ⟨b1, b2, b3⟩ := h
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
    rw [e]; exact b1
  · have e : BLA top 1 = top + 18446744073709550808#64 := by
      simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
    rw [e]; exact b2
  · have e : BLA top 2 = top + 18446744073709550864#64 := by
      simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
    rw [e]; exact b3

/-- **The tables' placements' count** in the frame at the iteration's start: side `k`'s blocks. -/
theorem tb_count {k : Nat} {R1 : Reg → Word} {M1 : MachineState} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hk : k < 3) (hI : LInv env ret top regs m k R1 M1)
    (hL : Spec.Bus.LayoutAt env m (regs .x11) l bc) :
    (M1.getMem (BLA top k + 40#64)).toNat = (sideBl l k).length := by
  obtain ⟨b1, b2, b3⟩ := (BusBalT.linv_lframe hI).1
  have hlen := (blk_at_model hL hk).1
  have e40 : M1.getMem (BLA top k + 40#64) = vecLen M1 (BLA top k + 24#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, BusBalT.add_cc]
  rw [e40]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
    rw [e, b1.2.2.2]; exact hlen
  · have e : BLA top 1 = top + 18446744073709550808#64 := by
      simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
    rw [e, b2.2.2.2]; exact hlen
  · have e : BLA top 2 = top + 18446744073709550864#64 := by
      simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
    rw [e, b3.2.2.2]; exact hlen

/-- **The head's `eq_above` windows at the iteration's start**: the point's length (`sp + 0xe8`) below `64`, every
    framework and table placement's variables at most it. -/
theorem win_at {k : Nat} {R1 : Reg → Word} {M1 : MachineState} (hk : k < 3)
    (hI : LInv env ret top regs m k R1 M1) (hX : BXJ env top regs m (cA + cB + k * cS) k 0 M1) :
    (M1.getMem (top + 18446744073709550696#64)).toNat < 64 ∧
      (∀ j, j < (vecLen M1 (BLA top k)).toNat →
        (M1.getMem (vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * j))).toNat ≤
          (M1.getMem (top + 18446744073709550696#64)).toNat) ∧
      (∀ j, j < (M1.getMem (BLA top k + 40#64)).toNat →
        (M1.getMem (M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * j))).toNat ≤
          (M1.getMem (top + 18446744073709550696#64)).toNat) := by
  have hsz := (sizes_at hk hI hX).1
  obtain ⟨-, -, -, hP, ⟨l, bc, W, hL, hOk, hR, hB, -⟩, -, -⟩ := hX
  have hBO := Layout.LayoutOkModel.LayoutBounds.busLayoutOk hOk.ok.bounds
  have hd := hBO.push.depth
  have e8 : top + 18446744073709550800#64 = top + 18446744073709550752#64 + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hpt : (M1.getMem (top + 18446744073709550696#64)).toNat =
      (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth := by
    unfold PtLenW at hP
    rw [hP, e8, hB.1.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hone := blm_side hB hk
  refine ⟨by rw [hpt]; exact hd, fun j hj => ?_, fun j hj => ?_⟩
  · have hfl : j < (Model.busLayoutRust (fwOf l k) (sideBl l k)).framework.length := by
      rw [Model.busLayoutRust_framework_length]
      unfold fwOf; rw [hsz] at hj; split <;> simp_all
    rw [(hone.1.2 j hfl).1, framework_var _ _ j hfl, hpt]
    have hk2 : k ≠ 2 := by rintro rfl; rw [hsz] at hj; simp at hj
    have hm : (fwOf l k)[j]'(by rw [Model.busLayoutRust_framework_length] at hfl; exact hfl) ∈
        [0, l.logMemory, l.logBytecode] := by
      have g : ∀ (L' : List Nat) (h : j < L'.length), L' = [0, l.logMemory, l.logBytecode] →
          L'[j] ∈ [0, l.logMemory, l.logBytecode] := by
        rintro L' h rfl; exact List.getElem_mem h
      exact g _ _ (by unfold fwOf; simp [hk2])
    have := hBO.push.framework _ hm
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact this
  · have hc := tb_count hk hI hL
    have htl : j < (Model.busLayoutRust (fwOf l k) (sideBl l k)).tables.length := by
      rw [tab_len]; omega
    have ep : M1.getMem (BLA top k + 32#64) = vecPtr M1 (BLA top k + 24#64) := by
      rw [Runtime.VecHdrT.vecPtr_eq, BusBalT.add_cc8]
    rw [ep, (hone.2.1.2 j htl).1, tables_var _ _ j htl, hpt]
    have := rows_le hOk hR hk (j := j) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact this

/-- The cursor's previous word, `b + (16 j + 8) - 8`, is `b + 16 j`. -/
theorem cur_eq (b : Word) (j : Nat) :
    b + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 = b + BitVec.ofNat 64 (16 * j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd, BitVec.add_zero]

set_option rv_sym.heap true in
/-- **The first table's loop with no abort** (label 535), `j` of its `n1 ≤ 3` elements written, `HX` within
    `c1B + j eqB`: `eq_above` over the point, its window within the point. The measure is `n1 - j`. -/
theorem t1lB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1152 + needE ≤ need)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t : Word)
    (hnext : ∀ t R M, T1Inv env ret top regs m k M1 t R M ∧ HX env top regs m k M1 (c1B + 3 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (vecLen M1 (BLA top k)).toNat ∧ T1LInv env ret top regs m k M1 t j R M ∧
      HX env top regs m k M1 (c1B + j * eqB) M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1070, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI, hH⟩ ih => ?_
  obtain ⟨h2, h8, h23, h24, hk3, h18, h9, h27, h19, h20, h21, h25, h26, hjn, hK, hA, hB, hT, ht1, ht2, ht3⟩ := hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x18 = BLA top k ∧
      R .x9 = vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * j + 8) ∧
      R .x27 = vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * (vecLen M1 (BLA top k)).toNat + 8) ∧
      R .x19 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x20 = M1.getMem (top + 18446744073709550696#64) ∧
      R .x21 = M1.getMem (top + 18446744073709550704#64) ∧ R .x25 = RW top k 16 M1 ∧ R .x26 = RW top k 64 M1 :=
    ⟨h2, h8, h23, h24, h18, h9, h27, h19, h20, h21, h25, h26⟩
  have hB0 := hK.1
  have hc0 := hB0.1.2.1
  have hn0 := hB0.1.1.1
  have hs0 := hB0.1.2.2.1
  have hnM := hB0.1.1.2.1
  have hhe := hW.heapEnd_le
  have hge := hW.next_ge
  have hn1 := hK.2.2.2.2.2.2
  obtain ⟨R1, hI1⟩ := hK.2.1
  have hF := linv_lframe hI1
  have hn3 : (vecLen M1 (BLA top k)).toNat ≤ 3 := by rw [(sizes_at hk3 hI1 hH.1).1]; split <;> omega
  obtain ⟨hp64, hwf, -⟩ := win_at hk3 hI1 hH.1
  have e1B : c1B = 334 := rfl
  have eB : eqB = 4192 := rfl
  have eH : headB = 230442 := rfl
  have hjm : (j + 1) * eqB ≤ 3 * eqB := Nat.mul_le_mul_right eqB (by omega)
  have hfit := head_fit (d := eqB) hCB hk3 hH (by rw [Nat.succ_mul] at hjm; omega)
  have hV : Runtime.VecReprT.VecT env M1 (BLA top k) 16 := (BusBalT.bl_vecs hk3 hF.1).1
  have hq := BusBalT.vec_buf hV (by omega)
  -- the placement's variables, read now, within the point
  have hv : (M.getMem (vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)).toNat ≤
      (M1.getMem (top + 18446744073709550696#64)).toNat := by
    rw [cur_eq, bodyK_low hC (by omega) hK (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hwf j hjn
  -- the point, a slice owned by the caller
  have hPt := hF.2.1.1
  have hown : ∀ X : MachineState, (env.next M1).toNat ≤ (env.next X).toNat →
      (env.next X).toNat ≤ env.heapEnd.toNat →
      Multilinear.OwnSliceT.OwnSlice env X (top + 18446744073709550464#64)
        (M1.getMem (top + 18446744073709550704#64)) (M1.getMem (top + 18446744073709550696#64)).toNat :=
    fun X h1 h2 => Multilinear.OwnSliceT.OwnSlice.of_bufT (hPt.1.mono h1) hPt.2.1 h2
  generalize hqd : vecPtr M1 (BLA top k) = q at hR hq hv
  have e1 := GkrT.cur_lo q j (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hK (And.intro hA (And.intro hB (And.intro hT hH))))
  have hY := PLift.up hown
  clear hB0 h2 h8 h23 h24 h18 h9 h27 h19 h20 h21 h25 h26 hK hA hB hT hI1 hF hV hPt hown hH hwf
  rv_introT hR
  rv_symT hp stop [1070, 1096] with [hL, hlim, hv, hp64] using [heq]
  · exact hY.down M hn1 hnM
  · unfold Fits
    show (env.next M).toNat + (64 * (M1.getMem (top + 18446744073709550696#64)).toNat + 160) ≤ _
    omega
  all_goals
    subst hqd
    obtain ⟨hK, hA, hB, hT, hH⟩ := hX.down
    have hlay := env.layout
    obtain ⟨k1, -⟩ := bodyK_none hC.tO hlim hK hret1_14 hret1_17 hret1_15 keep1_1
    have n1 := hret1_14.1
    have n1h := k1.1.1.1.2.1
    have b1 : (env.next m1).toNat ≤ (env.next M).toNat + eqB := by
      have h := hret1_16
      rw [show Multilinear.EqAboveB.eqAboveBudget _ M = 64 * (M1.getMem (top + 18446744073709550696#64)).toNat + 160
        from rfl] at h
      omega
    obtain ⟨k2, nn2⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (v := r1 .x10) hC.tO hlim (by rw [e3]; omega) (by rw [e3]; omega) k1
    obtain ⟨k3, nn3⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8)) (v := r1 .x11) hC.tO hlim
      (by rw [e4]; omega) (by rw [e4, nn2]; omega) k2
    have x3 := hx_set hC (hx_set hC (hx_call hC hlim hH keep1_1 b1) (by rw [e3]; omega) nn2)
      (by rw [e4]; omega) nn3
    have hS := sls_keep (X := M) (Y := (MachineState.setMem m1
        (t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) (r1 .x10)).setMem
        (t + BitVec.ofNat 64 (16 * j + 8)) (r1 .x11)) (fun c hc => by
      rw [rd_hf (by rw [e4]; omega) hlim hc, rd_hf (by rw [e3]; omega) hlim hc, kpf keep1_1 hlim hc]) hA hB hT
  · have hj : j + 1 < (vecLen M1 (BLA top k)).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (vecLen M1 (BLA top k)).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, rfl, hk3, rfl, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, k3, hS.1, hS.2.1, hS.2.2, ht1, by rw [nn3, nn2]; omega, ht3⟩,
      hx_mono x3 (by rw [Nat.add_mul, Nat.one_mul]; omega)⟩
  · exact hnext t _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k3, hS.1, hS.2.1, hS.2.2,
      .inr ⟨ht1, by rw [nn3, nn2]; omega, ht3⟩⟩, hx_mono x3 (by rw [Nat.add_mul, Nat.one_mul] at hjm; omega)⟩

/-- **The body's start through the first table with no abort**: from `LInvB k` (label 477) to `T1Inv` and `HX`
    within `c1B + 3 eqB` (label 548). -/
theorem side_t1B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needE : Nat} (hnA : 1152 + needA ≤ need) (hnR : 1152 + needR ≤ need)
    (hnE : 1152 + needE ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat)
    (hnext : ∀ M1 t R M, T1Inv env ret top regs m k M1 t R M ∧ HX env top regs m k M1 (c1B + 3 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  t1eB env p i L hp hstk (by omega) h16 hW hC k fun M1 =>
    t1rB env p i L hp (by omega) hstk h16 hW hC k M1
      (t1aB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hCB k M1
        (fun t R M h => t1lB env p i L hp hL hnE heq hstk h16 hW hC hCB k M1 t (hnext M1)
          (vecLen M1 (BLA top k)).toNat R M ⟨0, by omega, h.1, hx_mono h.2 (by omega)⟩)
        (fun t R M h => hnext M1 t R M ⟨h.1, hx_mono h.2 (by omega)⟩))

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.win_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.win_at

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.side_t1B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.side_t1B
