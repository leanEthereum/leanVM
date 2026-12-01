/-
  Rv64mc.Proof.Bus.BusBalW.Side.H1

  The side loop's head with values, its first table's loop (template labels 535 to 548): `BusBalT.t1l_loop`'s run
  with `eq_above`'s functional contract (`EqAboveT.specT` at the point `pt`), so the table holds the placements'
  selectors (`selE`) as it grows: `T1LInvV` is `T1LInv` with the first `j` selectors at the table, `T1InvV` `T1Inv`
  with all of them. The point and the placements are read at the side's start `M1`, below `NEXT` there, so the body
  keeps them (`bodyK_low`).

  ## Main definitions

  * `selL`, `T1LInvV`, `T1InvV`

  ## Main results

  * `selL_succ`, `t1l_loopV`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT1L
import Rv64mc.Proof.Bus.BusBalT.SideD
import Rv64mc.Proof.Bus.BusLayoutW.Vals
import Rv64mc.Proof.Bus.BusBalW.Side.HeadAlg
import Rv64mc.Proof.Bus.BusBalW.Side.V0

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The selectors' limbs at `pt` of the first `j` placements of `ps`. -/
abbrev selL (pt : List E) (ps : List Model.PlacementRust) (j : Nat) : List (Word × Word) :=
  ((ps.take j).map (selE pt)).map Model.limbs

theorem selL_succ (pt : List E) (ps : List Model.PlacementRust) (j : Nat) (h : j < ps.length) :
    selL pt ps (j + 1) = selL pt ps j ++ [Model.limbs (selE pt ps[j])] := by
  unfold selL
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]

theorem selL_length (pt : List E) (ps : List Model.PlacementRust) (j : Nat) :
    (selL pt ps j).length = min j ps.length := by
  simp [selL]

/-- **The point `pt` at the side's start `M1`**: its pointer and length at `sp + 0xf0`, `sp + 0xe8`, live. -/
def PtAt (env : Env) (top : Word) (M1 : MachineState) (pt : List E) : Prop :=
  SliceArgs EListAt M1 (M1.getMem (top + 18446744073709550704#64)) (M1.getMem (top + 18446744073709550696#64))
      (pt.map Model.limbs) ∧
    env.Live M1 (M1.getMem (top + 18446744073709550704#64)) (Layouts.E.byteSize * pt.length)

/-- **`T1LInv` with values**: the table `t` holds the first `j` selectors of the placements `fw` at `pt`. -/
def T1LInvV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (pt : List E) (fw : List Model.PlacementRust) (t : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  T1LInv env ret top regs m k M1 t j R M ∧ EListAt M t (selL pt fw j) ∧ Hi top M1 M

/-- **`T1Inv` with values**: the table `t` holds the selectors of the placements `fw` at `pt`. -/
def T1InvV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (pt : List E) (fw : List Model.PlacementRust) (t : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  T1Inv env ret top regs m k M1 t R M ∧ EListAt M t (selL pt fw fw.length) ∧ Hi top M1 M ∧
    t.toNat + 16 * fw.length ≤ (env.next M).toNat

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- A cursor `16 j + 8` past `b`, back 8 bytes. -/
theorem cur_back (b : Word) (j : Nat) :
    b + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 = b + BitVec.ofNat 64 (16 * j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]

/-- The point's elements at a memory agreeing with `M1` below `NEXT` there. -/
theorem ptAt_low {M1 M : MachineState} {pt : List E} (h : PtAt env top M1 pt)
    (hlo : ∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c) :
    EListAt M (M1.getMem (top + 18446744073709550704#64)) (pt.map Model.limbs) := by
  obtain ⟨⟨-, he⟩, hl⟩ := h
  unfold Env.Live at hl
  refine he.keep fun b hb => hlo b ?_
  unfold InRange at hb
  simp only [List.length_map] at hb
  omega

-- The executor's run of the body with `eq_above`'s functional post and the table's values exceeds the default.
set_option maxHeartbeats 370000 in
set_option rv_sym.heap true in
/-- **The first table's loop with values** (label 535): `t1l_loop` with `eq_above`'s value stored. -/
theorem t1l_loopV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1152 + needE ≤ need)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t : Word) (pt : List E)
    (fw : List Model.PlacementRust) (hpt : PtAt env top M1 pt) (hfw : PlW M1 (vecPtr M1 (BLA top k)) fw)
    (hfl : (vecLen M1 (BLA top k)).toNat = fw.length) (hvc : ∀ x ∈ fw, x.variableCount < 2 ^ 64)
    (hnext : ∀ t R M, T1InvV env ret top regs m k M1 pt fw t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (vecLen M1 (BLA top k)).toNat ∧ T1LInvV env ret top regs m k M1 pt fw t j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1070, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, ⟨hI, hE, hH⟩⟩ ih => ?_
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
  have hlo : ∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c := fun c hc =>
    bodyK_low hC hlim hK hc
  have hV : VecT env M1 (BLA top k) 16 := by
    obtain ⟨b1, b2, b3⟩ := hF.1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
      rw [e]; exact b1.1
    · have e : BLA top 1 = top + 18446744073709550808#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e]; exact b2.1
    · have e : BLA top 2 = top + 18446744073709550864#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e]; exact b3.1
  have hq : 0x10000000 ≤ (vecPtr M1 (BLA top k)).toNat ∧
      (vecPtr M1 (BLA top k)).toNat + 16 * (vecLen M1 (BLA top k)).toNat ≤ (env.next M1).toNat ∧
      (vecPtr M1 (BLA top k)).toNat % 8 = 0 := by
    rw [Runtime.VecHdrT.vecPtr_eq]
    have h1 := hV.2.1.2.2.1
    have h2 := hV.2.2
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at h1
    rw [Runtime.VecHdrT.vecCap_eq] at h2
    rcases h1 with h1 | ⟨h1, h3, h4⟩
    · omega
    · unfold Env.Live at h3
      have := Nat.mul_le_mul_right 16 h2
      exact ⟨h1, by omega, h4⟩
  have hPt := hF.2.1.1
  have hown : ∀ X : MachineState, (env.next M1).toNat ≤ (env.next X).toNat →
      (env.next X).toNat ≤ env.heapEnd.toNat →
      Multilinear.OwnSliceT.OwnSlice env X (top + 18446744073709550464#64)
        (M1.getMem (top + 18446744073709550704#64)) (M1.getMem (top + 18446744073709550696#64)).toNat :=
    fun X h1 h2 => Multilinear.OwnSliceT.OwnSlice.of_bufT (hPt.1.mono h1) hPt.2.1 h2
  -- the `j`-th placement, read at `M`
  have hjf : j < fw.length := by omega
  have hpl0 : M.getMem (vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) =
      BitVec.ofNat 64 fw[j].variableCount := by
    rw [cur_back, hlo _ (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact (hfw.2 j hjf).1
  have hpl1 : M.getMem (vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * j + 8)) = fw[j].index := by
    have e : (vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * j + 8)).toNat =
        (vecPtr M1 (BLA top k)).toNat + 16 * j + 8 := by rw [toNat_add_ofNat (by omega)]; omega
    rw [hlo _ (by rw [e]; omega)]
    exact (hfw.2 j hjf).2
  have hptM := ptAt_low hpt hlo
  have hplen : M1.getMem (top + 18446744073709550696#64) = BitVec.ofNat 64 pt.length := by
    rw [hpt.1.1, List.length_map]
  have hvcj : fw[j].variableCount % 18446744073709551616 = fw[j].variableCount :=
    Nat.mod_eq_of_lt (hvc _ (List.getElem_mem hjf))
  have hsel : (⟨fw[j].variableCount, fw[j].index⟩ : Model.PlacementRust).eqAbove pt = some (selE pt fw[j]) :=
    eqAbove_sel _ _
  generalize hqd : vecPtr M1 (BLA top k) = q at hR hq hpl0 hpl1
  have e1 := GkrT.cur_lo q j (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have heq' := heq pt
  have hX := PLift.up (And.intro hK (And.intro hA (And.intro hB (And.intro hT (And.intro hE hH)))))
  have hY := PLift.up (And.intro hown (And.intro hptM hsel))
  clear hB0 h2 h8 h23 h24 h18 h9 h27 h19 h20 h21 h25 h26 hK hA hB hT hI1 hF hV hPt hown hE hptM hsel hlo hpt hfw hH
  rv_introT hR
  rv_symT hp stop [1070, 1096] with [hL, hlim, hpl0, hpl1] using [heq']
  · rw [List.length_map]; exact hplen
  · exact hY.down.2.1
  · obtain ⟨hown, hptM, -⟩ := hY.down
    have hptl : pt.length < 2 ^ 64 := by
      have := hptM.1; simp only [List.length_map, Layouts.E.byteSize] at this; omega
    have h := hown M hn1 hnM
    rw [hplen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptl] at h
    exact h
  all_goals
    subst hqd
    obtain ⟨hK, hA, hB, hT, hE, hH⟩ := hX.down
    obtain ⟨k1, kk1⟩ := bodyK_none hC.tO hlim hK hret1_14 hret1_17 hret1_15 keep1_1
    have hH1 := ((hH.call kk1).low (v := r1 .x10) (by rw [e3]; have := env.layout; omega)).low (v := r1 .x11)
      (by rw [e4]; have := env.layout; omega)
    have n1 := hret1_14.1
    have n1h := k1.1.1.1.2.1
    obtain ⟨k2, nn2⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (v := r1 .x10) hC.tO hlim (by rw [e3]; omega) (by rw [e3]; omega) k1
    obtain ⟨k3, nn3⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8)) (v := r1 .x11) hC.tO hlim
      (by rw [e4]; omega) (by rw [e4, nn2]; omega) k2
    have hS := sls_keep (X := M) (Y := (MachineState.setMem m1
        (t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) (r1 .x10)).setMem
        (t + BitVec.ofNat 64 (16 * j + 8)) (r1 .x11)) (fun c hc => by
      rw [rd_hf (by rw [e4]; omega) hlim hc, rd_hf (by rw [e3]; omega) hlim hc, kpf keep1_1 hlim hc]) hA hB hT
    obtain ⟨v0, v1⟩ := hret1_16 (selE pt fw[j]) (by
      simpa [Spec.Multilinear.EqAbove.placement, Lprog.updReg_apply, Tactic.rf, hpl0, hpl1, hvcj]
        using hY.down.2.2)
    have hE1 : EListAt m1 t (selL pt fw j) := hE.keep fun b hb => kk1 b (.inl (by
      unfold InRange at hb; simp only [selL_length, Layouts.E.byteSize] at hb; omega))
    have hE2 := EListAt.snocC hE1 (e := Model.limbs (selE pt fw[j])) (by rw [selL_length]; omega) v0 v1
    rw [selL_length, Nat.min_eq_left (by omega), ← selL_succ pt fw j hjf] at hE2
  · have hj : j + 1 < (vecLen M1 (BLA top k)).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (vecLen M1 (BLA top k)).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, rfl, hk3, rfl, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, k3, hS.1, hS.2.1, hS.2.2, ht1, by rw [nn3, nn2]; omega, ht3⟩,
      hE2, hH1⟩
  · have hj : j + 1 = fw.length := by
      rw [GkrT.cur_next] at hc
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    refine hnext t _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k3, hS.1, hS.2.1, hS.2.2,
      .inr ⟨ht1, by rw [nn3, nn2]; omega, ht3⟩⟩, ?_⟩
    exact ⟨by rw [← hj]; exact hE2, hH1, by rw [nn3, nn2]; omega⟩

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.t1l_loopV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.t1l_loopV
