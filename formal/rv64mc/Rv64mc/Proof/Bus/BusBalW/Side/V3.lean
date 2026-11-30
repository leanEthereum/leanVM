/-
  Rv64mc.Proof.Bus.BusBalW.Side.V3

  The side loop's head with values, its second table's loop (template labels 587 to 600): `BusBalT.t2l_loop`'s run
  with `eq_above`'s functional contract at the point `pt`, as `H1.t1l_loopV`, so the table `t` holds the tables'
  placements' selectors as it grows (`T2LInvV`, `T2InvV`), the first table's values `l1` kept below it.

  ## Main definitions

  * `T2LInvV`, `T2InvV`

  ## Main results

  * `t2l_loopV`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT2L
import Rv64mc.Proof.Bus.BusBalW.Side.H1
import Rv64mc.Proof.Bus.BusBalW.Side.V0

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **`T2LInv` with values**: the table `t` holds the first `j` selectors of the placements `tb` at `pt`, the first
    table `t1` its values `l1`, ending at or below `t`. -/
def T2LInvV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (pt : List E) (tb : List Model.PlacementRust) (t1 : Word) (l1 : List (Word × Word)) (t : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  T2LInv env ret top regs m k M1 t1 t j R M ∧ EListAt M t (selL pt tb j) ∧ TabV env M t1 l1 ∧
    t1.toNat + 16 * l1.length ≤ t.toNat ∧ Hi top M1 M

/-- **`T2Inv` with values**: both tables' values. -/
def T2InvV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (pt : List E) (tb : List Model.PlacementRust) (t1 : Word) (l1 : List (Word × Word)) (t : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  T2Inv env ret top regs m k M1 t1 t R M ∧ TabV env M t (selL pt tb tb.length) ∧ TabV env M t1 l1 ∧
    Hi top M1 M

-- The executor's run of the body with `eq_above`'s functional post and the tables' values exceeds the default.
set_option maxHeartbeats 390000 in
set_option rv_sym.heap true in
/-- **The second table's loop with values** (label 587). -/
theorem t2l_loopV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1152 + needE ≤ need)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 : Word) (l1 : List (Word × Word)) (t : Word)
    (pt : List E) (tb : List Model.PlacementRust) (hpt : PtAt env top M1 pt)
    (hfw : PlW M1 (M1.getMem (BLA top k + 32#64)) tb) (hfl : (M1.getMem (BLA top k + 40#64)).toNat = tb.length)
    (hvc : ∀ x ∈ tb, x.variableCount < 2 ^ 64)
    (hnext : ∀ R M, T2InvV env ret top regs m k M1 pt tb t1 l1 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (M1.getMem (BLA top k + 40#64)).toNat ∧
      T2LInvV env ret top regs m k M1 pt tb t1 l1 t j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, ⟨hI, hE, hV1, hd1, hH⟩⟩ ih => ?_
  obtain ⟨h2, h8, h23, h24, hk3, h27, h9, h22, h18, h19, h20, h25, h26, hjn, hK, hS, hT1, hT, ht1, ht2, ht3⟩ := hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x27 = vecLen M1 (BLA top k) ∧
      R .x9 = M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * j + 8) ∧
      R .x22 = M1.getMem (BLA top k + 32#64) +
        BitVec.ofNat 64 (16 * (M1.getMem (BLA top k + 40#64)).toNat + 8) ∧
      R .x18 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x19 = M1.getMem (top + 18446744073709550696#64) ∧
      R .x20 = M1.getMem (top + 18446744073709550704#64) ∧ R .x25 = RW top k 16 M1 ∧ R .x26 = RW top k 64 M1 :=
    ⟨h2, h8, h23, h24, h27, h9, h22, h18, h19, h20, h25, h26⟩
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
  have hV := (bl_vecs hk3 hF.1).2
  have hq := vec_buf hV (by rw [Runtime.VecHdrT.vecLen_eq, add_cc]; omega)
  rw [Runtime.VecHdrT.vecLen_eq, add_cc, Runtime.VecHdrT.vecPtr_eq, add_cc8] at hq
  have hPt := hF.2.1.1
  have hown : ∀ X : MachineState, (env.next M1).toNat ≤ (env.next X).toNat →
      (env.next X).toNat ≤ env.heapEnd.toNat →
      Multilinear.OwnSliceT.OwnSlice env X (top + 18446744073709550464#64)
        (M1.getMem (top + 18446744073709550704#64)) (M1.getMem (top + 18446744073709550696#64)).toNat :=
    fun X h1 h2 => Multilinear.OwnSliceT.OwnSlice.of_bufT (hPt.1.mono h1) hPt.2.1 h2
  have hjf : j < tb.length := by omega
  have hpl0 : M.getMem (M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) =
      BitVec.ofNat 64 tb[j].variableCount := by
    rw [cur_back, hlo _ (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact (hfw.2 j hjf).1
  have hpl1 : M.getMem (M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * j + 8)) = tb[j].index := by
    have e : (M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * j + 8)).toNat =
        (M1.getMem (BLA top k + 32#64)).toNat + 16 * j + 8 := by rw [toNat_add_ofNat (by omega)]; omega
    rw [hlo _ (by rw [e]; omega)]
    exact (hfw.2 j hjf).2
  have hptM := ptAt_low hpt hlo
  have hplen : M1.getMem (top + 18446744073709550696#64) = BitVec.ofNat 64 pt.length := by
    rw [hpt.1.1, List.length_map]
  have hvcj : tb[j].variableCount % 18446744073709551616 = tb[j].variableCount :=
    Nat.mod_eq_of_lt (hvc _ (List.getElem_mem hjf))
  have hsel : (⟨tb[j].variableCount, tb[j].index⟩ : Model.PlacementRust).eqAbove pt = some (selE pt tb[j]) :=
    eqAbove_sel _ _
  generalize hqd : M1.getMem (BLA top k + 32#64) = q at hR hq hpl0 hpl1
  have e1 := GkrT.cur_lo q j (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have heq' := heq pt
  have hX := PLift.up (And.intro hK (And.intro hS (And.intro hT1 (And.intro hT (And.intro hE (And.intro hV1
    (And.intro hd1 hH)))))))
  have hY := PLift.up (And.intro hown (And.intro hptM hsel))
  clear hB0 h2 h8 h23 h24 h27 h9 h22 h18 h19 h20 h25 h26 hK hS hT1 hT hI1 hF hV hPt hown hE hptM hsel hlo hpt hfw
    hV1 hd1 hH
  rv_introT hR
  rv_symT hp stop [1174, 1200] with [hL, hlim, hpl0, hpl1] using [heq']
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
    obtain ⟨hK, hS, hT1, hT, hE, hV1, hd1, hH⟩ := hX.down
    obtain ⟨k1, kk1⟩ := bodyK_none hC.tO hlim hK hret1_14 hret1_17 hret1_15 keep1_1
    have hH1 := ((hH.call kk1).low (v := r1 .x10) (by rw [e3]; have := env.layout; omega)).low (v := r1 .x11)
      (by rw [e4]; have := env.layout; omega)
    have n1 := hret1_14.1
    have n1h := k1.1.1.1.2.1
    have hlay := env.layout
    obtain ⟨k2, nn2⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (v := r1 .x10) hC.tO hlim (by rw [e3]; omega) (by rw [e3]; omega) k1
    obtain ⟨k3, nn3⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8)) (v := r1 .x11) hC.tO hlim
      (by rw [e4]; omega) (by rw [e4, nn2]; omega) k2
    have q1 : FRC top M ((MachineState.setMem m1
        (t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) (r1 .x10)).setMem
        (t + BitVec.ofNat 64 (16 * j + 8)) (r1 .x11)) :=
      ((frc_call keep1_1 (by omega)).set (by rw [e3]; omega)).set (by rw [e4]; omega)
    have hT' := t2s_keep (X := M) (Y := (MachineState.setMem m1
        (t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) (r1 .x10)).setMem
        (t + BitVec.ofNat 64 (16 * j + 8)) (r1 .x11)) (fun c hc => by
      rw [rd_hf (by rw [e4]; omega) hlim hc, rd_hf (by rw [e3]; omega) hlim hc, kpf keep1_1 hlim hc]) hT
    have hS' := slC_keep (by omega) q1.1 q1.2 hS
    have hT1' := TabOk.mono hT1 (by rw [nn3, nn2]; omega)
    have hV1' := ((hV1.call n1 kk1).past (by rw [e3]; omega) nn2).past (by rw [e4]; omega) nn3
    obtain ⟨v0, v1⟩ := hret1_16 (selE pt tb[j]) (by
      simpa [Spec.Multilinear.EqAbove.placement, Lprog.updReg_apply, Tactic.rf, hpl0, hpl1, hvcj]
        using hY.down.2.2)
    have hE1 : EListAt m1 t (selL pt tb j) := hE.keep fun b hb => kk1 b (.inl (by
      unfold InRange at hb; simp only [selL_length, Layouts.E.byteSize] at hb; omega))
    have hE2 := EListAt.snocC hE1 (e := Model.limbs (selE pt tb[j])) (by rw [selL_length]; omega) v0 v1
    rw [selL_length, Nat.min_eq_left (by omega), ← selL_succ pt tb j hjf] at hE2
  · have hj : j + 1 < (M1.getMem (BLA top k + 40#64)).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (M1.getMem (BLA top k + 40#64)).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, rfl, hk3, rfl, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, k3, hS', hT1', hT', ht1, by rw [nn3, nn2]; omega, ht3⟩,
      hE2, hV1', hd1, hH1⟩
  · have hj : j + 1 = tb.length := by
      rw [GkrT.cur_next] at hc
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k3, hS', hT1', hT',
      .inr ⟨ht1, by rw [nn3, nn2]; omega, ht3⟩⟩, ⟨?_, ?_⟩, hV1', hH1⟩
    · rw [← hj]; exact hE2
    · rw [selL_length, Nat.min_self, nn3, nn2]; omega

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.t2l_loopV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.t2l_loopV
