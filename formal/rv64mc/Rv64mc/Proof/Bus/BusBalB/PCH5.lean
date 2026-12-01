/-
  Rv64mc.Proof.Bus.BusBalB.PCH5

  The side loop's head with no abort, its second table's loop (template labels 587 to 600): `BusBalT.SideT2L`'s
  `t2l_loop` with `eq_above`'s no-abort contract with heap use, `HX` within `c2B + j eqB` at element `j`: each table
  placement's variables, its block's `log_rows`, lie within the point (`win_at`). `side_t2B` chains the head from
  `LInvB k` to `T2Inv` and `HX` within `c2B + 51 eqB`.

  ## Main results

  * `t2lB`, `side_t2B`
-/

import Rv64mc.Proof.Bus.BusBalB.PCH4

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK RW BLA T1Inv T2LInv T2Inv FRC TabOk linv_lframe bodyK_none bodyK_fresh
  bodyK_low rd_hf kpf slC_keep frc_call t2s_keep bl_vecs vec_buf add_cc add_cc8)
open Rv64mc.Proof.Bus.BusBalT (FRC.set TabOk.mono)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
/-- **The second table's loop with no abort** (label 587), `j` of its `n2 ≤ 51` elements written, `HX` within
    `c2B + j eqB`: `eq_above` over the point, its window within the point. The measure is `n2 - j`. -/
theorem t2lB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1152 + needE ≤ need)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t : Word)
    (hnext : ∀ t R M, T2Inv env ret top regs m k M1 t1 t R M ∧ HX env top regs m k M1 (c2B + 51 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (M1.getMem (BLA top k + 40#64)).toNat ∧ T2LInv env ret top regs m k M1 t1 t j R M ∧
      HX env top regs m k M1 (c2B + j * eqB) M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI, hH⟩ ih => ?_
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
  have hn51 := (sizes_at hk3 hI1 hH.1).2.2
  obtain ⟨hp64, -, hwt⟩ := win_at hk3 hI1 hH.1
  have e2B : c2B = 16316 := rfl
  have eB : eqB = 4192 := rfl
  have eH : headB = 230442 := rfl
  have hjm : (j + 1) * eqB ≤ 51 * eqB := Nat.mul_le_mul_right eqB (by omega)
  have hfit := head_fit (d := eqB) hCB hk3 hH (by rw [Nat.succ_mul] at hjm; omega)
  have hV := (bl_vecs hk3 hF.1).2
  have hq := vec_buf hV (by rw [Runtime.VecHdrT.vecLen_eq, add_cc]; omega)
  rw [Runtime.VecHdrT.vecLen_eq, add_cc, Runtime.VecHdrT.vecPtr_eq, add_cc8] at hq
  have hv : (M.getMem (M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * j + 8) +
      18446744073709551608#64)).toNat ≤ (M1.getMem (top + 18446744073709550696#64)).toNat := by
    rw [cur_eq, bodyK_low hC (by omega) hK (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hwt j hjn
  have hPt := hF.2.1.1
  have hown : ∀ X : MachineState, (env.next M1).toNat ≤ (env.next X).toNat →
      (env.next X).toNat ≤ env.heapEnd.toNat →
      Multilinear.OwnSliceT.OwnSlice env X (top + 18446744073709550464#64)
        (M1.getMem (top + 18446744073709550704#64)) (M1.getMem (top + 18446744073709550696#64)).toNat :=
    fun X h1 h2 => Multilinear.OwnSliceT.OwnSlice.of_bufT (hPt.1.mono h1) hPt.2.1 h2
  generalize hqd : M1.getMem (BLA top k + 32#64) = q at hR hq hv
  have e1 := GkrT.cur_lo q j (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hK (And.intro hS (And.intro hT1 (And.intro hT hH))))
  have hY := PLift.up hown
  clear hB0 h2 h8 h23 h24 h27 h9 h22 h18 h19 h20 h25 h26 hK hS hT1 hT hI1 hF hV hPt hown hH hwt
  rv_introT hR
  rv_symT hp stop [1174, 1200] with [hL, hlim, hv, hp64] using [heq]
  · exact hY.down M hn1 hnM
  · unfold Fits
    show (env.next M).toNat + (64 * (M1.getMem (top + 18446744073709550696#64)).toNat + 160) ≤ _
    omega
  all_goals
    subst hqd
    obtain ⟨hK, hS, hT1, hT, hH⟩ := hX.down
    obtain ⟨k1, -⟩ := bodyK_none hC.tO hlim hK hret1_14 hret1_17 hret1_15 keep1_1
    have n1 := hret1_14.1
    have n1h := k1.1.1.1.2.1
    have hlay := env.layout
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
  · have hj : j + 1 < (M1.getMem (BLA top k + 40#64)).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (M1.getMem (BLA top k + 40#64)).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, rfl, hk3, rfl, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, k3, hS', hT1', hT', ht1, by rw [nn3, nn2]; omega, ht3⟩,
      hx_mono x3 (by rw [Nat.add_mul, Nat.one_mul]; omega)⟩
  · exact hnext t _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k3, hS', hT1', hT',
      .inr ⟨ht1, by rw [nn3, nn2]; omega, ht3⟩⟩, hx_mono x3 (by rw [Nat.add_mul, Nat.one_mul] at hjm; omega)⟩

/-- **The body's start through the second table with no abort**: from `LInvB k` (label 477) to `T2Inv` and `HX`
    within `c2B + 51 eqB` (label 600). -/
theorem side_t2B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needE : Nat} (hnA : 1152 + needA ≤ need) (hnR : 1152 + needR ≤ need)
    (hnE : 1152 + needE ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat)
    (hnext : ∀ M1 t1 t R M, T2Inv env ret top regs m k M1 t1 t R M ∧ HX env top regs m k M1 (c2B + 51 * eqB) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  side_t1B env p i L hp hL hnA hnR hnE hal hrs heq hstk h16 hW hC hCB k fun M1 t1 =>
    t2aB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hCB k M1 t1
      (fun t R M h => t2lB env p i L hp hL hnE heq hstk h16 hW hC hCB k M1 t1 t (hnext M1 t1)
        (M1.getMem (BLA top k + 40#64)).toNat R M ⟨0, by omega, h.1, hx_mono h.2 (by omega)⟩)
      (fun t R M h => hnext M1 t1 t R M ⟨h.1, hx_mono h.2 (by omega)⟩)

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.side_t2B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.side_t2B
