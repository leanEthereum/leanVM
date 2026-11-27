/-
  Rv64mc.Proof.Bus.BusBalT.SideT2L

  The side loop's body of `verify_bus_balance`, its second table's loop (template labels 587 to 600): `eq_above`
  over the point for each placement of side `k`'s bus layout's second vector, its result stored at `T2 + 16 j`. The
  measure is `n2 - j` (`t2l_loop`); `side_t2` chains the body from `LInv k` (label 477) to `T2Inv` (label 600).

  ## Main results

  * `t2s_keep`, `t2l_loop`, `side_t2`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT2

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- The second table's frame words kept by a memory agreeing on the frame. -/
theorem t2s_keep {k : Nat} {M1 X Y : MachineState} {t : Word}
    (h : ∀ c : Word, 18446744073709550464 ≤ c.toNat → Y.getMem (top + c) = X.getMem (top + c))
    (hT : T2Sl top k M1 X t) : T2Sl top k M1 Y t := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [h _ (by decide)]
  exacts [hT.1, hT.2.1, hT.2.2]

set_option rv_sym.heap true in
/-- **The second table's loop** (label 587), `j` of its `n2` elements written. The measure is `n2 - j`. -/
theorem t2l_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1152 + needE ≤ need)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t : Word)
    (hnext : ∀ t R M, T2Inv env ret top regs m k M1 t1 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (M1.getMem (BLA top k + 40#64)).toNat ∧ T2LInv env ret top regs m k M1 t1 t j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have heq' := Multilinear.EqAboveSafeT.eqAboveSafe heq
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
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
  have hV := (bl_vecs hk3 hF.1).2
  have hq := vec_buf hV (by rw [Runtime.VecHdrT.vecLen_eq, add_cc]; omega)
  rw [Runtime.VecHdrT.vecLen_eq, add_cc, Runtime.VecHdrT.vecPtr_eq, add_cc8] at hq
  have hPt := hF.2.1.1
  have hown : ∀ X : MachineState, (env.next M1).toNat ≤ (env.next X).toNat →
      (env.next X).toNat ≤ env.heapEnd.toNat →
      Multilinear.OwnSliceT.OwnSlice env X (top + 18446744073709550464#64)
        (M1.getMem (top + 18446744073709550704#64)) (M1.getMem (top + 18446744073709550696#64)).toNat :=
    fun X h1 h2 => Multilinear.OwnSliceT.OwnSlice.of_bufT (hPt.1.mono h1) hPt.2.1 h2
  generalize hqd : M1.getMem (BLA top k + 32#64) = q at hR hq
  have e1 := GkrT.cur_lo q j (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hK (And.intro hS (And.intro hT1 hT)))
  have hY := PLift.up hown
  clear hB0 h2 h8 h23 h24 h27 h9 h22 h18 h19 h20 h25 h26 hK hS hT1 hT hI1 hF hV hPt hown
  rv_introT hR
  rv_symT hp stop [1174, 1200] with [hL, hlim] using [heq']
  · exact hY.down M hn1 hnM
  all_goals
    subst hqd
    obtain ⟨hK, hS, hT1, hT⟩ := hX.down
    obtain ⟨k1, -⟩ := bodyK_none hC.tO hlim hK hret1_14 hret1_16 hret1_15 keep1_1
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
  · have hj : j + 1 < (M1.getMem (BLA top k + 40#64)).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (M1.getMem (BLA top k + 40#64)).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, rfl, hk3, rfl, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, k3, hS', hT1', hT', ht1, by rw [nn3, nn2]; omega, ht3⟩⟩
  · exact hnext t _ _ ⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k3, hS', hT1', hT',
      .inr ⟨ht1, by rw [nn3, nn2]; omega, ht3⟩⟩

/-- **The body's start through the second table**: from `LInv k` (label 477) to `T2Inv` (label 600), or the guest's
    abort. -/
theorem side_t2 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needE : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hnE : 1152 + needE ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat)
    (hnext : ∀ M1 t1 t R M, T2Inv env ret top regs m k M1 t1 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  side_t1 env p i L hp hL hnA hnH hnR hnE hal hhe hrs heq hstop hstk h16 hW hC k fun M1 t1 =>
    t2a_ok env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC k M1 t1
      (fun t R M h => t2l_loop env p i L hp hL hnE heq hstop hstk h16 hW hC k M1 t1 t (hnext M1 t1)
        (M1.getMem (BLA top k + 40#64)).toNat R M ⟨0, by omega, h⟩)
      (hnext M1 t1)

end Rv64mc.Proof.Bus.BusBalT
