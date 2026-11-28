/-
  Rv64mc.Proof.Bus.BusBalT.SideT3L

  The side loop's body of `verify_bus_balance`, the xor loop (template labels 640 to 649): each fingerprint `xor`
  `beta` stored at `T3 + 16 j`. The measure is `n3 - j` (`t3l_loop`); `side_t3` chains the body from `LInv k`
  (label 477) to `T3Inv` (label 649, before `dot`).

  ## Main results

  * `t3l_loop`, `side_t3`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT3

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

set_option rv_sym.heap true in
/-- **The xor loop** (label 640), `j` of the `n3` fingerprints shifted. The measure is `n3 - j`. -/
theorem t3l_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (t1 t2 t : Word)
    (hnext : ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (RW top k 16 M1).toNat ∧ T3LInv env ret top regs m k M1 t1 t2 t j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1280, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
  obtain ⟨h2, h8, h23, hk3, h10, h22, h11, h12, h13, h16', h17, hjn, hT, ht1, ht2, ht3⟩ := hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x10 = RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) ∧
      R .x22 = RW top k 8 M1 + BitVec.ofNat 64 (16 * (RW top k 16 M1).toNat + 8) ∧
      R .x11 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x12 = t ∧ R .x13 = RW top k 16 M1 ∧
      R .x16 = RW top k 64 M1 ∧ R .x17 = RW top k 72 M1 := ⟨h2, h8, h23, h10, h22, h11, h12, h13, h16', h17⟩
  have hK := hT.1
  have hB0 := hK.1
  have hc0 := hB0.1.2.1
  have hn0 := hB0.1.1.1
  have hs0 := hB0.1.2.2.1
  have hnM := hB0.1.1.2.1
  have hhe := hW.heapEnd_le
  have hge := hW.next_ge
  have hlay := env.layout
  have hn1 := hK.2.2.2.2.2.2
  obtain ⟨R1, hI1⟩ := hK.2.1
  have hq := (fp_buf ((linv_lframe hI1).2.2.2.2.1 k hk3)).2 (by omega)
  generalize hfd : RW top k 8 M1 = f at hR hq
  have e1 := GkrT.cur_lo f j (by omega)
  have e2 : (f + BitVec.ofNat 64 (16 * j + 8)).toNat = f.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up hT
  clear hB0 h2 h8 h23 h10 h22 h11 h12 h13 h16' h17 hK hT hI1
  rv_introT hR
  rv_symT hp stop [1280, 1298] with [hlim]
  all_goals
    subst hfd
    obtain ⟨hK, hS, hT3, hT1, hT2⟩ := hX.down
    obtain ⟨k2, nn2⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (v := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))
      hC.tO hlim (by rw [e3]; omega) (by rw [e3]; omega) hK
    obtain ⟨k3, nn3⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8))
      (v := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))) hC.tO hlim
      (by rw [e4]; omega) (by rw [e4, nn2]; omega) k2
    have q1 : FRC top M _ := ((FRC.refl (top := top) (X := M)).set (a := t + BitVec.ofNat 64 (16 * j + 8) +
      18446744073709551608#64) (v := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) +
        18446744073709551608#64)) (by rw [e3]; omega)).set (a := t + BitVec.ofNat 64 (16 * j + 8))
      (v := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))) (by rw [e4]; omega)
    have hT3' := t3sl_keep (X := M) (Y := (M.setMem (t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))).setMem
      (t + BitVec.ofNat 64 (16 * j + 8)) (RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))))
      (fun c hc => by
      rw [rd_hf (by rw [e4]; omega) hlim (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        rd_hf (by rw [e3]; omega) hlim (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]) hT3
    have hM : T3Mem env ret top regs m k M1 t1 t2 _ := ⟨k3, slC_keep (by omega) q1.1 q1.2 hS, hT3',
      TabOk.mono hT1 (by rw [nn3, nn2]), TabOk.mono hT2 (by rw [nn3, nn2])⟩
  · have hj : j + 1 < (RW top k 16 M1).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (RW top k 16 M1).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, hk3, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, hM, ht1, by rw [nn3, nn2]; omega, ht3⟩⟩
  · exact hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, hM, .inr ⟨ht1, by rw [nn3, nn2]; exact ht2, ht3⟩⟩

/-- **The body's start through the three tables**: from `LInv k` (label 477) to `T3Inv` (label 649), or the guest's
    abort. -/
theorem side_t3 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hnext : ∀ M1 t1 t2 R M, T3Inv env ret top regs m k M1 t1 t2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  side_t2 env p i L hp hL hnA hnH hnR hnE hal hhe hrs heq hstop hstk h16 hW hC k fun M1 t1 t2 =>
    t3a_ok env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC k M1 t1 t2
      (fun t R M h => t3l_loop env p i L hp hstk (by omega) h16 hW hC k M1 t1 t2 t (hnext M1 t1 t2)
        (RW top k 16 M1).toNat R M ⟨0, by omega, h⟩)
      (hnext M1 t1 t2)

end Rv64mc.Proof.Bus.BusBalT
