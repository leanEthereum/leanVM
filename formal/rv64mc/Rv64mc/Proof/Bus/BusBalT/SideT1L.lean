/-
  Rv64mc.Proof.Bus.BusBalT.SideT1L

  The side loop's body of `verify_bus_balance`, its first table's loop (template labels 535 to 548): for each of the
  `n1` placements of side `k`'s first bus layout vector, `eq_above` over the point (`eqAboveSafe`, the point
  `OwnSlice` from `PtOk`), its result stored at `T1 + 16 j`. The measure is `n1 - j` (`t1l_loop`); `side_t1` chains
  the body's start from `LInv k` (label 477) to `T1Inv` (label 548).

  ## Main results

  * `rd_hf`, `sls_keep`, `t1l_loop`, `side_t1`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT1a
import Rv64mc.Proof.Bus.GkrT.ProductsLoop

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

/-- A frame word read through a store into the heap. -/
theorem rd_hf {X : MachineState} {a c v : Word} (ha : a.toNat + 8 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hc1 : 18446744073709550464 ≤ c.toNat) :
    (X.setMem a v).getMem (top + c) = X.getMem (top + c) := by
  have := env.layout
  have := c.isLt
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [BitVec.toNat_add]
  omega

/-- The frame words `T1LInv` names, kept by a memory agreeing on the frame. -/
theorem sls_keep {k : Nat} {M1 X Y : MachineState} {t : Word}
    (h : ∀ c : Word, 18446744073709550464 ≤ c.toNat → Y.getMem (top + c) = X.getMem (top + c))
    (hA : SlA top k M1 X) (hB : SlB top k M1 X) (hT : T1Sl top k M1 X t) :
    SlA top k M1 Y ∧ SlB top k M1 Y ∧ T1Sl top k M1 Y t := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> rw [h _ (by decide)]
  exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2, hT.1, hT.2.1, hT.2.2]

set_option rv_sym.heap true in
/-- **The first table's loop** (label 535), `j` of its `n1` elements written: `eq_above` over the point, its result
    stored at `t + 16 j`, then the next element or, after the last, label 548. The measure is `n1 - j`. -/
theorem t1l_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1152 + needE ≤ need)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t : Word)
    (hnext : ∀ t R M, T1Inv env ret top regs m k M1 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (vecLen M1 (BLA top k)).toNat ∧ T1LInv env ret top regs m k M1 t j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1070, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have heq' := Multilinear.EqAboveSafeT.eqAboveSafe heq
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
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
  -- the source vector's buffer, nonempty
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
  -- the point, a slice owned by the caller
  have hPt := hF.2.1.1
  have hown : ∀ X : MachineState, (env.next M1).toNat ≤ (env.next X).toNat →
      (env.next X).toNat ≤ env.heapEnd.toNat →
      Multilinear.OwnSliceT.OwnSlice env X (top + 18446744073709550464#64)
        (M1.getMem (top + 18446744073709550704#64)) (M1.getMem (top + 18446744073709550696#64)).toNat :=
    fun X h1 h2 => Multilinear.OwnSliceT.OwnSlice.of_bufT (hPt.1.mono h1) hPt.2.1 h2
  generalize hqd : vecPtr M1 (BLA top k) = q at hR hq
  have e1 := GkrT.cur_lo q j (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hK (And.intro hA (And.intro hB hT)))
  have hY := PLift.up hown
  clear hB0 h2 h8 h23 h24 h18 h9 h27 h19 h20 h21 h25 h26 hK hA hB hT hI1 hF hV hPt hown
  rv_introT hR
  rv_symT hp stop [1070, 1096] with [hL, hlim] using [heq']
  · exact hY.down M hn1 hnM
  all_goals
    subst hqd
    obtain ⟨hK, hA, hB, hT⟩ := hX.down
    obtain ⟨k1, -⟩ := bodyK_none hC.tO hlim hK hret1_14 hret1_16 hret1_15 keep1_1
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
  · have hj : j + 1 < (vecLen M1 (BLA top k)).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (vecLen M1 (BLA top k)).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, rfl, hk3, rfl, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, k3, hS.1, hS.2.1, hS.2.2, ht1, by rw [nn3, nn2]; omega, ht3⟩⟩
  · exact hnext t _ _ ⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k3, hS.1, hS.2.1, hS.2.2,
      .inr ⟨ht1, by rw [nn3, nn2]; omega, ht3⟩⟩

/-- **The body's start through the first table**: from `LInv k` (label 477) to `T1Inv` (label 548), or the guest's
    abort. -/
theorem side_t1 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hnext : ∀ M1 t R M, T1Inv env ret top regs m k M1 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  t1e_ok env p i L hp hstk (by omega) h16 hW hC k fun M1 =>
    t1r_ok env p i L hp hL hnH hhe hstop hstk h16 hW hC k M1
      (t1a_ok env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC k M1
        (fun t R M h => t1l_loop env p i L hp hL hnE heq hstop hstk h16 hW hC k M1 t (hnext M1)
          (vecLen M1 (BLA top k)).toNat R M
          ⟨0, by omega, h⟩)
        (hnext M1))

end Rv64mc.Proof.Bus.BusBalT
