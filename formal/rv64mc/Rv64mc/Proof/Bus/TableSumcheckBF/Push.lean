/-
  Rv64mc.Proof.Bus.TableSumcheckBF.Push

  `TableSumcheckBP.Push` restated in namespace `BF`, over `TableSumcheckBF.Defs`' `RowsXP`: `next_scalars` is
  called under its no-abort contract and `NextScalarsF.specF` together (`ns_sealF`), whose fresh vector and the
  point's fresh copy give the pushed row's `FrX` (`RowsXP.push`).

  `rows` in `table_sumcheck` with the rows' points (`TableSumcheckBP`), the push and the loop: `TableSumcheckB`'s
  `rb2_okB`, `l5B` and `rows_okB` over the invariants with the points. The push writes the point's header
  `(h, Qp, h)` into the new row, so its length is the pair's height and its buffer the `Placed` copy (`RowsXP.push`).

  ## Main results

  * `rb2_okP`, `l5P`, `rows_okP`
-/

import Rv64mc.Proof.Bus.TableSumcheckBF.Rows
import Rv64mc.Proof.Transcript.NextScalarsF

namespace Rv64mc.Proof.Bus.TableSumcheckB.BF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The offsets of a `Saved` list outside `next_scalars`' slot, for literal offsets. -/
local macro "outs" : tactic =>
  `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    BitVec.toNat_ofNat]; omega))

/-- `next_scalars`' postcondition with no abort, its length the count, its heap use and its vector fresh, sealed. -/
@[irreducible] def NsPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  NsPostB env regs m r' m' ∧ Transcript.NextScalarsF.FreshOk env regs m m'

/-- **`next_scalars`' contracts with no abort and with its vector fresh at the call**, from `NsPreB` to `NsPostF`. -/
theorem ns_sealF {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : NsW env p j n)
    (hf : Transcript.NextScalarsF.specF env p j n) :
    HoldsT env p j n (NsPreB env) (NsPostF env) (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  refine ((ns_sealB h).and_both hf).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, ?_⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs', hP, hF⟩, hc⟩ => ⟨⟨ha, hf', hs', ?_⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  · unfold NsPreB at hP; exact hP.1
  · unfold NsPostF; exact ⟨hP, hF.2⟩

-- One executor run over `next_scalars` and the push, carrying the rows' values and points and the budget.
set_option maxHeartbeats 450000 in
set_option rv_sym.heap true in
/-- **`next_scalars(width)` and the push with no abort** (instructions 270 to 301): to the loop's head with `k + 1`
    rows, past the last pair, or with `next_scalars`' `Err` to instruction 473. -/
theorem rb2_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 336 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    (hnsF : Transcript.NextScalarsF.specF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP Qp : Word} {k : Nat}
    (hnext : ∀ R M, L5P env L ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hend : ∀ R M, S481P env ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S270P env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, h22, h23, h25, h8, h18, hk, hhN, h16h, hB, hF, hPt, hWt, hRH, hRo, hD, h80, hPQ⟩, hdw, hda⟩,
    hTX, hNX, hRX, hwd, h20, hppl, hqf⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hns' := ns_sealF hns hnsF
  have htop := (hC.lts (by omega)).2.2
  have hkT : k < nT regs := lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hkH : k < nH regs := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  obtain ⟨hw1, hw92⟩ := wOf_le (hCB.shape.op k hkH)
  have hfn : (env.next M).toNat + nsW ≤ env.heapEnd.toNat := by
    have h1 := fit_row hCB hx2 hkT
    have h2 := hTX.2
    have e : pR (eqN regs m) = 16 * eqN regs m + 7 + nsW := rfl
    omega
  have hX := PLift.up
    (And.intro hB (And.intro hF (And.intro hPt (And.intro hWt (And.intro hRH (And.intro hRo (And.intro hD (And.intro hPQ
      (And.intro hTX (And.intro hNX (And.intro hRX (And.intro hwd (And.intro h20 (And.intro hppl hqf))))))))))))))
  clear hB hF hPt hWt hRH hRo hD hPQ hTX hNX hRX hwd h20 hppl hqf
  rv_introT hR
  rv_symT hp stop [482, 962, 946] with [hL, hlim] using [hns']
  · exact hdw
  · obtain ⟨hB, -, -, -, -, -, -, -, hTX, -, -, hwd, -, -, -⟩ := hX.down
    have e24 := (keep_args4 hC (by omega) hx2 hB).2.2.2
    unfold NsPreB Transcript.NextScalarsB.PreB
    refine ⟨nspre_of hC hB hlim hW h16 ?_ ?_ ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · exact e24
    · rw [e24]; exact hTX.1
    · rw [e24]; exact sp_at hCB hC hB hlim hx2
    · unfold Fits Transcript.NextScalarsB.nsBudget
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      exact fits_ns hfn (by omega)
  all_goals
    obtain ⟨hB, hF, hPt, hWt, hRH, hRo, hD, hPQ, hTX, hNX, hRX, hwd, h20, hppl, hqf⟩ := hX.down
    have hRo1 := hRo.1
    have hLk : k < (regs .x12).toNat := by omega
  all_goals try (
    rcases hRo1 with h0 | ⟨hw, hal, -, -⟩
    · omega
    have := hW.nextAddr_ge
    have := hW.heapEnd_le
    unfold InWin at hw
    first
      | (rw [inWindow_iff]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  all_goals
    unfold NsPostF NsPostB Transcript.NextScalarsF.FreshOk Transcript.NextScalarsEB.PostE
      Transcript.NextScalarsB.PostB Transcript.NextScalarsT.PostT Transcript.NextScalarsEB.LenEq
      Transcript.NextScalarsB.nsBudget at hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_16
    obtain ⟨⟨⟨⟨⟨hT1, -, hP1, hV1⟩, hG1⟩, hLen1⟩, hnb1⟩, hFr1⟩ := hret1_16
    have hT : top.toNat + 32 ≤ (m.getMem (top + 24#64)).toNat := hC.hT
    have hlt : (m.getMem (top + 24#64)).toNat + 360 ≤ 0xc0000000 := (hC.lts (by omega)).2.1
    have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
    rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at hT1 hP1 hG1
    obtain ⟨hB1, rd1⟩ := base_call hC hB hlim hret1_14 hret1_17 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.ResultVecE.byteSize] at ha
      rcases ha with h | h | h
      · rw [e192] at h
        exact .inl ⟨by omega, by omega⟩
      · rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at h; exact .inr (.inr (.inl h))
      · rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at h; exact .inr (.inr (.inr h))) keep1_1 hT1 hP1 hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have rdk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
        (a.toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 168 ≤ a.toNat) → m1.getMem a = M.getMem a :=
      fun a h1 h2 h3 => rd1 a h1 fun ha => by
        simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize] at ha
        rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at ha
        rcases ha with h | h | h
        · rw [e192] at h; omega
        · omega
        · have e := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
          simp only [Layouts.Transcript.stream_offset] at e; omega
    have F1 : FR top regs P N W m1 := Saved.keepOut (by omega) rdk (by outs) hF
    have R1 : RH top RP (regs .x12) k m1 := Saved.keepOut (by omega) rdk (by outs) hRH
    have D1 : m1.getMem (top + 18446744073709551416#64) = L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo :=
      (rdk _ (by tn) (by tn) (by left; tn)).trans hD
  · exact herr _ _ ⟨rfl, hB1, (rdk _ (by tn) (by tn) (by left; tn)).trans hF.2.2.2.2.1⟩
  rotate_right
  · have := (rdk _ (by tn) (by tn) (by right; tn)).trans hRH.1
    rw [this] at hc
    have := congrArg BitVec.toNat hc
    omega
  all_goals
    have hV : VecT env m1 (top + 18446744073709551424#64) 16 := hV1 hc_1
    have hL1 := hLen1 hc_1
    have h80' : m1.getMem (top + 18446744073709551408#64) = R .x20 := (rdk _ (by tn) (by tn) (by left; tn)).trans h80
    have hnx1 := hB1.1.1.2.1
    have hn1 := hret1_14.1
    have hkM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
      keep1_2 b (.inl hb) fun ha => by
        simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize] at ha
        rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at ha
        have := hB.1.1.2.1
        have := env.layout
        rcases ha with h | h | h
        · rw [e192] at h; omega
        · omega
        · have e := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
          simp only [Layouts.Transcript.stream_offset] at e; omega
    have hRo1' := hRo.keep hn1 hkM
    have hRX1 := hRX.keep hRo hn1 hkM
    have e432 : top + 18446744073709551424#64 + 8#64 = top + 18446744073709551432#64 := by
      rw [BitVec.add_assoc]; rfl
    have e440 : top + 18446744073709551424#64 + 16#64 = top + 18446744073709551440#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e440, hwd] at hL1
    have hpl := vec_placed hV (by rw [Runtime.VecHdrT.vecLen_eq, e440, hL1]; exact hw1)
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, e432, e440, hL1] at hpl
    obtain h0 | ⟨hw, hal, hlo, hhi⟩ := hRo1
    · omega
    have hlw := hw.lt
    have ea : (RP + R .x25).toNat = RP.toNat + 48 * k := by rw [BitVec.toNat_add, h25]; omega
    have hRo2 := push_ok' (s := top + 18446744073709551424#64) (s8 := top + 18446744073709551432#64)
      (s16 := top + 18446744073709551440#64) (Q := Qp) (w0 := m1.getMem (top + 18446744073709551408#64))
      (w2 := R .x20) hRo1' hnx1 hLk h16h (hPQ.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩) hV ea h80' rfl
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    have hRX2 := RowsXP.push (w0 := m1.getMem (top + 18446744073709551408#64)) (w1 := Qp) (w2 := R .x20)
      (w3 := m1.getMem (top + 18446744073709551424#64)) (w4 := m1.getMem (top + 18446744073709551432#64))
      (w5 := m1.getMem (top + 18446744073709551440#64)) hRX1 hRo1' hnx1 hLk ea hL1 (by rw [hL1]; exact hpl) h20
      (hppl.imp (fun h => Nat.le_trans h hn1) id)
      (by rw [h20]; exact hqf.imp id fun ⟨q1, q2⟩ => ⟨q1, by omega⟩)
      (.inr ⟨by
        rcases hFr1 hc_1 with h0 | h0
        · have hlc := hV.2.2
          rw [Runtime.VecHdrT.vecLen_eq, e440, hL1] at hlc
          omega
        · rw [Runtime.VecHdrT.vecPtr_eq, e432] at h0
          have := hB.1.1.1
          omega, by rw [hL1]; exact hpl⟩)
    have bP := base_push6 (w0 := m1.getMem (top + 18446744073709551408#64)) (w1 := Qp) (w2 := R .x20)
      (w3 := m1.getMem (top + 18446744073709551424#64)) (w4 := m1.getMem (top + 18446744073709551432#64))
      (w5 := m1.getMem (top + 18446744073709551440#64)) (a := RP + R .x25) hC hB1 hlim (by omega) (by omega)
    have nP := push6_next (X := m1) (w0 := m1.getMem (top + 18446744073709551408#64)) (w1 := Qp) (w2 := R .x20)
      (w3 := m1.getMem (top + 18446744073709551424#64)) (w4 := m1.getMem (top + 18446744073709551432#64))
      (w5 := m1.getMem (top + 18446744073709551440#64)) (a := RP + R .x25) (by omega) (by omega) hnx1
    have hl := env.layout
    generalize hY : ((((((m1.setMem (RP + R .x25) (m1.getMem (top + 18446744073709551408#64))).setMem
      (RP + R .x25 + 8#64) Qp).setMem (RP + R .x25 + 16#64) (R .x20)).setMem (RP + R .x25 + 24#64)
      (m1.getMem (top + 18446744073709551424#64))).setMem (RP + R .x25 + 32#64)
      (m1.getMem (top + 18446744073709551432#64))).setMem (RP + R .x25 + 40#64)
      (m1.getMem (top + 18446744073709551440#64))) = Y
    have hYY : push6 m1 (RP + R .x25) (m1.getMem (top + 18446744073709551408#64)) Qp (R .x20)
        (m1.getMem (top + 18446744073709551424#64)) (m1.getMem (top + 18446744073709551432#64))
        (m1.getMem (top + 18446744073709551440#64)) = Y := hY
    rw [hYY] at hRo2 bP nP hRX2
    have pk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → Y.getMem a = m1.getMem a :=
      fun a h1 _ => hYY ▸ push6_ne (by omega) (.inr (by omega))
    have hTt : top.toNat + 32 ≤ (tr m top).toNat := hC.hT
    have pkT : Y.getMem (tr m top) = m1.getMem (tr m top) := hYY ▸ push6_ne (by omega) (.inr (by omega))
    clear hY hYY
    obtain ⟨bY, nY⟩ := base_slot (a := top + 18446744073709551504#64) (v := R .x23 + 1#64) hC bP hlim
      (by tn) (by tn)
    have ex23 : R .x23 + 1#64 = BitVec.ofNat 64 (k + 1) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, h23, BitVec.toNat_ofNat, BitVec.toNat_ofNat])
    have FY := Saved.store (c := 18446744073709551504#64) (v := R .x23 + 1#64) (F1.keep (by omega) pk) (by decide)
    have RY : RH top RP (regs .x12) (k + 1) (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)) := by
      obtain ⟨c1, c2, -⟩ := R1
      refine ⟨?_, ?_, ?_, trivial⟩
      · rw [Transcript.getMem_setMem_off (by decide), pk _ (by tn) (by tn)]; exact c1
      · rw [Transcript.getMem_setMem_off (by decide), pk _ (by tn) (by tn)]; exact c2
      · rw [MachineState.getMem_setMem_eq, ex23]
    have DY : (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)).getMem (top + 18446744073709551416#64) =
        L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo := by
      rw [Transcript.getMem_setMem_off (by decide), pk _ (by tn) (by tn)]; exact D1
    have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
    have hkY : ∀ b : Word, b.toNat < (env.next Y).toNat →
        (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)).getMem b = Y.getMem b :=
      fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [nP] at hb; omega))
    have hRoY : RowsOk env m (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)) RP (regs .x12) (k + 1) :=
      hRo2.keep (by rw [nY]) hkY
    have hRXY := hRX2.keep hRo2 (by rw [nY]) hkY
    have hTY : TX env top m (c6 (eqN regs m) (nT regs) + (k + 1) * pR (eqN regs m))
        (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)) :=
      TX.keep (c := (env.next m1).toNat) ⟨hG1, by omega⟩ (by rw [ground_set hC (by omega), pkT])
        (by rw [nY, nP]; exact row_step hnb1 hTX.2 (by omega))
    have hnY : (env.next M).toNat ≤ (env.next (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64))).toNat := by
      rw [nY, nP]; omega
    have h56 : Y.getMem (top + 18446744073709551360#64) = regs .x12 :=
      (pk _ (by tn) (by tn)).trans F1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h48 : Y.getMem (top + 18446744073709551352#64) = regs .x11 := (pk _ (by tn) (by tn)).trans F1.2.2.2.1
  · have h1x : k + 1 < min (regs .x12).toNat (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [h22, toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]; omega
    obtain h0 | ⟨hHw, -⟩ := hC.log
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    have hlH := hHw.lt
    obtain h0 | ⟨hTw, -⟩ := hC.tab
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    have hlT := hTw.lt
    refine hnext _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, h1x, bY, FY, hPt.mono hnY, hWt.mono hnY, RY, hRoY, DY⟩,
      hTY, hNX, hRXY⟩
    all_goals simp only [Tactic.rf]
    · exact h22
    · rw [toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]
    · rw [toNat_add_ofNat (a := R .x25) (k := 48) (by omega), h25]; omega
    · rw [toNat_add_ofNat (a := R .x8) (k := 8) (by omega), h8]; omega
    · rw [toNat_add_ofNat (a := R .x18) (k := 80) (by omega), h18]; omega
  · have hn1 : k + 1 = min (regs .x12).toNat (regs .x14).toNat := by
      have := congrArg BitVec.toNat hc
      rw [h22, toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23] at this
      exact this.symm
    refine hend _ _ ⟨⟨⟨rfl, bY, FY, hPt.mono hnY, hWt.mono hnY, RY, hRoY⟩, ?_, ?_, ?_⟩, hTY, hRXY, hn1⟩
    · rw [Tactic.rf_get_x27]; exact h56
    · rw [Tactic.rf_get_x23, toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]
    · rw [Tactic.rf_get_x12]; exact h48

/-- **`rows`' loop with no abort** (instructions 241 to 301), from the head with `j` rows: past the last pair
    (`S481P`), or `next_scalars`' `Err`. -/
theorem l5P (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needC needN : Nat} (hnA : 336 + needA ≤ need) (hnC : 336 + needC ≤ need)
    (hnN : 336 + needN ≤ need) (hal : AlW env p L.alloc.idx needA) (hcp : CpW env p L.memcpy.idx needC)
    (hns : NsW env p L.nextScalars.idx needN) (hnsF : Transcript.NextScalarsF.specF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word}
    (hend : ∀ n R M, S481P env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧ L5P env L ret top regs m P N W RP j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧ L5P env L ret top regs m P N W RP j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  have hj := hI.1.2.2.2.2.2.2.1
  refine ra_okP env p i L hp hL hnA hnC hal hcp hstk h16 hW hC hCB hx2 (fun Qp R M h => ?_) R M hI
  refine rb1_okP env p i L hp hdata hstk h16 hW hC hCB hx2 (by omega) (fun R M h' => ?_) R M h
  refine rb2_okP env p i L hp hL hnN hns hnsF hstk h16 hW hC hCB hx2
    (fun R M h'' => ih (k - 1) R M (by omega) ⟨j + 1, by omega, h''⟩) (hend (j + 1)) herr R M h'

/-- **`rows` with no abort** (instructions 203 to 301): from the weights computed to the rows collected (`S481P`),
    none (`S312P`), or `next_scalars`' `Err` (`E473`). -/
theorem rows_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needC needN : Nat} (hnA : 336 + needA ≤ need) (hnC : 336 + needC ≤ need)
    (hnN : 336 + needN ≤ need) (hal : AlW env p L.alloc.idx needA) (hcp : CpW env p L.memcpy.idx needC)
    (hns : NsW env p L.nextScalars.idx needN) (hnsF : Transcript.NextScalarsF.specF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hend : ∀ RP n R M, S481P env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (hnone : ∀ RP R M, S312P env ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ :=
  r0_okP env p i L hp hL hnA hal hstk h16 hW hC hCB hx2
    (fun RP R M h => l5P env p i L hp hL hdata hnA hnC hnN hal hcp hns hnsF hstk h16 hW hC hCB hx2 (hend RP) herr
      (min (regs .x12).toNat (regs .x14).toNat) R M ⟨0, (Nat.sub_zero _).symm, h⟩) hnone


end Rv64mc.Proof.Bus.TableSumcheckB.BF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.BF.rows_okP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.BF.rows_okP
