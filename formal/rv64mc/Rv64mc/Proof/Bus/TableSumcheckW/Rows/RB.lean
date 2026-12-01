/-
  Rv64mc.Proof.Bus.TableSumcheckW.Rows.RB

  The second half of a pass of `rows`' loop with values (instructions 264 to 301): `TableSumcheckT.rb1_ok` with the
  width's word the table `k`'s `Table::width` (its opcode read below the entry's `NEXT`, `opcode_at`; the static
  table `widths_getD`), and `TableSumcheckT.rb2_ok` with `next_scalars(width)` through its total and partial contracts
  combined (`ns_sealF`): its `Err` makes the mirror's run `none` (`err_G`), its `Ok` the row
  `(point[..h], scalars)` and the transcript at the next state (`rowsW_step`).

  ## Main results

  * `rb1_okF`, `rb2_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Rows.RBDefs

namespace Rv64mc.Proof.Bus.TableSumcheckW.Rows

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr RowsOk FR RH S270 S481 E473 push6 push6_ne push6_next push_ok'
  base_push6 base_call base_slot keep_args4 shl3)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The offsets of a `Saved` list outside `next_scalars`' slot, for literal offsets. -/
local macro "outs" : tactic =>
  `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The table's kind and its width's address with values** (instructions 264 to 270). -/
theorem rb1_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needP : Nat} (hnP : 336 + needP ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N W RP Qp : Word} {k : Nat}
    (hok : ∀ R M, S270F env a L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S264F env a L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hS, hPW, hQl⟩
  have hX := PLift.up hS
  have hZ := PLift.up (And.intro hPW hQl)
  obtain ⟨hR, -, -, -, -, h18, hk, -, -, hB, -⟩ := hS
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨l12, -⟩ := lens hA
  have hkT : k < a.tables.length := by omega
  have hop := opcode_at hA hC hx2 (by omega) hB hkT h18
  clear hB hPW hQl
  obtain h0 | ⟨hTw, hTa⟩ := hC.tab
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlT := hTw.lt
  have hA := PLift.up hA
  clear l12 hkT
  rv_introT hR
  rv_symT hp stop [540] with [hL, hlim] using [hpb]
  have hD := hX.down.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e, hk5⟩ := shl3 hc
  have hl : d_c48_a47cc263_words.length = 6 := rfl
  have hd := hW.data_ok _ (hdata _ (List.mem_singleton_self _) (M.getMem (R .x18)).toNat (by rw [hl]; omega))
  have hw := (hdata.words (List.mem_singleton_self _)).get hs0 (M.getMem (R .x18)).toNat (by rw [hl]; omega)
  have hop6 : (a.tables.getD k default).opcode < 6 := by omega
  have hw' : M.getMem (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * (M.getMem (R .x18)).toNat)) =
      BitVec.ofNat 64 (a.tables.getD k default).width := by
    rw [hw, ← List.getD_eq_getElem _ 0#64, hop, widths_getD hop6]
  refine hok _ _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hop6⟩
  · obtain ⟨-, h⟩ := hX.down
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, h⟩
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.1
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.2
  · exact hZ.down.1
  · exact hZ.down.2
  · simp only [Tactic.rf]; rw [hD, e]; exact hw'

-- One executor run over `next_scalars` and the push, carrying the values besides `rb2_ok`'s.
set_option maxHeartbeats 470000 in
set_option rv_sym.heap true in
/-- **`next_scalars(width)` and the push with values** (instructions 270 to 301): to the loop's head with `k + 1`
    rows, past the last pair, or with `next_scalars`' `Err` (the run `none`) to instruction 473. -/
theorem rb2_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 336 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N W RP Qp : Word} {k : Nat}
    (hnext : ∀ R M, L5F env a L ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hend : ∀ R M, S481F env a ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S270F env a L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, h22, h23, h25, h8, h18, hk, hhN, h16h, hB, hF, hPt, hWt, hRH, hRo, hD, h80, hPQ⟩, hdw,
    hda⟩,
    ⟨pt, claim, tc, rs, hG, hTr, hCl, hrs, hH, hh, hle, hq⟩, hql, hwd, hop⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨l12, l14⟩ := lens hA
  have hkz : k < (a.tables.zip a.heights).length := by rw [List.length_zip]; omega
  have hns' := ns_sealF hns hnsP tc
  have hpf := hTr.2
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up
    (And.intro hB (And.intro hF (And.intro hPt (And.intro hWt (And.intro hRH (And.intro hRo (And.intro hD hPQ)))))))
  have hZ := PLift.up (And.intro hG (And.intro hTr (And.intro hCl (And.intro hrs (And.intro hH (And.intro hh
    (And.intro hle (And.intro hq (And.intro hql (And.intro hwd (And.intro hop (And.intro hkz hpf))))))))))))
  have hA := PLift.up hA
  clear hB hF hPt hWt hRH hRo hD hPQ hG hTr hCl hrs hH hh hle hq hql hwd hop hkz hpf l12 l14
  rv_introT hR
  rv_symT hp stop [482, 962, 946] with [hL, hlim] using [hns']
  · exact hdw
  · obtain ⟨hB, -⟩ := hX.down
    exact nsPreF_of hA.down hC hx2 hB hlim hW h16 hZ.down.2.1
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
          exact (keep_args4 hC (by omega) hx2 hB).2.2.2)
  all_goals
    obtain ⟨hB, hF, hPt, hWt, hRH, hRo, hD, hPQ⟩ := hX.down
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
    unfold NsPostF Transcript.NextScalarsT.PostT at hret1_16
    obtain ⟨hT1x, hFP⟩ := hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hT1x
    obtain ⟨hT1, -, hP1, hV1⟩ := hT1x
    have hT : top.toNat + 32 ≤ (m.getMem (top + 24#64)).toNat := hC.hT
    have hlt : (m.getMem (top + 24#64)).toNat + 360 ≤ 0xc0000000 := (hC.lts (by omega)).2.1
    have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
    have e24 := (keep_args4 hC (by omega) hx2 hB).2.2.2
    rw [e24] at hT1 hP1
    obtain ⟨hB1, rd1⟩ := base_call hC hB hlim hret1_14 hret1_17 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.ResultVecE.byteSize] at ha
      rcases ha with h | h | h
      · rw [e192] at h
        exact .inl ⟨by omega, by omega⟩
      · rw [e24] at h; exact .inr (.inr (.inl h))
      · rw [e24] at h; exact .inr (.inr (.inr h))) keep1_1 hT1 hP1 hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have rdk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
        (a.toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 168 ≤ a.toNat) → m1.getMem a = M.getMem a :=
      fun a h1 h2 h3 => rd1 a h1 fun ha => by
        simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize] at ha
        rw [e24] at ha
        rcases ha with h | h | h
        · rw [e192] at h; omega
        · omega
        · have e := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
          simp only [Layouts.Transcript.stream_offset] at e; omega
    have F1 : FR top regs P N W m1 := TableSumcheckT.Saved.keepOut (by omega) rdk (by outs) hF
    have R1 : RH top RP (regs .x12) k m1 := TableSumcheckT.Saved.keepOut (by omega) rdk (by outs) hRH
    have D1 : m1.getMem (top + 18446744073709551416#64) = L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo :=
      (rdk _ (by tn) (by tn) (by left; tn)).trans hD
    obtain ⟨hG, hTr, hCl, hrs, hH, hh, hle, hq, hql, hwd, hop, hkz, hpf⟩ := hZ.down
    have hcl1 : ClaimF top m1 claim :=
      ⟨(rdk _ (by tn) (by tn) (by left; tn)).trans hCl.1, (rdk _ (by tn) (by tn) (by left; tn)).trans hCl.2⟩
  · refine herr _ _ ⟨⟨rfl, hB1, (rdk _ (by tn) (by tn) (by left; tn)).trans hF.2.2.2.2.1⟩, err_G hG hkz ?_⟩
    have hn := ns_err hFP (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hc)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hn
    rw [hwd, width_lt hop] at hn
    exact hn
  rotate_right
  · have := (rdk _ (by tn) (by tn) (by right; tn)).trans hRH.1
    rw [this] at hc
    have := congrArg BitVec.toNat hc
    omega
  all_goals
    have hV := hV1 hc_1
    obtain ⟨xs, t', hnsr, ⟨ptr, cap, hvv, hfr⟩, hT1'⟩ :=
      ns_ok hFP (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hc_1)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hnsr hvv hfr hT1'
    rw [hwd, width_lt hop] at hnsr
    rw [e24] at hT1'
    have h80' : m1.getMem (top + 18446744073709551408#64) = R .x20 := (rdk _ (by tn) (by tn) (by left; tn)).trans h80
    have hnx1 := hB1.1.1.2.1
    have hn1 := hret1_14.1
    have hkM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
      keep1_2 b (.inl hb) fun ha => by
        simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize] at ha
        rw [e24] at ha
        have := hB.1.1.2.1
        have := env.layout
        rcases ha with h | h | h
        · rw [e192] at h; omega
        · omega
        · have e := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
          simp only [Layouts.Transcript.stream_offset] at e; omega
    have hRo1' := hRo.keep hn1 hkM
    obtain h0 | ⟨hw, hal, hlo, hhi⟩ := hRo1
    · omega
    have hlw := hw.lt
    have ea : (RP + R .x25).toNat = RP.toNat + 48 * k := by rw [BitVec.toNat_add, h25]; omega
    have hRo2 := push_ok' (s := top + 18446744073709551424#64) (s8 := top + 18446744073709551432#64)
      (s16 := top + 18446744073709551440#64) (Q := Qp) (w0 := m1.getMem (top + 18446744073709551408#64))
      (w2 := R .x20) hRo1' hnx1 hLk h16h (hPQ.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩) hV ea h80' rfl
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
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
    rw [hYY] at hRo2 bP nP
    have pk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → Y.getMem a = m1.getMem a :=
      fun a h1 _ => hYY ▸ push6_ne (by omega) (.inr (by omega))
    clear hY
    obtain ⟨bY, nY⟩ := base_slot (a := top + 18446744073709551504#64) (v := R .x23 + 1#64) hC bP hlim
      (by tn) (by tn)
    have ex23 : R .x23 + 1#64 = BitVec.ofNat 64 (k + 1) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, h23, BitVec.toNat_ofNat, BitVec.toNat_ofNat])
    have FY := TableSumcheckT.Saved.store (c := 18446744073709551504#64) (v := R .x23 + 1#64)
      (F1.keep (by omega) pk) (by decide)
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
    have hRoY : RowsOk env m (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)) RP (regs .x12) (k + 1) :=
      hRo2.keep (by rw [nY]) fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [nP] at hb; omega))
    have hnY : (env.next M).toNat ≤ (env.next (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64))).toNat := by
      rw [nY, nP]; omega
    have h56 : Y.getMem (top + 18446744073709551360#64) = regs .x12 :=
      (pk _ (by tn) (by tn)).trans F1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h48 : Y.getMem (top + 18446744073709551352#64) = regs .x11 := (pk _ (by tn) (by tn)).trans F1.2.2.2.1
    have hRWY : RowsW env a top regs m P N W RP (k + 1)
        (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)) :=
      rowsW_step hA.down hC hx2 hlim hG hrs hH hh hle hq hql
        (hPQ.imp id fun ⟨_, _, h, _⟩ => h.resolve_left (by omega)) hkz hop hnsr hT1' hpf hvv hfr hcl1 hkM hn1
        hnx1 hRo hRo1' hLk ea (by rw [h80']) rfl h16h rfl (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) hYY hRo2 (by omega) (by omega) bY
    clear hYY
  · have h1x : k + 1 < min (regs .x12).toNat (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [h22, toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]; omega
    obtain h0 | ⟨hHw, -⟩ := hC.log
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    have hlH := hHw.lt
    obtain h0 | ⟨hTw, -⟩ := hC.tab
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    have hlT := hTw.lt
    refine hnext _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, h1x, bY, FY, hPt.mono hnY, hWt.mono hnY, RY, hRoY,
      DY⟩,
      hRWY⟩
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
    obtain ⟨l12, l14⟩ := lens hA.down
    refine hend _ _ ⟨⟨⟨rfl, bY, FY, hPt.mono hnY, hWt.mono hnY, RY, hRoY⟩, ?_, ?_, ?_⟩,
      s481_of hRWY (by rw [List.length_zip]; omega)⟩
    · rw [Tactic.rf_get_x27]; exact h56
    · rw [Tactic.rf_get_x23, toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]
    · rw [Tactic.rf_get_x12]; exact h48

end Rv64mc.Proof.Bus.TableSumcheckW.Rows

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Rows.rb1_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Rows.rb1_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Rows.rb2_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Rows.rb2_okF
