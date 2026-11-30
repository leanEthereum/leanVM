/-
  Rv64mc.Proof.Bus.TableSumcheckBF.Rows

  `TableSumcheckBP.Rows` restated in namespace `BF`, over `TableSumcheckBF.Defs`' `RowsXP` (the rows' inner buffers
  fresh, `FrX`): the point's copy is also fresh unless empty (`S264P`'s last conjunct, from `alloc`'s block above
  `NEXT`).

  `rows` in `table_sumcheck` with the rows' points (`TableSumcheckBP`), the set-up and a pass's first part:
  `TableSumcheckB`'s `r0_okB`, `ra_okB` and `rb1_okB` over the invariants with the points (`L5P`, `S264P`,
  `S270P`). The set-up starts with no rows (`RowsXP.zero`); the point's copy `point[..h].to_vec()` has `h` elements,
  `h` the pair's height read from below the entry's `NEXT` (`hN_at`), and its buffer is `Placed`: the dangling `8`
  when `h = 0`, else the block `alloc(16 h)` returned, below `NEXT`.

  ## Main results

  * `r0_okP`, `ra_okP`, `rb1_okP`
-/

import Rv64mc.Proof.Bus.TableSumcheckBF.Defs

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
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- The rows' buffer allocated (`alloc(48 L)`, `L ≠ 0`), then its header stored; `TX` after `alloc`. -/
local macro "alloc_rows" : tactic => `(tactic| (
    have hL0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (by rw [hL]; exact BitVec.eq_of_toNat_eq h)
    rw [hL, mul48 h48L] at hret1_18
    obtain ⟨hB1, -⟩ := base_callF hC hB hlim hret1_14 hret1_20 hret1_15 (fun _ h => h.elim)
      (fun a h _ => keep1_1 a h) hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have hF1 : FR top regs P N W m1 :=
      FR.keep hFR (by omega) fun a h1 _ => keep1_1 a (Tactic.le_of_toNat (by omega))
    have hn1 := hret1_14.1
    have hnx1 := hret1_14.2.1
    have := hW.next_ge
    have hT1 : TX env top m (c6 (eqN regs m) (nT regs) + 0 * pR (eqN regs m)) m1 := by
      have hT := hC.hT
      refine hTX.keep (keep1_1 _ (Tactic.le_of_toNat (by omega))) ?_
      have g := hret1_19
      simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at g
      rw [hL, mul48 h48L] at g
      have := hTX.2
      have e : c6 (eqN regs m) (nT regs) = c5 (eqN regs m) (nT regs) + (48 * nT regs + 7) := rfl
      have e2 : nT regs = (regs .x12).toNat := rfl
      simp only [Nat.zero_mul, Nat.add_zero]
      omega
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := m1) (c := M.getMem (top + 18446744073709551360#64))
      (RP := r1 .x10) hC hlim hB1 hF1 (hPt.mono hn1) (hWt.mono hn1)
      ⟨.inr ⟨.inl ⟨by omega, by omega⟩, hret1_17, by omega, by omega⟩, h48L, Nat.zero_le _,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hL
    have hT3 := tx_hdr3 (a := M.getMem (top + 18446744073709551360#64)) (b := r1 .x10) (d := 0#64) hC hB1 hlim hT1))

set_option hygiene false in
/-- The widths table's address stored, then the rows' loop head with no rows. -/
local macro "to_loop" : tactic => `(tactic| (
    obtain ⟨b4, n4⟩ := base_slot (a := top + 18446744073709551416#64)
      (v := L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) hC b hlim (by tn) (by tn)
    obtain h0 | ⟨hTw, -⟩ := hC.tab
    · exact absurd (congrArg BitVec.toNat h0) hL0
    have hlT := hTw.lt
    refine hloop _ _ _ ⟨⟨⟨rfl, rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, b4, Saved.store F (by decide),
      Pt.mono (by rw [n4]), Wt.mono (by rw [n4]), Saved.store rh (by decide), ro.mono0 (by rw [n4]),
      MachineState.getMem_setMem_eq⟩, TX.slot hC b hlim (by tn) (by tn) hT3, hNX,
      RowsXP.zero⟩
    all_goals try simp only [Tactic.rf]))

set_option rv_sym.heap true in
/-- **`Vec::with_capacity(tables.len())` and the zip's set-up with no abort** (instructions 203 to 240): to the
    rows' loop head with no rows, or with no pairs to instruction 312. -/
theorem r0_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 336 + needA ≤ need)
    (hal : AlW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hloop : ∀ RP R M, L5P env L ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ RP R M, S312P env ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, hWW, hPt, hWt⟩, hTX, hNX⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hfit := fit_ts hCB hx2
  have hfa : (env.next M).toNat + (48 * (regs .x12).toNat + 7) ≤ env.heapEnd.toNat := by
    have := hTX.2
    have e : c6 (eqN regs m) (nT regs) = c5 (eqN regs m) (nT regs) + (48 * nT regs + 7) := rfl
    have e2 : nT regs = (regs .x12).toNat := rfl
    omega
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro hPt (And.intro hWt
    (And.intro hTX hNX))))))
  clear hB hF hWW hPt hWt hTX hNX hfit
  rv_introT hR
  rv_symT hp stop [482, 624] with [hL, hlim] using [hal]
  all_goals obtain ⟨hB, hF, hWW, hPt, hWt, hTX, hNX⟩ := hX.down
  all_goals
    have hL := hWW.1
    have h78 : M.getMem (top + 18446744073709551400#64) = regs .x13 := hF.2.2.2.1
    have h88 : M.getMem (top + 18446744073709551416#64) = regs .x14 := hF.2.2.2.2.1
    have h48 : M.getMem (top + 18446744073709551352#64) = regs .x11 := hF.2.2.2.2.2.1
    have hFR := fr_of hF hWW
    have h48L : 48 * (regs .x12).toNat < 2 ^ 63 := by
      rcases hC.tab with h | ⟨h, -⟩
      · rw [h]; decide
      · have := h.lt; unfold InWin at h; have := hW.heapEnd_le; omega
  · rw [hL] at hc
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := M) (c := 0#64) (RP := 8#64) hC hlim hB hFR hPt hWt
      ⟨.inl (by rw [hc]; rfl), by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hc.symm
    exact hok _ _ _ ⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, tx_hdr3 hC hB hlim (hTX.le (c5_le _ _)),
      RowsXP.zero, by unfold nT; rw [hc]; simp⟩
  · exact absurd hc_1 hc
  · rw [hL] at hc_1
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := M) (c := 0#64) (RP := 8#64) hC hlim hB hFR hPt hWt
      ⟨.inl (by rw [hc_1]; rfl), by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hc_1.symm
    exact hok _ _ _ ⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, tx_hdr3 hC hB hlim (hTX.le (c5_le _ _)),
      RowsXP.zero, by unfold nH; rw [← h88, hc]; simp⟩
  · rw [BitVec.le_def, hc_1] at hc_2
    exact absurd (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at hc_2 ⊢; omega)) hc
  · rw [hL, mul48 h48L]; omega
  · simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hL, mul48 h48L]; omega
  · exact absurd hc hc_1
  · alloc_rows
    to_loop
    · rw [hL]; rw [BitVec.lt_def, hL, h88] at hc_3; omega
    · rw [h78]; omega
    · rw [h48, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [BitVec.lt_def, hL, h88] at hc_3; omega
  · alloc_rows
    exact hok _ _ _ ⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, hT3, RowsXP.zero,
      by unfold nH; rw [← h88, hc]; simp⟩
  · alloc_rows
    to_loop
    · rw [h88]; rw [BitVec.le_def, hL, h88] at hc_3; omega
    · rw [h78]; omega
    · rw [h48, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have : (regs .x14).toNat ≠ 0 := fun h => hc (by rw [h88]; exact BitVec.eq_of_toNat_eq h)
      rw [BitVec.le_def, hL, h88] at hc_3; omega
  · exfalso
    rw [hc] at hret1_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hret1_16
    have := hW.next_ge
    omega

set_option rv_sym.heap true in
/-- **The height and the point's copy with no abort** (instructions 241 to 263). -/
theorem ra_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needC : Nat} (hnA : 336 + needA ≤ need) (hnC : 336 + needC ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hcp : CpW env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {k : Nat}
    (hok : ∀ Qp R M, S264P env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L5P env L ret top regs m P N W RP k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h22, h23, h25, h11, h18, hk, hB, hF, hPt, hWt, hRH, hRo, hD⟩, hTX, hNX, hRX⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain h0 | ⟨hHw, hHa⟩ := hC.log
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlH := hHw.lt
  have hkT : k < nT regs := lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hkH : k < (regs .x14).toNat := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hfa : (env.next M).toNat + (16 * eqN regs m + 7) ≤ env.heapEnd.toNat := by
    have h1 := fit_row hCB hx2 hkT
    have h2 := hTX.2
    have e : pR (eqN regs m) = 16 * eqN regs m + 7 + nsW := rfl
    omega
  have heq := eqN_lt hCB hx2
  have hX := PLift.up
    (And.intro hB (And.intro hF (And.intro hPt (And.intro hWt (And.intro hRH (And.intro hRo (And.intro hD
      (And.intro hTX (And.intro hNX hRX)))))))))
  clear hB hF hPt hWt hRH hRo hD hTX hNX hRX
  rv_introT hR
  rv_symT hp stop [528] through [520] with [hL, hlim] using [hal, hcp]
  · exfalso
    obtain ⟨hB, hF, -, -, -, -, -, -, hNX, -⟩ := hX.down
    have hN : M.getMem (top + 18446744073709551376#64) = N := hF.2.2.2.2.2.2.2.2.2.2.2.1
    have hh := hN_at (k := k) hC hCB hx2 hB (by omega) hkH h11
    rw [BitVec.lt_def, hN, hh] at hc
    have := hNX.1 k (by omega)
    omega
  · exfalso
    obtain ⟨hB, hF, -, -, -, -, -, -, hNX, -⟩ := hX.down
    have hN : M.getMem (top + 18446744073709551376#64) = N := hF.2.2.2.2.2.2.2.2.2.2.2.1
    rw [BitVec.le_def, hN] at hc_1
    have := hNX.2
    exact hc (ovf16_ok (by omega))
  all_goals
    obtain ⟨hB, hF, hPt, hWt, hRH, hRo, hD, hTX, hNX, hRX⟩ := hX.down
    have hP : M.getMem (top + 18446744073709551344#64) = P := hF.2.2.2.2.2.2.2.2.2.2.1
    have hN : M.getMem (top + 18446744073709551376#64) = N := hF.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hs, h16h⟩ := ovf16 hc_2
    have hhN : (M.getMem (R .x11)).toNat ≤ N.toNat := by rw [BitVec.le_def, hN] at hc_1; exact hc_1
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have hRo1 := hRo.1
    have hhk := hN_at (k := k) hC hCB hx2 hB (by omega) hkH h11
  · left; rw [hc_3]; rfl
  · have h0 : (M.getMem (R .x11)).toNat = 0 := by
      have := congrArg BitVec.toNat hc_3; rw [hs] at this; simp only [BitVec.toNat_ofNat] at this; omega
    exact absurd (BitVec.eq_of_toNat_eq h0) hc
  · obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551408#64) (v := 0#64) hC hB hlim (by tn) (by tn)
    have := hB.1.1.2.1
    have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
    have hk1 : ∀ b : Word, b.toNat < (env.next M).toNat →
        (M.setMem (top + 18446744073709551408#64) 0#64).getMem b = M.getMem b :=
      fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    refine hok 8#64 _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hk, ?_, ?_, b1, Saved.store hF (by decide),
      hPt.mono (by rw [n1]), hWt.mono (by rw [n1]), Saved.store hRH (by decide),
      hRo.keep (by rw [n1]) hk1,
      by rw [Transcript.getMem_setMem_off (by decide)]; exact hD, ?_, .inl ?_⟩,
      TX.slot hC hB hlim (by tn) (by tn) (hTX.le (Nat.le_add_right _ _)), hNX,
      hRX.keep hRo (by rw [n1]) hk1, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact h22
    · exact h23
    · exact h25
    · exact h11
    · exact h18
    · exact hhN
    · exact h16h
    · rw [MachineState.getMem_setMem_eq]; exact hc.symm
    · rw [hc]; rfl
    · refine ⟨hhk, .inl ?_, .inl (by rw [← hhk, hc]; rfl)⟩
      have := hW.next_ge
      have := hB.1.1.1
      have := hB.1.1.2.1
      rw [← hhk, hc, n1]
      simp only [BitVec.toNat_ofNat]
      omega
  · rw [hs]; omega
  · simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hs]
    have := hNX.2
    omega
  · exfalso
    rw [hc] at hret4_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hret4_16
    have := hW.next_ge
    omega
  · exact absurd (by rw [hc]; rfl) hc_3
  · rw [hP, hs]
    rcases hPt with h0 | ⟨h, -⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    · have := h.lt; omega
  · intro _ b h1 h2
    rw [hP, hs] at h2
    rw [hs] at h1
    unfold InRange at h1 h2
    rcases hPt with h0 | ⟨-, -, -, h⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    · omega
  · have := hB.1.1.2.1
    have := hret4_14.2.1
    have := hW.next_ge
    have := hW.heapEnd_le
    have hn0' := hB.1.1.1
    rw [hs] at hret4_18 ⊢
    rw [hP]
    rcases hPt with h0 | ⟨hPw, -, hP1, hP2⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    right
    refine ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  · have hnM := hB.1.1.2.1
    have hn0' := hB.1.1.1
    have := hW.next_ge
    rw [hs] at hret4_18
    have hn4 := hret4_14.1
    obtain ⟨hB4, -⟩ := base_callF hC hB hlim hret4_14 hret4_20 hret4_15 (fun _ h => h.elim)
      (fun a h _ => keep4_1 a h) hx2
    have hnx4 := hret4_14.2.1
    have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
    obtain ⟨b5, n5⟩ := base_slot (a := top + 18446744073709551408#64) (v := M.getMem (R .x11)) hC hB4 hlim
      (by tn) (by tn)
    have hQ : (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ (env.next m4).toNat := by omega
    obtain ⟨hB6, rd6⟩ := base_callF hC b5 hlim hret6_14 hret6_20 hret6_15 (fun a ha => by
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, DwordsOf, InRange] at ha
      rw [toNat_alignToDword, hs] at ha
      have := hret6_14.1
      rw [n5] at this
      exact .inr ⟨by omega, by omega⟩) keep6_1 hx2
    have nd : ∀ a : Word,
        (a.toNat < (r4 .x10).toNat ∨ (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ a.toNat) →
        ¬ CopyOut (updReg (Tactic.rf (r4 .x0) L.s10.hi (top + 18446744073709551280#64) (r4 .x3) (r4 .x4) (r4 .x5)
          (r4 .x6) (r4 .x7) (R .x11) RP (r4 .x10) (M.getMem (top + 18446744073709551344#64))
          (M.getMem (R .x11) <<< 4) (r4 .x13) (r4 .x14) (r4 .x15) (r4 .x16) (r4 .x17) (R .x18) (r4 .x10)
          (M.getMem (R .x11)) (M.getMem (R .x11) <<< 4) (R .x22) (R .x23) 9223372036854775800#64 (R .x25) (R .x26)
          (R .x27) (r4 .x28) (r4 .x29) (r4 .x30) (r4 .x31)) .x1 (L.base + 1056#64))
          (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))) a := fun a ha => by
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      unfold DwordsOf InRange
      rw [hs, toNat_alignToDword]
      omega
    have hst := hW.heapEnd_le
    have hlay := env.layout
    have r4k : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → m4.getMem a = M.getMem a :=
      fun a h1 _ => keep4_1 a (Tactic.le_of_toNat (by omega))
    have r6k : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
        m6.getMem a = (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))).getMem a :=
      fun a h1 _ => rd6 a h1 (nd a (.inr (by omega)))
    obtain ⟨F4, R4, D4⟩ := fk (by omega) r4k hF hRH hD
    obtain ⟨F6, R6, D6⟩ := fk (d := L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (by omega) r6k
      (Saved.store F4 (by decide)) (Saved.store R4 (by decide))
      (by rw [Transcript.getMem_setMem_off (by decide)]; exact D4)
    have hn6 := hret6_14.1
    rw [n5] at hn6
    have hk6 : ∀ b : Word, b.toNat < (env.next M).toNat → m6.getMem b = M.getMem b := fun b hb => by
      rw [keep6_2 b (.inl (by rw [n5]; omega)) (nd b (.inl (by omega))),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), keep4_2 b (.inl hb)]
    have hRo6 : RowsOk env m m6 RP (regs .x12) k := hRo.keep (by omega) hk6
    have hT6 : TX env top m (c6 (eqN regs m) (nT regs) + k * pR (eqN regs m) + (16 * eqN regs m + 7)) m6 := by
      have hT := hC.hT
      have hlt := hC.lts (by omega)
      refine hTX.keep ?_ ?_
      · rw [rd6 _ (by omega) (nd _ (.inr (by omega))), ground_set hC (by omega),
          keep4_1 _ (Tactic.le_of_toNat (by omega))]
      · have g := hret4_19
        simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at g
        rw [hs] at g
        have g6 := hret6_19
        have := hTX.2
        have := hNX.2
        omega
    have q1 : 0x10000000 ≤ (r4 .x10).toNat := by omega
    have q2 : (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ (env.next m6).toNat := by omega
    refine hok (r4 .x10) _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hk, ?_, ?_, hB6, F6,
      hPt.mono (by omega), hWt.mono (by omega), R6, hRo6, D6, ?_, .inr ⟨q1, hret4_17, ?_, q2⟩⟩, hT6, hNX,
      hRX.keep hRo (by omega) hk6, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact h22
    · exact h23
    · exact h25
    · exact h11
    · exact h18
    · exact hhN
    · exact h16h
    · rw [r6k _ (by omega) (by omega), MachineState.getMem_setMem_eq]
    · exact hRo1.imp id fun ⟨_, _, _, h⟩ => by omega
    · refine ⟨hhk, .inl (by rw [← hhk]; exact q2), .inr ⟨?_, by rw [← hhk]; exact q2⟩⟩
      have := hret4_16
      have := hB.1.1.1
      omega

set_option rv_sym.heap true in
/-- **The table's kind and its width's address with no abort** (instructions 264 to 270). -/
theorem rb1_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top)
    (hn : 336 ≤ need) {P N W RP Qp : Word} {k : Nat}
    (hok : ∀ R M, S270P env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S264P env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hS, hTX, hNX, hRX, h20⟩
  have hX := PLift.up (And.intro hS (And.intro hTX (And.intro hNX (And.intro hRX h20))))
  obtain ⟨hR, -, -, -, -, h18, hk, -, -, hB, -⟩ := hS
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hkT : k < (regs .x12).toNat := lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hkH : k < nH regs := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hop : (M.getMem (R .x18)).toNat = opN regs m k := opN_at hC hCB hx2 hB (by omega) hkT h18
  have hop6 := hCB.shape.op k hkH
  clear hB hTX hNX hRX h20
  obtain h0 | ⟨hTw, hTa⟩ := hC.tab
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlT := hTw.lt
  rv_introT hR
  rv_symT hp stop [540] with [hlim]
  · exfalso
    rw [BitVec.lt_def, hop] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  obtain ⟨hS, hTX, hNX, hRX, h20⟩ := hX.down
  have hD := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e, hk5⟩ := shl3 hc
  have hl : d_c48_a47cc263_words.length = 6 := rfl
  have hd := hW.data_ok _ (hdata _ (List.mem_singleton_self _) (M.getMem (R .x18)).toNat (by rw [hl]; omega))
  have hw := (hdata.words (List.mem_singleton_self _)).get hs0 (M.getMem (R .x18)).toNat (by rw [hl]; omega)
  refine hok _ _ ⟨⟨?_, ?_, ?_⟩, hTX, hNX, hRX, ?_, ?_⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, hS.2⟩
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.1
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.2
  · simp only [Tactic.rf]; rw [hD, e, hw, width_word _ (by omega), hop]
  · exact h20

end Rv64mc.Proof.Bus.TableSumcheckB.BF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.BF.ra_okP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.BF.ra_okP
