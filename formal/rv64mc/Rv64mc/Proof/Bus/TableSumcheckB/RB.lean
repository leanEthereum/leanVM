/-
  Rv64mc.Proof.Bus.TableSumcheckB.RB

  The second half of a pass of `rows`' loop in `table_sumcheck` with no abort (instructions 264 to 301):
  `TableSumcheckT.rb1_ok` with no `panic_bounds_check` (the table's opcode, read from below the entry's `NEXT`, is
  below `6` by `Shape`), and `TableSumcheckT.rb2_ok` with `next_scalars`' second contract (`NsW`). The width
  `TABLE_WIDTHS[opcode]` is read from the static table (`S270B`), at most `92`, so `next_scalars(width)` charges at
  most `nsW`; its vector holds exactly `width` elements (`LenEq`) in a buffer below `NEXT`, which the push copies
  into the new row (`RowsX.push`).

  ## Main definitions

  * `S270B`, `NsPreB`, `NsPostB`

  ## Main results

  * `width_word`, `wOf_le`, `ns_le`, `opN_at`, `vec_placed`, `RowsX.push`, `fits_ns`, `row_step`, `ns_sealB`
  * `rb1_okB`, `rb2_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.RA

namespace Rv64mc.Proof.Bus.TableSumcheckB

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

/-- `TABLE_WIDTHS` in the static table. -/
theorem width_word (k : Nat) (hk : k < 6) :
    (d_c48_a47cc263_words[k]'(by simp only [d_c48_a47cc263_words, List.length_cons, List.length_nil]; omega)).toNat =
      wOf k := by
  interval_cases k <;> rfl

/-- Every width is positive and at most `92`. -/
theorem wOf_le {k : Nat} (hk : k < 6) : 1 ≤ wOf k ∧ wOf k ≤ 92 := by
  interval_cases k <;> decide

/-- `next_scalars`' budget at a width at most `92`. -/
theorem ns_le {w : Nat} (hw : w ≤ 92) : 71 + (48 * w + 151) * w ≤ nsW := by
  have : (48 * w + 151) * w ≤ (48 * 92 + 151) * 92 := Nat.mul_le_mul (by omega) hw
  unfold nsW
  omega

/-- **A table's opcode read from the current memory**, below the entry's `NEXT`: the entry's. -/
theorem opN_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a : Word} {k : Nat}
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hk : k < (regs .x12).toNat)
    (ha : a.toNat = (regs .x11).toNat + 80 * k + 72) : (M.getMem a).toNat = opN regs m k := by
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  rcases hCB.shape.tabLow with h0 | hlow
  · simp only [nT] at h0; omega
  simp only [nT] at hlow
  have hlt := (env.next m).isLt
  have e : a = regs .x11 + BitVec.ofNat 64 (80 * k + 72) :=
    BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)]; omega)
  rw [e, keep_low hC hx2 hB hnx hlim (by rw [toNat_add_ofNat (by omega)]; omega)]

/-- A vector of `E`s with an element lies below `NEXT`. -/
theorem vec_placed {env : Env} {X : MachineState} {a : Word} (h : VecT env X a 16)
    (h1 : 1 ≤ (vecLen X a).toNat) : (vecPtr X a).toNat + 16 * (vecLen X a).toNat ≤ (env.next X).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.VecHdrT.vecCap_eq] at hl
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hb
  rcases hb with h0 | ⟨-, hlv, -⟩
  · omega
  · unfold Env.Live at hlv
    rw [Runtime.VecHdrT.vecPtr_eq]
    have : 16 * (vecLen X a).toNat ≤ (X.getMem a).toNat * 16 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 16 hl
    omega

/-- **A row pushed** (`push6` at row `k`): its values' length `w5` the width, its buffer `w4` below `NEXT`, give
    `RowsX` of `k + 1` rows. -/
theorem RowsX.push {env : Env} {regs : Reg → Word} {m X : MachineState} {RP L a w0 w1 w2 w3 w4 w5 : Word} {k : Nat}
    (h : RowsX env regs m X RP k) (hRo : RowsOk env m X RP L k) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hk : k < L.toNat) (ha : a.toNat = RP.toNat + 48 * k) (hlen : w5.toNat = wOf (opN regs m k))
    (hpl : w4.toNat + 16 * w5.toNat ≤ (env.next X).toNat) :
    RowsX env regs m (push6 X a w0 w1 w2 w3 w4 w5) RP (k + 1) := by
  obtain ⟨hR1, -, -, -⟩ := hRo
  rcases hR1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have hn := push6_next (X := X) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) (a := a)
    (by omega) (by omega) hnx
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · obtain ⟨h1, h2⟩ := h j hj
    have e0 : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
    have e : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
      rw [toNat_add_ofNat (by omega), e0]
    have eL : vecLen (push6 X a w0 w1 w2 w3 w4 w5) (RP + BitVec.ofNat 64 (48 * j) + 24#64) =
        vecLen X (RP + BitVec.ofNat 64 (48 * j) + 24#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
      exact push6_ne (by omega) (.inl (by rw [toNat_add_ofNat (by omega), e]; omega))
    have eP : vecPtr (push6 X a w0 w1 w2 w3 w4 w5) (RP + BitVec.ofNat 64 (48 * j) + 24#64) =
        vecPtr X (RP + BitVec.ofNat 64 (48 * j) + 24#64) := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
      exact push6_ne (by omega) (.inl (by rw [toNat_add_ofNat (by omega), e]; omega))
    rw [eL, eP]
    refine ⟨h1, ?_⟩
    unfold Placed at h2 ⊢
    rw [hn]; exact h2
  · subst hj
    have ea : a = RP + BitVec.ofNat 64 (48 * j) :=
      BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)])
    obtain ⟨-, -, -, -, g32, g40⟩ := push6_get (X := X) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4)
      (w5 := w5) (a := a) (by omega)
    have a32 : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
    have a40 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ea, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, a32, a40, g32, g40]
    refine ⟨hlen, ?_⟩
    unfold Placed
    rw [hn, ← hlen]
    exact .inl hpl

/-- `next_scalars`' budget at a width at most `92` fits where `nsW` does. -/
theorem fits_ns {nx w hE : Nat} (h : nx + nsW ≤ hE) (hw : w ≤ 92) : nx + (71 + (48 * w + 151) * w) ≤ hE := by
  have := ns_le hw
  omega

/-- A row's step charges at most `pR`: `alloc(16 h)` within `16 e + 7`, `next_scalars` within `nsW`. -/
theorem row_step {n1 nM nm c w e k : Nat} (h1 : n1 ≤ nM + (71 + (48 * w + 151) * w))
    (hM : nM ≤ nm + (c + k * pR e + (16 * e + 7))) (hw : w ≤ 92) : n1 ≤ nm + (c + (k + 1) * pR e) := by
  have := ns_le hw
  have e1 : (k + 1) * pR e = k * pR e + pR e := Nat.succ_mul _ _
  have e2 : pR e = 16 * e + 7 + nsW := rfl
  omega

/-- Instruction 270 with no abort: `S270`, `S264B`'s additions, and the width's word (at `x10`) the table's
    `TABLE_WIDTHS[opcode]`. -/
def S270B (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp : Word)
    (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S270 env L ret top regs m P N W RP Qp j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m) + (16 * eqN regs m + 7)) M ∧ NX regs m N.toNat ∧
    RowsX env regs m M RP j ∧ (M.getMem (R .x10)).toNat = wOf (opN regs m j)

set_option rv_sym.heap true in
/-- **The table's kind and its width's address with no abort** (instructions 264 to 270). -/
theorem rb1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top)
    (hn : 336 ≤ need) {P N W RP Qp : Word} {k : Nat}
    (hok : ∀ R M, S270B env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S264B env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hS, hTX, hNX, hRX⟩
  have hX := PLift.up (And.intro hS (And.intro hTX (And.intro hNX hRX)))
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
  clear hB hTX hNX hRX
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
  obtain ⟨hS, hTX, hNX, hRX⟩ := hX.down
  have hD := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e, hk5⟩ := shl3 hc
  have hl : d_c48_a47cc263_words.length = 6 := rfl
  have hd := hW.data_ok _ (hdata _ (List.mem_singleton_self _) (M.getMem (R .x18)).toNat (by rw [hl]; omega))
  have hw := (hdata.words (List.mem_singleton_self _)).get hs0 (M.getMem (R .x18)).toNat (by rw [hl]; omega)
  refine hok _ _ ⟨⟨?_, ?_, ?_⟩, hTX, hNX, hRX, ?_⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, hS.2⟩
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.1
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.2
  · simp only [Tactic.rf]; rw [hD, e, hw, width_word _ (by omega), hop]

/-- `next_scalars`' precondition with no abort, sealed. -/
@[irreducible] def NsPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Transcript.NextScalarsB.PreB env regs m

/-- `next_scalars`' postcondition with no abort, its length the count and its heap use, sealed. -/
@[irreducible] def NsPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Transcript.NextScalarsEB.PostE env regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget regs m

theorem ns_sealB {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : NsW env p j n) :
    HoldsT env p j n (NsPreB env) (NsPostB env) (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  unfold NsPreB NsPostB; exact h

-- One executor run over `next_scalars` and the push, carrying the rows' values and the budget besides `rb2_ok`'s.
set_option maxHeartbeats 430000 in
set_option rv_sym.heap true in
/-- **`next_scalars(width)` and the push with no abort** (instructions 270 to 301): to the loop's head with `k + 1`
    rows, past the last pair, or with `next_scalars`' `Err` to instruction 473. -/
theorem rb2_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 336 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP Qp : Word} {k : Nat}
    (hnext : ∀ R M, L5B env L ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hend : ∀ R M, S481B env ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S270B env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, h22, h23, h25, h8, h18, hk, hhN, h16h, hB, hF, hPt, hWt, hRH, hRo, hD, h80, hPQ⟩, hdw, hda⟩,
    hTX, hNX, hRX, hwd⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hns' := ns_sealB hns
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
      (And.intro hTX (And.intro hNX (And.intro hRX hwd)))))))))))
  clear hB hF hPt hWt hRH hRo hD hPQ hTX hNX hRX hwd
  rv_introT hR
  rv_symT hp stop [482, 962, 946] with [hL, hlim] using [hns']
  · exact hdw
  · obtain ⟨hB, -, -, -, -, -, -, -, hTX, -, -, hwd⟩ := hX.down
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
    obtain ⟨hB, hF, hPt, hWt, hRH, hRo, hD, hPQ, hTX, hNX, hRX, hwd⟩ := hX.down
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
    unfold NsPostB Transcript.NextScalarsEB.PostE Transcript.NextScalarsB.PostB Transcript.NextScalarsT.PostT
      Transcript.NextScalarsEB.LenEq Transcript.NextScalarsB.nsBudget at hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_16
    obtain ⟨⟨⟨⟨hT1, -, hP1, hV1⟩, hG1⟩, hLen1⟩, hnb1⟩ := hret1_16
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
    have hRX2 := RowsX.push (w0 := m1.getMem (top + 18446744073709551408#64)) (w1 := Qp) (w2 := R .x20)
      (w3 := m1.getMem (top + 18446744073709551424#64)) (w4 := m1.getMem (top + 18446744073709551432#64))
      (w5 := m1.getMem (top + 18446744073709551440#64)) hRX1 hRo1' hnx1 hLk ea hL1 (by rw [hL1]; exact hpl)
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

end Rv64mc.Proof.Bus.TableSumcheckB
