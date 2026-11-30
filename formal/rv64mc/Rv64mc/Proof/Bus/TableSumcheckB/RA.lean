/-
  Rv64mc.Proof.Bus.TableSumcheckB.RA

  The first half of a pass of `rows`' loop in `table_sumcheck` with no abort (instructions 241 to 263):
  `TableSumcheckT.ra_ok` with no `slice_index_fail` and no `handle_error`. The height `h` is at most the point's
  length `N` (`NX`, the heights read from below the entry's `NEXT`), so the slice check passes; `16 h` passes the size
  check by `h ≤ N ≤ eqN` and the budget; `alloc(16 h)` charges at most `16 eqN + 7` and is never null; `memcpy`
  writes only the fresh copy. `S264B` carries `TX` within `c6 + j pR + (16 eqN + 7)`.

  ## Main definitions

  * `S264B`

  ## Main results

  * `hN_at`, `eqN_lt`, `fit_row`, `ovf16_ok`, `RowsX.keep`
  * `ra_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.R

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- Instruction 264 with no abort, at the pair `j`: `S264`, `TX` within `c6 + j pR + (16 eqN + 7)`, the point's
    length `NX`, the first `j` rows' values `RowsX`. -/
def S264B (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp : Word)
    (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S264 env L ret top regs m P N W RP Qp j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m) + (16 * eqN regs m + 7)) M ∧ NX regs m N.toNat ∧
    RowsX env regs m M RP j

/-- **A height read from the current memory**, below the entry's `NEXT`: the entry's. -/
theorem hN_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a : Word} {k : Nat}
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hk : k < (regs .x14).toNat)
    (ha : a.toNat = (regs .x13).toNat + 8 * k) : (M.getMem a).toNat = hN regs m k := by
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  rcases hCB.shape.hLow with h0 | hlow
  · simp only [nH] at h0; omega
  simp only [nH] at hlow
  have hlt := (env.next m).isLt
  have e : a = regs .x13 + BitVec.ofNat 64 (8 * k) :=
    BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)])
  rw [e, keep_low hC hx2 hB hnx hlim (by rw [toNat_add_ofNat (by omega)]; omega)]

/-- The equality point's length is small: the budget fits below `2^64`. -/
theorem eqN_lt {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hCB : CtxB env top regs m)
    (hx2 : regs .x2 = top) : eqN regs m < 2 ^ 58 := by
  have h := fit_ts hCB hx2
  have hlt := env.heapEnd.isLt
  obtain ⟨-, -, -, -, -, h6, -, -⟩ := ts_vals (eqN regs m) (nT regs) (nF regs)
  rw [h6] at h
  omega

/-- **The room for one more row**, `j + 1` of at most `nT` collected. -/
theorem fit_row {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} {j : Nat}
    (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) (hj : j < nT regs) :
    (env.next m).toNat + c6 (eqN regs m) (nT regs) + j * pR (eqN regs m) + pR (eqN regs m) ≤ env.heapEnd.toNat :=
  fit_le (by have := fit_ts hCB hx2; omega) hj

/-- The size check of `16 x` bytes passes for a small `x`. -/
theorem ovf16_ok {x : Word} (hx : x.toNat < 2 ^ 58) :
    BinOp.ult.eval 0#64 (x >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 4) = 0#64 := by
  have h1 : BitVec.ult 0#64 (x >>> 60) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  have h2 : BitVec.ult 9223372036854775800#64 (x <<< 4) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp [BinOp.eval, h1, h2]

/-- **`RowsX` kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem RowsX.keep {env : Env} {regs : Reg → Word} {m M X : MachineState} {RP L : Word} {n : Nat}
    (h : RowsX env regs m M RP n) (hRo : RowsOk env m M RP L n) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : RowsX env regs m X RP n := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  obtain ⟨hR1, -, hnL, -⟩ := hRo
  rcases hR1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have e0 : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have e : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by omega), e0]
  have eL : vecLen X (RP + BitVec.ofNat 64 (48 * j) + 24#64) = vecLen M (RP + BitVec.ofNat 64 (48 * j) + 24#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega), e]; omega)
  have eP : vecPtr X (RP + BitVec.ofNat 64 (48 * j) + 24#64) = vecPtr M (RP + BitVec.ofNat 64 (48 * j) + 24#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega), e]; omega)
  rw [eL, eP]
  exact ⟨h1, Or.imp (fun h => Nat.le_trans h hn) id h2⟩

set_option rv_sym.heap true in
/-- **The height and the point's copy with no abort** (instructions 241 to 263). -/
theorem ra_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needC : Nat} (hnA : 336 + needA ≤ need) (hnC : 336 + needC ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hcp : CpW env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {k : Nat}
    (hok : ∀ Qp R M, S264B env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L5B env L ret top regs m P N W RP k R M →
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
      hRX.keep hRo (by rw [n1]) hk1⟩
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
      hRX.keep hRo (by omega) hk6⟩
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

end Rv64mc.Proof.Bus.TableSumcheckB
