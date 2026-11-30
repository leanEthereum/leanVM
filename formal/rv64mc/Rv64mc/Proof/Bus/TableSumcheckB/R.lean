/-
  Rv64mc.Proof.Bus.TableSumcheckB.R

  `rows` in `table_sumcheck` with no abort, its set-up (instructions 203 to 240): `TableSumcheckT.r0_ok` with no
  `handle_error`. The size check of `48 tables.len()` bytes is refuted by the tables' window, `alloc` by
  `AllocPost` never null; `alloc(48 tables.len())` charges `48 nT + 7`, `c5` to `c6`. The rows' loop head carries
  `L5B`: `TX` within `c6 + j pR`, the point's length `NX`, the first `j` rows' values `RowsX`.

  ## Main definitions

  * `L5B`: the rows' loop head with no abort

  ## Main results

  * `fit_ts`, `TX.keep`, `TX.le`, `ground_set`, `TX.slot`, `tx_hdr3`, `c5_le`
  * `r0_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.Defs

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The rows' loop head with no abort** (instruction 241), `j` rows collected: `L5`, `TX` within `c6 + j pR`, the
    point's length `NX`, the first `j` rows' values `RowsX`. -/
def L5B (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L5 env L ret top regs m P N W RP j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m)) M ∧ NX regs m N.toNat ∧ RowsX env regs m M RP j

/-- The entry's fit in the budget's terms. -/
theorem fit_ts {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hCB : CtxB env top regs m)
    (hx2 : regs .x2 = top) :
    (env.next m).toNat + (c6 (eqN regs m) (nT regs) + nT regs * pR (eqN regs m) + nT regs * pT (nF regs)) ≤
      env.heapEnd.toNat := by
  have h := hCB.fit
  unfold ts cR at h
  unfold eqN
  rw [hx2]
  omega

/-- `TX` across a memory keeping the tag, `NEXT` within a larger bound. -/
theorem TX.keep {env : Env} {top : Word} {m M X : MachineState} {c c' : Nat} (h : TX env top m c M)
    (hg : X.getMem (tr m top) = M.getMem (tr m top))
    (hn : (env.next X).toNat ≤ (env.next m).toNat + c') : TX env top m c' X :=
  ⟨show X.getMem (tr m top) = 0#64 from hg.trans h.1, hn⟩

/-- `TX` within a larger bound. -/
theorem TX.le {env : Env} {top : Word} {m M : MachineState} {c c' : Nat} (h : TX env top m c M) (hc : c ≤ c') :
    TX env top m c' M :=
  ⟨h.1, by have := h.2; omega⟩

/-- The tag kept by a store below the stack top. -/
theorem ground_set {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {a v : Word}
    (hC : Ctx env top regs m) (ha : a.toNat < top.toNat) :
    (M.setMem a v).getMem (tr m top) = M.getMem (tr m top) := by
  have := hC.hT
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`TX` across a store into the frame** below the slots. -/
theorem TX.slot {env : Env} {ret top : Word} {regs : Reg → Word} {m X : MachineState} {a v : Word} {c : Nat}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m X) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hlo : top.toNat - 336 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat) (h : TX env top m c X) :
    TX env top m c (X.setMem a v) :=
  h.keep (ground_set hC (by omega)) (by rw [(base_slot hC hB hlim hlo hhi).2]; exact h.2)

/-- **`TX` across the rows' header's three stores** (`hdr3`). -/
theorem tx_hdr3 {env : Env} {ret top : Word} {regs : Reg → Word} {m X : MachineState} {a b d : Word} {c : Nat}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m X) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (h : TX env top m c X) :
    TX env top m c (((X.setMem (top + 18446744073709551488#64) a).setMem
      (top + 18446744073709551496#64) b).setMem (top + 18446744073709551504#64) d) := by
  obtain ⟨b1, -⟩ := base_slot (a := top + 18446744073709551488#64) (v := a) hC hB hlim (by tn) (by tn)
  obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551496#64) (v := b) hC b1 hlim (by tn) (by tn)
  exact TX.slot hC b2 hlim (by tn) (by tn) (TX.slot hC b1 hlim (by tn) (by tn) (TX.slot hC hB hlim (by tn) (by tn) h))

/-- `c5` within the rows' first bound. -/
theorem c5_le (e t : Nat) : c5 e t ≤ c6 e t + 0 * pR e := by
  simp only [c6, Nat.zero_mul, Nat.add_zero]; omega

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
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    all_goals try simp only [Tactic.rf]))

set_option rv_sym.heap true in
/-- **`Vec::with_capacity(tables.len())` and the zip's set-up with no abort** (instructions 203 to 240): to the
    rows' loop head with no rows, or with no pairs to instruction 312. -/
theorem r0_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 336 + needA ≤ need)
    (hal : AlW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hloop : ∀ RP R M, L5B env L ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ RP R M, S312B env ret top regs m P N W RP 0 R M →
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
      fun j hj => absurd hj (Nat.not_lt_zero _), by unfold nT; rw [hc]; simp⟩
  · exact absurd hc_1 hc
  · rw [hL] at hc_1
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := M) (c := 0#64) (RP := 8#64) hC hlim hB hFR hPt hWt
      ⟨.inl (by rw [hc_1]; rfl), by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hc_1.symm
    exact hok _ _ _ ⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, tx_hdr3 hC hB hlim (hTX.le (c5_le _ _)),
      fun j hj => absurd hj (Nat.not_lt_zero _), by unfold nH; rw [← h88, hc]; simp⟩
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
    exact hok _ _ _ ⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, hT3, fun j hj => absurd hj (Nat.not_lt_zero _),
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

end Rv64mc.Proof.Bus.TableSumcheckB
