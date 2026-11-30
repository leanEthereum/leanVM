/-
  Rv64mc.Proof.Layout.BuildLayoutB.Tables

  `build_layout` (function 45) with no abort from `tables`' call (label 179) to the outer loop's head (label 212,
  `OInB 0`) or, with no rows, past it (label 315, `MSB`): `BuildLayoutT.tb_ok` over `tables`' no-abort contract,
  with the heap's `NEXT` carried from the function's entry memory `m`. With `N0 = NEXT m`, `NEXT` at most
  `N0 + hB 6` at the call (the heights' block and its `reserve`), at most `N1 = N0 + (hB 6 + tB)` after it; the room
  `N0 + blBud 6` within the heap gives `tables`' `Fits` (`fits_tab`) and the outer loop's `N1 + outerB 6`
  (`room_outer`). The tables' `Flushes` the Model's at their return (`TablesFl`, the second half of
  `TablesT.PostF` without the padding) give `TMod`; the three empty vectors give `XS` at `N1` (`xs_init`).

  ## Main definitions

  * `TablesFl`, `NxB`

  ## Main results

  * `holdsT_post`, `fits_tab`, `room_outer`, `next_tab`, `xs_init`, `tb_okB`
-/

import Rv64mc.Proof.Layout.BuildLayoutInvB
import Rv64mc.Proof.Layout.BuildLayoutT.Tables
import Rv64mc.Proof.Layout.TablesB

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The tables' `Flushes` the Model's** at `tables`' return: the second half of `TablesT.PostF`. -/
def TablesFl (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  ∀ i, i < 6 → PairW.FlushesIn env m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (80 * i + 24))
    (Model.tablesRust.getD i default).flushes

/-- `NEXT` grown by at most `n`, sealed: a closed budget in an executor run's context stalls its `omega`. -/
@[irreducible] def NxB (env : Env) (n : Nat) (m m' : MachineState) : Prop :=
  (env.next m').toNat ≤ (env.next m).toNat + n

theorem NxB.get {n : Nat} {m m' : MachineState} (h : NxB env n m m') :
    (env.next m').toNat ≤ (env.next m).toNat + n := by
  unfold NxB at h; exact h

/-- A contract's postcondition weakened. -/
theorem holdsT_post {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre : (Reg → Word) → MachineState → Prop}
    {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    (h : HoldsT env p f need Pre Post Out) (hp : ∀ regs m r' m', Post regs m r' m' → Post' regs m r' m') :
    HoldsT env p f need Pre Post' Out := by
  intro Q ret top rest regs m hpre hstop hk
  exact h Q ret top rest regs m hpre hstop fun r' m' ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
    hk r' m' ⟨⟨ha, hf, hs, hp _ _ _ _ hq⟩, hc⟩

/-- **`tables`' `Fits`** from `NEXT ≤ N0 + hB 6` and the room for `blBud 6`. -/
theorem fits_tab {n N0 H : Nat} (hn : n ≤ N0 + hB 6) (hroom : N0 + blBud 6 ≤ H) : n + TablesBudB.tB ≤ H := by
  unfold blBud at hroom
  generalize hB 6 = a at *; generalize TablesBudB.tB = b at *; generalize outerB 6 = c at *
  generalize ckB = d at *; generalize stB = e at *; generalize plB = f at *
  omega

/-- **The outer loop's room**: `N1 + outerB 6` within the heap, `N1 = N0 + (hB 6 + tB)`. -/
theorem room_outer {N0 H : Nat} (hroom : N0 + blBud 6 ≤ H) : N0 + (hB 6 + TablesBudB.tB) + outerB 6 ≤ H := by
  unfold blBud at hroom
  generalize hB 6 = a at *; generalize TablesBudB.tB = b at *; generalize outerB 6 = c at *
  generalize ckB = d at *; generalize stB = e at *; generalize plB = f at *
  omega

theorem next_tab {n' n N0 : Nat} (h' : n' ≤ n + TablesBudB.tB) (hn : n ≤ N0 + hB 6) :
    n' ≤ N0 + (hB 6 + TablesBudB.tB) := by
  generalize hB 6 = a at *; generalize TablesBudB.tB = b at *; omega

/-- **`XS` at the outer loop's entry**: the three vectors empty, `NEXT` at most `N`. -/
theorem xs_init {top : Word} {N : Nat} {M : MachineState} (hn : (env.next M).toNat ≤ N)
    (p0 : M.getMem (hP top) = 0#64) (q0 : M.getMem (hQ top) = 0#64) (c0 : M.getMem (hC top) = 0#64)
    (p16 : M.getMem (top + 18446744073709551176#64) = 0#64) (q16 : M.getMem (top + 18446744073709551200#64) = 0#64)
    (c16 : M.getMem (top + 18446744073709551224#64) = 0#64) :
    XS env top (N + outerB 0) (capB 0) (capB 0) (capB 0) (pre pushL 0) (pre pullL 0) (pre countN 0) M := by
  have a8 : ∀ c d : Word, top + c + d = top + (c + d) := fun c d => BitVec.add_assoc _ _ _
  unfold XS
  simp only [vecCap_eq, vecLen_eq, a8, BitVec.reduceAdd, p0, q0, c0, p16, q16, c16, pre_zero,
    show outerB 0 = 0 from rfl, Nat.add_zero]
  exact ⟨hn, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

set_option rv_sym.heap true in
/-- **From `tables`' call** (pc 358) with no abort: `tables` under its `Fits`, then the outer loop's head (pc 424)
    with `OInB 0` or, with no rows, past the loop (pc 630) with `MSB`, at `N1 = N0 + (hB 6 + tB)`. -/
theorem tb_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 544 + needT ≤ need)
    (htab : HoldsT env p L.tables.idx needT (TablesB.PreB env)
      (fun regs m r' m' => (TablesBaseT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + TablesBudB.tB) ∧ TablesFl env regs m r' m') SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hroom : (env.next m).toNat + blBud 6 ≤ env.heapEnd.toNat)
    (h424 : ∀ R M, OInB env top ret regs m ((env.next m).toNat + (hB 6 + TablesBudB.tB)) 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MSB env top ret regs m ((env.next m).toNat + (hB 6 + TablesBudB.tB)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TS env top ret regs m R M → (env.next M).toNat ≤ (env.next m).toNat + hB 6 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨r2, r20, r8, -, hM, hF, hB, h18, h18c, hc63⟩ hN
  have htab' := holdsT_post htab (Post' := fun regs m r' m' => (TablesBaseT.PostT env regs m r' m' ∧
    NxB env TablesBudB.tB m m') ∧ TablesFl env regs m r' m') fun _ _ _ _ h => ⟨⟨h.1.1, by unfold NxB; exact h.1.2⟩,
      h.2⟩
  clear htab
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hM0 : Mem env ret top regs m ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem
      (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551400#64))) := by bmf; exact hM
  have hF0 : FV top regs ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem
      (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551400#64))) := by
    obtain ⟨f1, f2, f3⟩ := hF; exact ⟨by rdf; exact f1, by rdf; exact f2, by rdf; exact f3⟩
  have hc0 : ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem (top + 18446744073709551072#64)
      (M.getMem (top + 18446744073709551400#64))).getMem (top + 18446744073709551072#64) =
      M.getMem (top + 18446744073709551400#64) := by rdf
  have hfit : (env.next ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem
      (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551400#64)))).toNat + TablesBudB.tB ≤
      env.heapEnd.toNat := by nxf; exact fits_tab hN hroom
  have hn0 := hM.next_le
  have hHF : HF env regs (M.getMem (top + 18446744073709551400#64)) (R .x19) (R .x18) M := ⟨hB, h18, h18c, hc63⟩
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  clear hB hF
  replace hM := fun _ : True => hM
  replace hM0 := fun _ : True => hM0
  replace hF0 := fun _ : True => hF0
  replace hHF := fun _ : True => hHF
  replace hfit := fun _ : True => hfit
  replace hN := fun _ : True => hN
  replace hroom := fun _ : True => hroom
  rv_introT r2
  rv_symT hp stop [424, 630] with [hL, hnT] using [htab']
  · exact hfit trivial
  all_goals
    have e16 : MachineState.getMem m1 (top + 18446744073709551152#64) = 6#64 := by
      rw [← hret1_23, vecLen_eq, BitVec.add_assoc]; rfl
  all_goals try
    (exfalso; have := BitVec.lt_def.1 hc_1; rw [e16] at this
     have : (6#64 : Word).toNat = 6 := rfl
     omega)
  all_goals
    have hout : ∀ a, top.toNat - 544 ≤ a.toNat → ¬ InRange (top + 18446744073709551136#64) 24 a → _ := fun a h1 h2 =>
      keep1_1 a (Tactic.le_of_toNat (by omega)) (by unfold SretVecOut; rw [up1, Tactic.rf_get_x10]; exact h2)
    have ea : (top + 18446744073709551136#64).toNat = top.toNat - 480 := top_sub rfl (by omega)
    obtain ⟨hM1, -⟩ := (hM0 trivial).call_at (K := 104) (F := 544) Runtime.SavedT.slots_le (by omega) hlim hsp
      hret1_14 (fun a ha => by
        unfold SretVecOut InRange at ha; rw [up1, Tactic.rf_get_x10] at ha
        simp only [Layouts.Vec.byteSize] at ha; omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_28 hret1_15
    have fk : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551136 →
        MachineState.getMem m1 (top + c) = ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem
          (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551400#64))).getMem (top + c) :=
      fun c h1 h2 => by
        have := c.isLt
        have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
        exact hout _ (by omega) (by unfold InRange; omega)
    obtain ⟨f1, f2, f3⟩ := hF0 trivial
    have hF1 : FV top regs m1 := ⟨by rw [fk _ (by decide) (by decide)]; exact f1,
      by rw [fk _ (by decide) (by decide)]; exact f2, by rw [fk _ (by decide) (by decide)]; exact f3⟩
    have h01 : MachineState.getMem m1 (top + 18446744073709551072#64) = M.getMem (top + 18446744073709551400#64) := by
      rw [fk _ (by decide) (by decide)]; exact hc0
    have hnx1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; simp (disch := decide) only [next_slot hlim] at this; exact this
    have hnt : (env.next m1).toNat ≤ (env.next m).toNat + (hB 6 + TablesBudB.tB) := by
      have h := hret1_26.get
      simp (disch := decide) only [next_slot hlim] at h
      exact next_tab h (hN trivial)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hHF trivial
    have hH1 : HF env regs (M.getMem (top + 18446744073709551400#64)) (R .x19) (R .x18) m1 :=
      ⟨hb1.mono hnx1, hb2, hb3, hb4⟩
    have hbuf : 268435456 ≤ (vecPtr m1 (top + 18446744073709551136#64)).toNat ∧
        (vecPtr m1 (top + 18446744073709551136#64)).toNat + 480 ≤ (env.next m1).toNat ∧
        (vecPtr m1 (top + 18446744073709551136#64)).toNat % 8 = 0 := by
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hret1_22] at hret1_19
      rcases hret1_19 with h | ⟨g1, g2, g3⟩
      · exact absurd h (by decide)
      · unfold Env.Live at g2
        exact ⟨g1, by simpa using g2, g3⟩
    have hSF := sf_of (hl := R .x18) hlim htl h16 hM1 hF1 h01 hret1_22 hret1_23 hbuf hret1_25 hH1
    have hTM : TMod env m1 (vecPtr m1 (top + 18446744073709551136#64)) := hret1_27
    have hXS := xs_init (env := env) (top := top) (by nxf; exact hnt) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf)
      (by rdf) (M := (((((((((((m1.setMem (top + 18446744073709551160#64) 0#64).setMem
        (top + 18446744073709551168#64) 8#64).setMem (top + 18446744073709551176#64) 0#64).setMem
        (top + 18446744073709551184#64) 0#64).setMem (top + 18446744073709551192#64) 8#64).setMem
        (top + 18446744073709551200#64) 0#64).setMem (top + 18446744073709551208#64) 0#64).setMem
        (top + 18446744073709551216#64) 8#64).setMem (top + 18446744073709551224#64) 0#64).setMem
        (top + 18446744073709551088#64) (m1.getMem (top + 18446744073709551152#64))).setMem
        (top + 18446744073709551096#64) (R .x18)).setMem (top + 18446744073709551128#64)
        (m1.getMem (top + 18446744073709551144#64)))
    have hMS : (env.next m1).toNat ≤ (env.next m).toNat + (hB 6 + TablesBudB.tB) + outerB 6 :=
      Nat.le_trans hnt (Nat.le_add_right _ _)
  · exact h630 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19], hSF, hTM,
      by nxf; exact hMS⟩
  · refine h424 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27],
      by rw [Tactic.rf_get_x21], by rw [Tactic.rf_get_x19], by rw [Tactic.rf_get_x20, r20], ?_, hSF, ?_, hTM, hXS⟩
    · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
    · exact hn0.trans hnx1
  · exact h630 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19], hSF, hTM,
      by nxf; exact hMS⟩
  · have g2 := BitVec.le_def.1 hc_2
    have g0 : (R .x8).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [r8] at g2 g0
    refine h424 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27], ?_,
      by rw [Tactic.rf_get_x19], by rw [Tactic.rf_get_x20, r20], ?_, hSF, hn0.trans hnx1, hTM, hXS⟩
    · rw [Tactic.rf_get_x21]; apply BitVec.eq_of_toNat_eq; rw [r8]; omega
    · show 0 < (R .x18).toNat; omega

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.tb_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.tb_okB
