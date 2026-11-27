/-
  Rv64mc.Proof.Layout.BuildLayoutT.Tables

  `build_layout` (function 45) from `tables`' call (label 179) to the outer loop's head (label 212, `OI 0`) or, with
  no rows, past it (label 315, `MS`): the heights' capacity saved at `sp`, `tables()` into `sp + 0x40`, the empty
  `push`, `pull` and `count` at `sp + 0x58`, `0x70`, `0x88`, the tables' length and pointer and the heights' length
  saved, the loop's bound `min(6, heights, rows) = min(rows, 6)`. The tables are frozen at `tables`' return; the loop's
  head gets `OIn 0` (`NEXT` at the entry at most `NEXT` there).

  ## Main results

  * `sf_of`, `tb_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterA

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`SF` after the stores of labels 185 to 204**, from the memory at `tables`' return. -/
theorem sf_of {ret top : Word} {regs : Reg → Word} {m M1 : MachineState} {hc hp hl : Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hM1 : Mem env ret top regs m M1) (hF1 : FV top regs M1) (h0 : M1.getMem (top + 18446744073709551072#64) = hc)
    (hcap : vecCap M1 (top + 18446744073709551136#64) = 6#64)
    (hlen : vecLen M1 (top + 18446744073709551136#64) = 6#64)
    (hbuf : 268435456 ≤ (vecPtr M1 (top + 18446744073709551136#64)).toNat ∧
      (vecPtr M1 (top + 18446744073709551136#64)).toNat + 480 ≤ (env.next M1).toNat ∧
      (vecPtr M1 (top + 18446744073709551136#64)).toNat % 8 = 0)
    (hT : TabsT env M1 (vecPtr M1 (top + 18446744073709551136#64))) (hH : HF env regs hc hp hl M1) :
    SF env top ret regs m M1 (vecPtr M1 (top + 18446744073709551136#64)) hc hp hl
      ((((((((((((M1.setMem (top + 18446744073709551160#64) 0#64).setMem (top + 18446744073709551168#64)
        8#64).setMem (top + 18446744073709551176#64) 0#64).setMem (top + 18446744073709551184#64) 0#64).setMem
        (top + 18446744073709551192#64) 8#64).setMem (top + 18446744073709551200#64) 0#64).setMem
        (top + 18446744073709551208#64) 0#64).setMem (top + 18446744073709551216#64) 8#64).setMem
        (top + 18446744073709551224#64) 0#64).setMem (top + 18446744073709551088#64)
        (M1.getMem (top + 18446744073709551152#64))).setMem (top + 18446744073709551096#64) hl).setMem
        (top + 18446744073709551128#64) (M1.getMem (top + 18446744073709551144#64))) := by
  have hnx := hM1.1.2.1
  have hlay := env.layout
  have ep : vecPtr M1 (top + 18446744073709551136#64) = M1.getMem (top + 18446744073709551144#64) := by
    rw [vecPtr_eq, BitVec.add_assoc]; rfl
  have e0 : M1.getMem (top + 18446744073709551136#64) = 6#64 := by rw [← vecCap_eq]; exact hcap
  have e16 : M1.getMem (top + 18446744073709551152#64) = 6#64 := by
    rw [← hlen, vecLen_eq, BitVec.add_assoc]; rfl
  have hn : ∀ {X : MachineState}, env.next X = env.next M1 → (env.next M1).toNat ≤ (env.next X).toNat :=
    fun h => by rw [h]
  obtain ⟨f1, f2, f3⟩ := hF1
  obtain ⟨hB, h1, h2, h3⟩ := hH
  refine ⟨by bmf; exact hM1, ⟨by rdf; exact f1, by rdf; exact f2, by rdf; exact f3⟩,
    ⟨by rdf; exact h0, by rdf; exact e16, by rdf, by rdf; exact ep.symm, by rdf; exact e0, by rdf; exact ep.symm,
      by rdf; exact e16⟩, ⟨hB.mono (hn (by nxf)), h1, h2, h3⟩,
    ⟨hT, .inl ⟨hbuf.1, by omega⟩, hbuf.2.2, hbuf.2.1, hn (by nxf), ?_⟩,
    V3.init hlim htop h16 (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf)⟩
  repeat (refine Kb.slot ?_ hlim (by omega) (by decide))
  exact Kb.refl _ _

set_option rv_sym.heap true in
/-- **From `tables`' call** (pc 358) to the outer loop's head (pc 424) or, with no rows, past the loop (pc 630). -/
theorem tb_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 544 + needT ≤ need) (htab : TablesBaseT.SpecT env p L.tables.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h424 : ∀ R M, OIn env top ret regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨r2, r20, r8, -, hM, hF, hB, h18, h18c, hc63⟩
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
  rv_introT r2
  rv_symT hp stop [424, 630] with [hL, hnT] using [htab]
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
      (fun a ha ho => keep1_1 a ha ho) hret1_26 hret1_15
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
  · exact h630 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19], hSF⟩
  · refine h424 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27],
      by rw [Tactic.rf_get_x21], by rw [Tactic.rf_get_x19], by rw [Tactic.rf_get_x20, r20], ?_, hSF, ?_⟩
    · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
    · exact hn0.trans hnx1
  · exact h630 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19], hSF⟩
  · have g2 := BitVec.le_def.1 hc_2
    have g0 : (R .x8).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [r8] at g2 g0
    refine h424 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27], ?_,
      by rw [Tactic.rf_get_x19], by rw [Tactic.rf_get_x20, r20], ?_, hSF, hn0.trans hnx1⟩
    · rw [Tactic.rf_get_x21]; apply BitVec.eq_of_toNat_eq; rw [r8]; omega
    · show 0 < (R .x18).toNat; omega

end Rv64mc.Proof.Layout.BuildLayoutT
