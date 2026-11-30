/-
  Rv64mc.Proof.Bus.BusBalB.PACl1

  Part A of `verify_bus_balance`'s no-abort proof, from the claims' closure (instruction 164) to the third claim
  (instruction 182): `BusBalT.cl1_ok` with `try_map` and `From` with no abort (`PAWrC`). From here on the claims'
  buffer is written in place, so the bus layouts' placements are kept below a watermark `W` (the heap's `NEXT` before
  the claims, `BLKW`), and what part A carries besides the total proof's invariants is `XC`: `TXB`, `BLKW`, the
  values' length word `3`, `PtLenW`, `memory`'s length `2`; `XC.keep` keeps it across a step keeping the frame's
  words it reads (`FX`) and the heap below `W`.

  ## Main definitions

  * `PlLiveN`, `BLOneW`, `BLKW`, `HKW`, `FX`, `XC`, `C1InvB`

  ## Main results

  * `BLK.toW`, `BLKW.keep`, `XC.keep`, `cl1_okB`
-/

import Rv64mc.Proof.Bus.BusBalB.PASc
import Rv64mc.Proof.Bus.BusBalB.PAWrC

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open LeanVM.Protocol.Verifier (BusBlock)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {l : Model.LayoutRust}
  {bc : Model.BytecodeRust}

/-! ## The bus layouts below a watermark -/

/-- A placements' block below `W`, unless empty. -/
def PlLiveN (W : Nat) (Q : Word) (n : Nat) : Prop := n = 0 ∨ Q.toNat + 16 * n ≤ W

/-- One bus layout at `S`, its placements' blocks below `W`. -/
def BLOneW (W : Nat) (M : MachineState) (S : Word) (fw : List Nat) (bs : List BusBlock) : Prop :=
  BLOne M S fw bs ∧ PlLiveN W (vecPtr M S) (Model.busLayoutRust fw bs).framework.length ∧
    PlLiveN W (vecPtr M (S + 24#64)) (Model.busLayoutRust fw bs).tables.length

/-- **The three bus layouts, their placements below `W`.** -/
def BLKW (W : Nat) (top : Word) (l : Model.LayoutRust) (M : MachineState) : Prop :=
  BLOneW W M (top + 18446744073709550752#64) [0, l.logMemory, l.logBytecode] l.push ∧
    BLOneW W M (top + 18446744073709550808#64) [0, l.logMemory, l.logBytecode] l.pull ∧
    BLOneW W M (top + 18446744073709550864#64) [] l.count

/-- **Every word below `W` kept.** -/
def HKW (W : Nat) (M X : MachineState) : Prop := ∀ a : Word, a.toNat < W → X.getMem a = M.getMem a

theorem BLK.toW (h : BLK env top l M) : BLKW (env.next M).toNat top l M := h

theorem HK.toW {W : Nat} (h : HK env M X) (hW : W ≤ (env.next M).toNat) : HKW W M X :=
  fun a ha => h.2 a (by omega)

theorem BLKW.blm {W : Nat} (h : BLKW W top l M) : BLM top l M := ⟨h.1.1, h.2.1.1, h.2.2.1⟩

/-- Placements read through `HKW`. -/
theorem plW_keepW {W : Nat} {Q : Word} {ps : List Model.PlacementRust} (h : BusLayoutW.PlW M Q ps)
    (hL : PlLiveN W Q ps.length) (hk : HKW W M X) : BusLayoutW.PlW X Q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h1 := h.1
  rcases hL with hL | hL
  · omega
  have e0 : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (Q + BitVec.ofNat 64 (16 * j + 8)).toNat = Q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  rw [hk _ (by rw [e0]; omega), hk _ (by rw [e8]; omega)]
  exact h.2 j hj

theorem BLOneW.keep {W : Nat} {S : Word} {fw : List Nat} {bs : List BusBlock} (h : BLOneW W M S fw bs)
    (hS : S.toNat + 56 < 2 ^ 64)
    (hh : ∀ b : Word, S.toNat ≤ b.toNat → b.toNat < S.toNat + 56 → X.getMem b = M.getMem b)
    (hk : HKW W M X) : BLOneW W X S fw bs := by
  obtain ⟨⟨p1, p2, p3⟩, l1, l2⟩ := h
  have e8 : vecPtr X S = vecPtr M S := hh _ (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega)]; omega)
    (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega)]; omega)
  have e32 : vecPtr X (S + 24#64) = vecPtr M (S + 24#64) := by
    unfold vecPtr
    simp only [Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have e48 : X.getMem (S + 48#64) = M.getMem (S + 48#64) :=
    hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  exact ⟨⟨by rw [e8]; exact plW_keepW p1 l1 hk, by rw [e32]; exact plW_keepW p2 l2 hk, by rw [e48]; exact p3⟩,
    by rw [e8]; exact l1, by rw [e32]; exact l2⟩

theorem BLKW.keep {W : Nat} (h : BLKW W top l M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hh : FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 456) M X)
    (hk : HKW W M X) : BLKW W top l X :=
  ⟨h.1.keep (by tn) (fun b h1 h2 => hh b (by revert h1; tn) (by revert h2; tn)) hk,
    h.2.1.keep (by tn) (fun b h1 h2 => hh b (by revert h1; tn) (by revert h2; tn)) hk,
    h.2.2.keep (by tn) (fun b h1 h2 => hh b (by revert h1; tn) (by revert h2; tn)) hk⟩

/-! ## What part A carries from the claims on -/

/-- **The frame's words `XC` reads kept**: the values' length (`sp + 0xa0`), the point's length (`sp + 0xe8`), the
    bus layouts and the depth (`sp + 0x120` to `sp + 0x1c8`), `memory`'s header (`sp + 0x1e0`). -/
def FX (top : Word) (M X : MachineState) : Prop :=
  FR (top.toNat - 1152 + 160) (top.toNat - 1152 + 168) M X ∧
    FR (top.toNat - 1152 + 232) (top.toNat - 1152 + 240) M X ∧
    FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 456) M X ∧
    FR (top.toNat - 1152 + 480) (top.toNat - 1152 + 504) M X

/-- **What part A carries from the claims on**: `TXB` within `c`, the bus layouts below `W`, `W` at most `NEXT`, the
    values' length `3`, `PtLenW`, `memory` of two elements. -/
def XC (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (l : Model.LayoutRust) (W c : Nat)
    (M : MachineState) : Prop :=
  TXB env regs m c M ∧ BLKW W top l M ∧ W ≤ (env.next M).toNat ∧ ValLenW top M ∧ PtLenW top M ∧
    vecLen M (top + 18446744073709550944#64) = 2#64

/-- `FX` across a store outside its ranges. -/
theorem FX.set {c v : Word} (h : FX top M X)
    (hd : (c.toNat + 8 ≤ top.toNat - 1152 + 160) ∨ (top.toNat - 1152 + 168 ≤ c.toNat ∧ c.toNat + 8 ≤
      top.toNat - 1152 + 232) ∨ (top.toNat - 1152 + 240 ≤ c.toNat ∧ c.toNat + 8 ≤ top.toNat - 1152 + 288) ∨
      (top.toNat - 1152 + 456 ≤ c.toNat ∧ c.toNat + 8 ≤ top.toNat - 1152 + 480) ∨
      top.toNat - 1152 + 504 ≤ c.toNat) : FX top M (X.setMem c v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.set ?_, h2.set ?_, h3.set ?_, h4.set ?_⟩ <;> omega

theorem FX.trans {Y : MachineState} (h1 : FX top M X) (h2 : FX top X Y) : FX top M Y :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem FX.of_fr {a b : Nat} (h : FR a b M X) (ha : a ≤ top.toNat - 1152 + 160) (hb : top.toNat - 1152 + 504 ≤ b) :
    FX top M X :=
  ⟨fun x h1 h2 => h x (by omega) (by omega), fun x h1 h2 => h x (by omega) (by omega),
    fun x h1 h2 => h x (by omega) (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩

/-- **`XC` kept** across a step keeping `FX`, the heap below `NEXT` and the tag, `NEXT` within `c'`. -/
theorem XC.keep {W c c' : Nat} (h : XC env top regs m l W c M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hF : FX top M X) (hk : HK env M X)
    (hn : (env.next X).toNat ≤ (env.next m).toNat + c') (hg : X.getMem (regs .x12) = M.getMem (regs .x12)) :
    XC env top regs m l W c' X := by
  obtain ⟨⟨hG, -⟩, hB, hW, hV, hP, hL⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := hF
  have hl := env.layout
  refine ⟨⟨by show _ = _; rw [hg]; exact hG, hn⟩, hB.keep hlim htop f3 (hk.toW hW), by have := hk.1; omega,
    ?_, ?_, ?_⟩
  · unfold ValLenW at hV ⊢; rw [f1 _ (by tn) (by tn)]; exact hV
  · unfold PtLenW at hP ⊢; rw [f2 _ (by tn) (by tn), f3 _ (by tn) (by tn)]; exact hP
  · rw [Runtime.VecHdrT.vecLen_eq] at hL ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hL ⊢
    rw [f4 _ (by tn) (by tn)]; exact hL

/-- At the third claim with no abort (instruction 182): `C1Inv`, and for some watermark `W`, `XC` within `cC1` and
    the claims' buffer at or above `W`. -/
def C1InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (l : Model.LayoutRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  C1Inv env ret top regs m R M ∧ ∃ W, XC env top regs m l W cC1 M ∧
    W ≤ (vecPtr M (top + 18446744073709550968#64)).toNat

/-- `log_memory` at most `30`, its word read. -/
theorem lm_30 (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc) (hok : Layout.LayoutOkB.LayoutOkI l) :
    (m.getMem (regs .x11 + 152#64)).toNat ≤ 30 := by
  have h := hl.logMemory
  simp only [Layouts.Layout.log_memory] at h
  rw [h, BitVec.toNat_ofNat]
  have := hok.ok.bounds.logMemory
  rw [Nat.mod_eq_of_lt (by omega)]; exact this

/-- The room for `try_map`. -/
theorem fit_tm {a b c x : Nat} (h1 : a ≤ b + cSc) (hx : x ≤ 30) (h2 : b + bbB ≤ c) :
    a + 2 * (16 * x + 7) ≤ c := by
  have g1 := c_valsA.2.2.2.1
  have g2 := c_vals.2.2.2
  omega

/-- The room for `From`. -/
theorem fit_fr {a0 a b c x : Nat} (h0 : a0 ≤ b + cSc) (h1 : a ≤ a0 + 2 * (16 * x + 7)) (hx : x ≤ 30)
    (h2 : b + bbB ≤ c) : a + 103 ≤ c := by
  have g1 := c_valsA.2.2.2.1
  have g2 := c_vals.2.2.2
  omega

/-- `NEXT` after `From`. -/
theorem next_c1 {a0 a1 a2 b x : Nat} (h0 : a0 ≤ b + cSc) (h1 : a1 ≤ a0 + 2 * (16 * x + 7)) (hx : x ≤ 30)
    (h2 : a2 ≤ a1 + 103) : a2 ≤ b + cC1 := by
  have e : cC1 = cSc + 974 + 103 := rfl
  rw [e]
  generalize cSc = c at *
  omega

set_option rv_sym.heap true in
/-- **From the claims' closure to the third claim with no abort**: `try_map`, `From`, `C1InvB`. -/
theorem cl1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT needF : Nat} (hnT : 1152 + needT ≤ need) (hnF : 1152 + needF ≤ need)
    (htm : TmW env p L.tryMapNeverShortCircuitCH2be087e3.idx needT) (hfr : FrW env p L.«from».idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hok : Layout.LayoutOkB.LayoutOkI l)
    (hnext : ∀ R M, C1InvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe⟩, hTX,
    hBK, hx9, hPL, hML⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htm' := tm_sealedB (ret := ret) htm hC hlim hW.top_le
  have hfr' := fr_sealedB (ret := ret) hfr hC hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 := ⟨h2, h8, h22, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa hMe))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  have hZ := PLift.up (And.intro hTX (And.intro hBK (And.intro hx9 (And.intro hPL (And.intro hML
    (And.intro hCB (And.intro hl hok)))))))
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hTX hBK hx9 hPL hML hCB hl hok
  rv_introT hR
  rv_symT hp stop [364] with [hL, hlim] using [htm', hfr']
  · unfold TmPreB TmPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      Transcript.getMem_setMem_off]
    obtain ⟨hB, -, -, -, ⟨⟨hb, hl', -⟩, h19', -⟩, -, hMe⟩ := hX.down
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_,
      ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [hY.down.1]
      exact (Runtime.DropSliceT.BufT.of_le hb (by omega)).mono (by nxf; exact Nat.le_refl _)
    · exact (((((((FR.refl (a := top.toNat - 1152 + 480) (b := top.toNat - 1152 + 504)).set (by tn)).set
        (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn) |>.vecT hMe
        (by nxf; exact Nat.le_refl _) (by tn) (by tn)
    · repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
      exact hB
    · have := hZ.down.2.2.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq] at this
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
      rw [this]; decide
    · nxf
      unfold TryMapB.tmBudget
      simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off]
      rw [hY.down.1]
      exact fit_tm hZ.down.1.2 (lm_30 hZ.down.2.2.2.2.2.2.1 hZ.down.2.2.2.2.2.2.2) hZ.down.2.2.2.2.2.1.fit
  · have hN1 : (env.next m1).toNat ≤ (env.next M).toNat + 2 * (16 * (m.getMem (regs .x11 + 152#64)).toNat + 7) := by
      have h := hret1_16
      unfold TmPostB at h
      have h := h.2.2.1
      unfold TryMapB.tmBudget at h
      simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false] at h
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off, next_slot hlim] at h
      rw [hY.down.1] at h
      exact h
    unfold TmPostB TmPost at hret1_16
    unfold FrPreB FrPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      hret1_16.1.1⟩, fit_fr hZ.down.1.2 hN1 (lm_30 hZ.down.2.2.2.2.2.2.1 hZ.down.2.2.2.2.2.2.2)
        hZ.down.2.2.2.2.2.1.fit⟩
  · have hN1 : (env.next m1).toNat ≤ (env.next M).toNat + 2 * (16 * (m.getMem (regs .x11 + 152#64)).toNat + 7) := by
      have h := hret1_16
      unfold TmPostB at h
      have h := h.2.2.1
      unfold TryMapB.tmBudget at h
      simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false] at h
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off, next_slot hlim] at h
      rw [hY.down.1] at h
      exact h
    unfold TmPostB TmPost at hret1_16
    unfold FrPostB FrPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨⟨-, hF1, -, hT0, hT1⟩, hK1, -, hg1⟩ := hret1_16
    obtain ⟨⟨hB2, hF2, -, hV2, hl2, hfr2, hby⟩, hK2, hN2, hg2⟩ := hret2_16
    obtain ⟨hB0, hL3, hWv, hWl, ⟨hpv, h19', h18'⟩, ⟨c, hva⟩, hMe⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have ns : (env.next M).toNat ≤ (env.next m1).toNat := by
      have e : env.next (((((((M.setMem (top + 18446744073709550648#64) (R .x12)).setMem
          (top + 18446744073709550656#64) (R .x11)).setMem (top + 18446744073709550624#64) (R .x9)).setMem
          (top + 18446744073709551440#64) (top + 18446744073709551511#64)).setMem (top + 18446744073709551448#64)
          (M.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551456#64) (R .x19)).setMem
          (top + 18446744073709551464#64) (top + 18446744073709550944#64)) = env.next M := by nxf
      rw [e] at n1; exact n1
    have nM : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have kA : ∀ a b : Nat, top.toNat - 1152 + 216 ≤ a → b ≤ top.toNat - 1152 + 504 → FR a b M m2 :=
      fun a b ha hb => ((((((((FR.refl.set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set
        (by tn)).set (by tn)).fk hF1 (by omega) (by omega) (.inl (by tn))).fk hF2 (by omega) (by omega)
        (.inl (by tn))
    have kV : m2.getMem (top + 18446744073709550624#64) = R .x9 := by
      rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
    have rd : ∀ c : Word, top.toNat - 1152 + 216 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 1152 + 248 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => kA _ _ (Nat.le_refl _) (by omega) _ h1 h2
    have p0 := rd 18446744073709550680#64 (by tn) (by tn)
    have p1 := rd 18446744073709550704#64 (by tn) (by tn)
    have p2 := rd 18446744073709550696#64 (by tn) (by tn)
    have p3 := rd 18446744073709550688#64 (by tn) (by tn)
    have hb2 := Layout.FormReprT.vecT_buf hV2
    rw [hl2] at hb2
    obtain ⟨hq1, hq2, hq3⟩ := hb2.1.resolve_left (by decide)
    unfold Env.Live at hq2
    have hnx2 := hret2_14.2.1
    have hnM := hB0.1.1.2.1
    have hkS : HK env M ((((((((M.setMem (top + 18446744073709550648#64) (R .x12)).setMem
          (top + 18446744073709550656#64) (R .x11)).setMem (top + 18446744073709550624#64) (R .x9)).setMem
          (top + 18446744073709551440#64) (top + 18446744073709551511#64)).setMem (top + 18446744073709551448#64)
          (M.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551456#64) (R .x19)).setMem
          (top + 18446744073709551464#64) (top + 18446744073709550944#64))) := by
      repeat (refine HK.set ?_ (by first | (nxf; exact hnM) | exact hnM) (by tn))
      exact HK.refl
    have hk : HK env M m2 := hkS.trans (hK1.trans hK2)
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, p1.symm, hB2,
      bl3_keep hL3 (kA _ _ (by omega) (by omega)) nM hlim,
      (kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).vecT hWv nM (by tn) (by tn),
      by rw [(kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).len
        (Layout.FormReprT.vecT_lt hWv) (by tn) (by tn)]; exact hWl,
      ⟨by rw [p0, p1, p2]; exact hpv.mono nM, by rw [p2]; exact h19', by rw [p2]; exact h18'⟩,
      ⟨c, by rw [p3, kV]; exact hva.mono nM⟩,
      (kA (top.toNat - 1152 + 480) (top.toNat - 1152 + 504) (by omega) (by omega)).vecT hMe nM (by tn) (by tn),
      ⟨hV2, fun j hj => ?_⟩, hl2, by have := hfr2.1; omega⟩, (env.next M).toNat,
      ⟨⟨?_, next_c1 hZ.down.1.2 hN1 (lm_30 hZ.down.2.2.2.2.2.2.1 hZ.down.2.2.2.2.2.2.2) hN2⟩,
        hZ.down.2.1.toW.keep hlim hW.top_le (kA _ _ (by omega) (by omega)) (hk.toW (Nat.le_refl _)), nM, ?_, ?_,
        ?_⟩, by have := hfr2.1; omega⟩
    · have e2 : (2#64).toNat = 2 := rfl
      rw [hl2, e2] at hj
      rw [e2] at hq2
      have hT : VecT env m1 (top + 18446744073709551176#64 + BitVec.ofNat 64 (48 * j)) 16 := by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · simpa using hT0
        · exact hT1
      have hlay := env.layout
      have hhe := env.heapEnd.isLt
      have e48 : (vecPtr m2 (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat =
          (vecPtr m2 (top + 18446744073709550968#64)).toNat + 48 * j := toNat_add_ofNat (by omega)
      exact copy_vecT hby hq3 (slot_al h16 (by decide)) (by omega) (by omega) (by omega) (by tn) hT
        (.inl ⟨by omega, by omega⟩) n2
    · show _ = 0#64
      rw [hg2, hg1]
      repeat rw [tag_set hCX.down hlim (by decide)]
      exact hZ.down.1.1
    · unfold ValLenW
      exact BitVec.eq_of_toNat_eq (by rw [kV, hZ.down.2.2.1]; rfl)
    · have hP := hZ.down.2.2.2.1
      unfold PtLenW at hP ⊢
      rw [kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 504) (by omega) (by omega) _ (by tn) (by tn),
        kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 504) (by omega) (by omega) _ (by tn) (by tn)]
      exact hP
    · have hM := hZ.down.2.2.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq] at hM ⊢
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM ⊢
      rw [kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 504) (by omega) (by omega) _ (by tn) (by tn)]
      exact hM

end Rv64mc.Proof.Bus.BusBalB.PA
