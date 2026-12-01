/-
  Rv64mc.Proof.Bus.BusBalB.PASc

  Part A of `verify_bus_balance`'s no-abort proof, from the batched GKR's return (instruction 100) to the claims'
  closure (instruction 164): `BusBalT.sc_ok` with `next_scalars` and `next_scalar` with no abort, and both
  `slice_index_fail` calls refuted: the point has the push layout's depth of elements (`GInvB`), at least
  `log_memory` and `log_bytecode` (`BusSideOk.framework`). To `SInvB`: `SInv`, `TXB` within `cSc`, `BLK`, the values'
  length (`x9`) `3`, the point's length word (`sp + 0xe8`) the depth word, `memory` of two elements.

  ## Main definitions

  * `SInvB`

  ## Main results

  * `lm_le_depth`, `lb_le_depth`, `sc_extra`, `sc_okB`
-/

import Rv64mc.Proof.Bus.BusBalB.PAGk

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {l : Model.LayoutRust}
  {bc : Model.BytecodeRust}

/-- At the claims' closure with no abort (instruction 164): `SInv`, `TXB` within `cSc`, `BLK`, the values' length
    (`x9`) `3`, `PtLenW`, `memory` (`sp + 0x1e0`) of two elements. -/
def SInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (l : Model.LayoutRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  SInv env ret top regs m R M ∧ TXB env regs m cSc M ∧ BLK env top l M ∧ (R .x9).toNat = 3 ∧ PtLenW top M ∧
    vecLen M (top + 18446744073709550944#64) = 2#64

/-- `log_memory` at most the push layout's depth. -/
theorem lm_le_depth (hok : Layout.LayoutOkB.LayoutOkI l) :
    l.logMemory ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth :=
  (Layout.LayoutOkModel.LayoutBounds.busLayoutOk hok.ok.bounds).push.framework _ (by simp)

/-- `log_bytecode` at most the push layout's depth. -/
theorem lb_le_depth (hok : Layout.LayoutOkB.LayoutOkI l) :
    l.logBytecode ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth :=
  (Layout.LayoutOkModel.LayoutBounds.busLayoutOk hok.ok.bounds).push.framework _ (by simp)

/-- **The point's length at least `log_memory`**, unless the GKR's result is `Err`. -/
theorem pt_ge {w : Word} (hBK : BLK env top l M) (hok : Layout.LayoutOkB.LayoutOkI l)
    (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hw : M.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709550800#64))
    (h : w = m.getMem (regs .x11 + 152#64) ∨ w = m.getMem (regs .x11 + 160#64)) :
    w.toNat ≤ (M.getMem (top + 18446744073709551192#64)).toNat := by
  rw [hw, depth_word hBK, BitVec.toNat_ofNat]
  have hd := depth_lt hok
  rcases h with rfl | rfl
  · have := hl.logMemory
    simp only [Layouts.Layout.log_memory] at this
    rw [this, BitVec.toNat_ofNat]
    have := lm_le_depth hok
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact this
  · have := hl.logBytecode
    simp only [Layouts.Layout.log_bytecode] at this
    rw [this, BitVec.toNat_ofNat]
    have := lb_le_depth hok
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact this

/-- The room for `next_scalars(2)`. -/
theorem fit_ns {a b c : Nat} (h1 : a ≤ b + cGk) (h2 : b + bbB ≤ c) : a + (71 + (48 * 2 + 151) * 2) ≤ c := by
  have g1 := c_valsA.2.2.1
  have g2 := c_vals.2.2.2
  omega

/-- `NEXT` after the scalars. -/
theorem next_sc {a0 a3 a4 a5 b : Nat} (h0 : a0 ≤ b + cGk) (h3 : a3 ≤ a0 + (71 + (48 * 2 + 151) * 2))
    (h4 : a4 ≤ a3) (h5 : a5 ≤ a4) : a5 ≤ b + cSc := by
  have e : cSc = cGk + 565 := rfl
  rw [e]
  generalize cGk = c at *
  omega

/-- **What `SInvB` adds at the claims' closure**, from the GKR's return through the stores and the three scalar
    calls. -/
theorem sc_extra (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    {m3 m4 m5 : MachineState} (hBK : BLK env top l M) (hTn : (env.next M).toNat ≤ (env.next m).toNat + cGk)
    (hg : M.getMem (top + 18446744073709551176#64) ≠ 18446744073709551615#64 → Ground M (regs .x12) false ∧
      M.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709550800#64) ∧
      (M.getMem (top + 18446744073709551232#64)).toNat = 3)
    (htag : ¬ M.getMem (top + 18446744073709551176#64) = 18446744073709551615#64)
    (hF3 : FKeep top (top + 18446744073709551176#64).toNat ((top + 18446744073709551176#64).toNat + 24) (St4 top M)
      m3) (hK3 : HK env (St4 top M) m3)
    (hN3 : (env.next m3).toNat ≤ (env.next (St4 top M)).toNat + (71 + (48 * 2 + 151) * 2))
    (hL3 : m3.getMem (top + 18446744073709551176#64) ≠ 18446744073709551615#64 →
      (m3.getMem (top + 18446744073709551192#64)).toNat = 2)
    (ht3 : ¬ m3.getMem (top + 18446744073709551176#64) = 18446744073709551615#64)
    (hF4 : FKeep top (top + 18446744073709551176#64).toNat ((top + 18446744073709551176#64).toNat + 24) (St3 top m3)
      m4) (hK4 : HK env (St3 top m3) m4) (hN4 : (env.next m4).toNat ≤ (env.next (St3 top m3)).toNat)
    (hF5 : FKeep top (top + 18446744073709551176#64).toNat ((top + 18446744073709551176#64).toNat + 24) (St2 top m4)
      m5) (hK5 : HK env (St2 top m4) m5) (hN5 : (env.next m5).toNat ≤ (env.next (St2 top m4)).toNat)
    (hG5 : Ground m5 (regs .x12) false) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hnx3 : (env.next m3).toNat ≤ env.heapEnd.toNat) (hnx4 : (env.next m4).toNat ≤ env.heapEnd.toNat) :
    TXB env regs m cSc m5 ∧ BLK env top l m5 ∧ (M.getMem (top + 18446744073709551232#64)).toNat = 3 ∧
      PtLenW top m5 ∧ vecLen m5 (top + 18446744073709550944#64) = 2#64 := by
  have e4 : env.next (St4 top M) = env.next M := by simp only [St4]; nxf
  have e3 : env.next (St3 top m3) = env.next m3 := by simp only [St3]; nxf
  have e2 : env.next (St2 top m4) = env.next m4 := by simp only [St2]; nxf
  rw [e4] at hN3
  rw [e3] at hN4
  rw [e2] at hN5
  have hG : (top + 18446744073709551176#64).toNat = top.toNat - 1152 + 712 := by tn
  rw [hG] at hF3 hF4 hF5
  have ha : ∀ c : Word, 18446744073709550464 ≤ c.toNat → env.stackLimit.toNat ≤ (top + c).toNat := by
    intro c hc; have := c.isLt; rw [BitVec.toNat_add]; omega
  have k4 : HK env M (St4 top M) := by
    simp only [St4]
    exact (((HK.refl.set hnx (ha _ (by decide))).set (by nxf; exact hnx) (ha _ (by decide))).set
      (by nxf; exact hnx) (ha _ (by decide))).set (by nxf; exact hnx) (ha _ (by decide))
  have k3 : HK env m3 (St3 top m3) := by
    simp only [St3]
    exact ((HK.refl.set hnx3 (ha _ (by decide))).set (by nxf; exact hnx3) (ha _ (by decide))).set
      (by nxf; exact hnx3) (ha _ (by decide))
  have k2 : HK env m4 (St2 top m4) := by
    simp only [St2]
    exact (HK.refl.set hnx4 (ha _ (by decide))).set (by nxf; exact hnx4) (ha _ (by decide))
  have hk : HK env M m5 := k4.trans (hK3.trans (k3.trans (hK4.trans (k2.trans hK5))))
  have kA : ∀ a b : Nat, top.toNat - 1152 + 216 ≤ a → b ≤ top.toNat - 1152 + 480 →
      FR a b (St4 top M) m5 := fun a b ha hb =>
    ((((((FR.refl.fk hF3 (by omega) (by omega) (.inl (by omega))).set (by tn)).set (by tn)).set (by tn)).fk hF4
      (by omega) (by omega) (.inl (by omega))).set (by tn) |>.set (by tn)).fk hF5 (by omega) (by omega)
      (.inl (by omega))
  have kM : ∀ a b : Nat, top.toNat - 1152 + 248 ≤ a → b ≤ top.toNat → FR a b M (St4 top M) := fun a b ha hb =>
    (((FR.refl.set (by tn)).set (by tn)).set (by tn)).set (by tn)
  have hg' := hg htag
  refine ⟨⟨hG5, next_sc hTn hN3 hN4 hN5⟩, hBK.keep hlim htop ((kM _ _ (by omega) (by omega)).trans
    (kA _ _ (by omega) (by omega))) hk, hg'.2.2, ?_, ?_⟩
  · unfold PtLenW
    rw [kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 456) (by omega) (by omega) _ (by tn) (by tn),
      kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 456) (by omega) (by omega) _ (by tn) (by tn)]
    simp (disch := decide) only [St4, MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
    exact hg'.2.1
  · have kB : FR (top.toNat - 1152 + 480) (top.toNat - 1152 + 504) (St3 top m3) m5 :=
      (((FR.refl.fk hF4 (by omega) (by omega) (.inl (by omega))).set (by tn)).set (by tn)).fk hF5 (by omega)
        (by omega) (.inl (by omega))
    rw [Runtime.VecHdrT.vecLen_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [kB _ (by tn) (by tn)]
    simp (disch := decide) only [St3, MachineState.getMem_setMem_eq]
    exact BitVec.eq_of_toNat_eq (by rw [hL3 ht3]; rfl)

/-- `NsPostB`'s `BaseM`. -/
theorem NsPostB.base {r r' : Reg → Word} {M' m' : MachineState} (h : NsPostB env ret top regs m r M' r' m') :
    BaseM env ret top regs m m' := by unfold NsPostB SlPost at h; exact h.1.1

/-- `NsPostB`'s ground state. -/
theorem NsPostB.ground {r r' : Reg → Word} {M' m' : MachineState} (h : NsPostB env ret top regs m r M' r' m') :
    m'.getMem (regs .x12) = 0#64 := by unfold NsPostB at h; exact h.2.2.2

/-- `NssPostB`'s `BaseM`. -/
theorem NssPostB.base {r r' : Reg → Word} {M' m' : MachineState} (h : NssPostB env ret top regs m r M' r' m') :
    BaseM env ret top regs m m' := by unfold NssPostB NssPost at h; exact h.1.1

/-- `NssPostB`'s ground state. -/
theorem NssPostB.ground {r r' : Reg → Word} {M' m' : MachineState} (h : NssPostB env ret top regs m r M' r' m') :
    m'.getMem (regs .x12) = 0#64 := by unfold NssPostB at h; exact h.2.2.2.1

set_option hygiene false in
/-- An error path of `sc_okB` to the error's continuation, `BaseM` from the last call's post. -/
local macro "xerr" : tactic => `(tactic| (
  refine herr _ (by unfold ErrPc; decide) _ _ ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · first
      | exact hX.down.1
      | exact NssPostB.base ‹_›
      | exact NsPostB.base hret4_16
      | exact NsPostB.base hret5_16
      | exact NsPostB.base hret7_16
      | exact NsPostB.base hret8_16
      | exact NsPostB.base hret9_16
      | exact NsPostB.base hret10_16
  all_goals first | (intro h; exact absurd h (by decide)) | (intro _; rfl)))

set_option hygiene false in
/-- A `next_scalar` or `next_scalars` call's sealed arguments, `BaseM` and the ground state through the frame
    stores before it. -/
local macro "slpre" : tactic => `(tactic| (
  first
    | (unfold NssPreB SlPre FSlot
       simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
       refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_⟩, ?_, ?_⟩
       · repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
         exact hX.down.1
       · show _ = 0#64
         repeat rw [tag_set hCX.down hlim (by decide)]
         exact (hXg (by assumption)).1
       · nxf
         show _ + (71 + (48 * 2 + 151) * 2) ≤ _
         exact fit_ns hXn hZ.down.1.fit)
    | (unfold NsPreB SlPre FSlot
       simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
       refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_⟩, ?_⟩
       · repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
         first
           | exact NssPostB.base ‹_›
           | exact NsPostB.base hret4_16
           | exact NsPostB.base hret9_16
       · show _ = 0#64
         repeat rw [tag_set hCX.down hlim (by decide)]
         first
           | exact NssPostB.ground ‹_›
           | exact NsPostB.ground hret4_16
           | exact NsPostB.ground hret9_16)))

set_option hygiene false in
/-- A `slice_index_fail` call refuted: the point has at least `log_memory` and `log_bytecode` elements. -/
local macro "refute" : tactic => `(tactic| (
  show False
  exact absurd (BitVec.lt_def.1 hc) (Nat.not_lt.2 (pt_ge hZ.down.2.1 hZ.down.2.2.2 hZ.down.2.2.1
    (hXg (by assumption)).2.1 (by first | exact .inl hY.down.1 | exact .inr hY.down.2.1)))))

set_option hygiene false in
/-- The claims' closure: `SInvB` from `sc_mem` and `sc_extra` over the three scalar calls' posts. -/
local macro "sfin" h3:ident h4:ident h5:ident f3:ident f4:ident f5:ident : tactic => `(tactic| (
  unfold NssPostB NssPost at $h3:ident
  unfold NsPostB SlPost at $h4:ident $h5:ident
  simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false]
    at $h3:ident $h4:ident $h5:ident
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at $h3:ident
  obtain ⟨⟨-, hF3, -, hO3⟩, hK3, hN3, -, hL3'⟩ := $h3:ident
  obtain ⟨⟨-, hF4, -⟩, hK4, hN4, -⟩ := $h4:ident
  obtain ⟨⟨hB5, hF5, -⟩, hK5, hN5, hG5⟩ := $h5:ident
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
  obtain ⟨hB0, hL3, hWv, hWl, hRes⟩ := hX.down
  have ex := sc_extra hlim hW.top_le hZ.down.2.1 hXn hXg (by assumption) hF3 hK3 hN3 hL3' (by assumption) hF4 hK4
    hN4 hF5 hK5 hN5 hG5 hB0.1.1.2.1 ($f3:ident).2.1 ($f4:ident).2.1
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, hB5,
    sc_mem hlim hW.top_le h16 hL3 hWv hWl hRes (by assumption) (by rw [← y1]; assumption)
      (by rw [← y2]; assumption) hF3 hO3 (by assumption) hF4 hF5 $f3:ident.1 $f4:ident.1 $f5:ident.1⟩,
    ex.1, ex.2.1, ex.2.2.1, ex.2.2.2.1, ex.2.2.2.2⟩))

set_option rv_sym.heap true in
/-- **From the GKR's return to the claims' closure with no abort**: `SInvB` or an error. -/
theorem sc_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needT : Nat} (hnS : 1152 + needS ≤ need) (hnT : 1152 + needT ≤ need)
    {needF : Nat} (hnF : 1152 + needF ≤ need)
    (hns : NsW env p L.nextScalar.idx needS) (hnss : NssW env p L.nextScalars.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hok : Layout.LayoutOkB.LayoutOkI l) (herr : ErrCont env p i Q ret top rest regs m)
    (hnext : ∀ R M, SInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hL3, hWv, hWl, hRes⟩, hXn, hBK,
    hXg⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hns' := ns_sealedB (ret := ret) hns hC hCB hlim hW.top_le
  have hnss' := nss_sealedB (ret := ret) hnss hC hCB hlim hW.top_le
  have hsf' : HoldsT env p L.sliceIndexFail.idx needF (fun _ _ => False) (fun _ _ _ _ => False) :=
    fun _ _ _ _ _ _ hp _ _ => hp.1.2.2.2.2.1.elim
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 18446744073709551615#64 := ⟨h2, h8, h22, h23, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT : InWin env (regs .x12) 360 := hB.2.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl hRes))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  have hZ := PLift.up (And.intro hCB (And.intro hBK (And.intro hl hok)))
  clear hB h2 h8 h22 h23 hC hL3 h24 h26 h27 h20 h21 h25 h9 hWv hWl hRes hCB hBK hl hok
  rv_introT hR
  rv_symT hp stop [306, 132, 298, 316, 328] with [hL, hlim, hwT, h19, h18] using [hns', hnss', hsf']
  all_goals first
    | xerr
    | slpre
    | refute
    | sfin hret3_16 hret4_16 hret5_16 hret3_14 hret4_14 hret5_14
    | sfin hret8_16 hret9_16 hret10_16 hret8_14 hret9_14 hret10_14

end Rv64mc.Proof.Bus.BusBalB.PA
