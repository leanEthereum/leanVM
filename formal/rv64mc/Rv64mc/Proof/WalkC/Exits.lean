/-
  Rv64mc.Proof.WalkC.Exits

  `walk`'s parts whose no-abort cuts are `WalkT`'s, for its combined contract: the three exits through drop glue and
  `S10` (`finish`). Their joins are track P8's (`X236W`, `X192W`, `X712W`, `I702W`) and the parts are P8's proofs
  (`WalkW.e236W`, `e192W`, `e712W`, `s10W`) restated over `PartC`: those runs reach no abort, so they never read
  `PartW`'s abort hypothesis, and `PartC`'s entry facts are unused beyond `PartW`'s.

  ## Main results

  * `e236C`, `e192C`, `e712C`, `s10C`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkW.Exits
import Rv64mc.Proof.WalkW.S10

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open LeanVM.Protocol.Compile Rv64mc.Proof.WalkT Rv64mc.Proof.WalkW
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The `Layout`'s drop** (labels 236 to 239): from `X236W`, the drop glue of `Layout` (70), then `X201W`. -/
theorem e236C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdl : Runtime.DropLayoutT.SpecT env p L.dropGlueLayout.idx needD) : E236C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC _ _ _ houts R M hI
  have g201 : Goes env p i Q ret top rest regs m 402 (X201W bc pi pf) := houts (402, X201C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hM⟩, lm, hLay⟩, hRet⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have hd := dropPre (s := top + 18446744073709550352#64) hLay (.inr ⟨by omega, by omega⟩) (by omega)
    ⟨.inr (by omega), by omega⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
  rv_introT hR'
  rv_symT hp stop [402] with [hL, hlim] using [hdl]
  rotate_right
  · obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
    exact g201 _ _ ⟨⟨rfl, hM1⟩, hRet.keep_above hC.hS hk1⟩
  exacts [d1.1, d1.2, d2, d4, d5, d6, d7, d8]

/-- **The bus forms' drop** (labels 192 to 196): from `X192W`, the drop glue of `Vec<Vec<Form>>` (69), then
    `X236W`. -/
theorem e192C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropSliceT.DropSliceSpecT env 24 p L.dropGlueVecVecForm.idx needD) : E192C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC _ _ _ houts R M hI
  have g236 : Goes env p i Q ret top rest regs m 472 (X236W bc pi pf) := houts (472, X236C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩, hRet⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [472] with [hL, hlim] using [hdv]
  rotate_right
  · obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
    refine g236 _ _ ⟨⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
      (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩, hRet.keep_above hC.hS hk1⟩
  exact hBf

/-- **The stack claims' drop** (labels 712 to 716): from `X712W`, the drop glue of `Vec<(StackWeight, E)>` (68),
    then `X192W`. -/
theorem e712C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropT.DropSpecT env p L.dropGlueVecTStackWeightEE.idx needD) : E712C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC _ _ _ houts R M hI
  have g192 : Goes env p i Q ret top rest regs m 384 (X192W bc pi pf) := houts (384, X192C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩, hRet⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [384] with [hL, hlim] using [hdv]
  obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
  have k78 := hk1 (top + 18446744073709550472#64) (by tn)
  have k80 := hk1 (top + 18446744073709550480#64) (by tn)
  refine g192 _ _ ⟨⟨⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
    (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩, ?_⟩, hRet.keep_above hC.hS hk1⟩
  rw [k78, k80]
  exact hBf.mono hret1_14.1

/-- The result's word at offset `c`. -/
private theorem inR {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

/-- A store at `t + d`, `d ≠ 0`, keeps the word at `t`. -/
private theorem getMem_setMem_add {M : MachineState} {t d v : Word} (h : (0#64) ≠ d) :
    (M.setMem (t + d) v).getMem t = M.getMem t :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 ((BitVec.add_zero t).trans he))

private theorem inR0 {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

set_option hygiene false in
/-- `X712` at a state after the stores into the result. -/
local macro "close712" : tactic => `(tactic| (
  refine g712 _ _ ⟨x712_of hlim ?_ rfl hLay1 hBf1 hnx1, ?_⟩
  · repeat (refine qs_store hlim hC0.hS ?_ (by rw [h8]; first | exact inR0 | exact inR (by decide) hRl))
    exact hQ1))

/-- **`S10C`**: `finish`, the error or the `Summary` stored, to `X712W`. -/
theorem s10C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF : Nat} (hnF : 1264 + needF ≤ need)
    (hfin : HoldsT env p L.finish.idx needF (FinPre env) (fun _ _ _ _ => True))
    (hfinF : Finish.spec env p L.finish.idx needF) : S10C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC _ _ _ houts R M hI
  have g712 : Goes env p i Q ret top rest regs m 1424 (X712W bc pi pf) := houts (1424, X712C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, h8, ⟨hM, hT, -, -⟩, ⟨⟨lm, hLay⟩, -⟩, hW3, h23⟩, s, tk, hRun, hTA⟩ := hI
  have hWhole : ((kAnn bc pi).run (t0 bc pi pf)).isSome = (Model.TM.finish.run tk).isSome :=
    hRun.trans (kFin_isSome s tk)
  clear hRun
  have hf := hfin.of_holds (hfinF tk)
  clear hfin hfinF
  have hBf := hW3.2.2.2.2
  clear hW3
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have etr : (top + 18446744073709550504#64).toNat = top.toNat - 1112 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e78 : (top + 18446744073709550472#64).toNat = top.toNat - 1144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e80 : (top + 18446744073709550480#64).toNat = top.toNat - 1136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have hC0 := hC
  have hRl : (regs .x10).toNat + 80 < 2 ^ 64 := by have := hC.wS.lt; simp at this; omega
  have hw8 : InWin env (R .x8) 80 := h8 ▸ hC.wS
  have ha8 : (R .x8).toNat % 8 = 0 := h8 ▸ hC.aS
  unfold InWin at hw8
  obtain ⟨-, hTw, -, hPa, hPw, -⟩ := hT
  replace hLay := fun (_ : True) => hLay
  replace hBf := fun (_ : True) => hBf
  replace hC := fun (_ : True) => hC
  replace hC0 := fun (_ : True) => hC0
  replace hTw := fun (_ : True) => hTw
  replace hPa := fun (_ : True) => hPa
  replace hPw := fun (_ : True) => hPw
  replace hTA := fun (_ : True) => hTA
  replace hWhole := fun (_ : True) => hWhole
  replace h23 := fun (_ : True) => h23
  rv_introT hR'
  rv_symT hp stop [1424] with [hL, hlim] using [hf]
  · exact hTw trivial
  · omega
  · exact hPw trivial
  · exact hPa trivial
  · exact hTA trivial
  all_goals
    obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_17 hret1_15
    have hLay1 := (hLay trivial).keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
      (fun b h1 h2 => hk1 b (by omega)) (by omega)
    have hBf1 : BufT env m1 (m1.getMem (top + 18446744073709550480#64))
        (m1.getMem (top + 18446744073709550472#64)) 24 := by
      rw [hk1 _ (by omega), hk1 _ (by omega)]; exact (hBf trivial).mono hret1_14.1
    have hQ1 : QS env ret top regs m m1 m1 := ⟨hM1, fun _ _ => rfl, rfl⟩
    have hC0 := hC0 trivial
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hret1_14.2.1
  · close712
    refine RetW.of_ok ((hWhole trivial).trans (hret1_16.1 (hc.trans (h23 trivial)))) ?_
    unfold Spec.Walk.ResultOkAt
    rw [← h8]
    simp (disch := decide) only [Layouts.ResultSummary.tagOffset, BitVec.add_zero, getMem_setMem_add,
      MachineState.getMem_setMem_eq]
    decide
  · close712
    have hno : (Model.TM.finish.run tk).isSome = false := by
      cases hfs : (Model.TM.finish.run tk).isSome
      · rfl
      · exact absurd ((hret1_16.2 hfs).trans (h23 trivial).symm) hc
    refine RetW.of_err ((hWhole trivial).trans hno) ?_
    rw [← h8]
    simp only [Layouts.ResultSummary.tagOffset, BitVec.add_zero, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.e236C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.e236C

/-- info: 'Rv64mc.Proof.WalkC.e192C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.e192C

/-- info: 'Rv64mc.Proof.WalkC.e712C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.e712C

/-- info: 'Rv64mc.Proof.WalkC.s10C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s10C
