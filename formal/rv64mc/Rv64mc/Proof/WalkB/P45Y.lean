/-
  Rv64mc.Proof.WalkB.P45Y

  `walk`'s part `P45Y` (pc 146 to `I85Y` at pc 170, or pc 402) with no abort: `P45.lean`'s run of `p45B` again, its
  return's Model layout (`build_layout`'s value, `some l`) also `BusColsOk` (`buildLayoutRust_busCols`, six rows).

  ## Main definitions

  * `CallPost45Y`

  ## Main results

  * `post45Y`, `sealed45Y`, `p45Y`
-/

import Rv64mc.Proof.WalkB.P45
import Rv64mc.Proof.WalkB.DefsY

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.WalkT (Inv Goes Ctx BaseM BcT sp tr I73 I85 X201 CallPre45 CallPost45 fw)
open Rv64mc.Proof.Layout.LayoutOkB (BusColsOk)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- `CallPost45B` with the slot's Model layout `BusColsOk`. -/
@[irreducible] def CallPost45Y (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  CallPost45 env ret top regs m r M r' M' ∧ TB env top m k45 M' ∧
    Field.ESumBlocksB.PosW env M' top (vecPtr M' (regs .x11)) 0 (vecLen M' (regs .x11)).toNat
      (min (M'.getMem (regs .x11 + 24#64)).toNat (2 ^ 14)) ∧
    (M'.getMem (slot top) ≠ 18446744073709551615#64 →
      (∃ bc, Spec.Walk.BytecodeAt env M' (regs .x11) bc) ∧ LayM env M' (slot top) BusColsOk)

/-- **After `build_layout`**: `post45B`, the Model layout also `BusColsOk` (`buildLayoutRust_busCols`). -/
theorem post45Y {ret top : Word} {regs R r r' : Reg → Word} {m M X : MachineState} {bc : Model.BytecodeRust}
    {rows : List Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (hI : I73B env ret top regs m R M) (e10 : r .x10 = slot top) (e11 : r .x11 = R .x19) (e14 : r .x14 = 6#64)
    (hlen : rows.length = 6) (hf : env.Frame (sp top) (fun b => InRange (slot top) 192 b) M X)
    (hc : X.code = M.code) (hst : env.Static X)
    (hL : (Layout.BuildLayoutT.PostT env r M r' X ∧
      (env.next X).toNat ≤ (env.next M).toNat + Layout.BuildLayoutBudB.blBudget r M) ∧
      Spec.Layout.BuildLayout.Post env bc rows r M r' X) :
    CallPost45Y env ret top regs m r M r' X := by
  obtain ⟨⟨⟨-, -, hB, hP⟩, h19, -, hb, -⟩, ⟨hg, hsp, hnk⟩, ⟨-, hpos⟩, -⟩ := hI
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have nS : ∀ b : Word, InRange (slot top) 192 b → top.toNat - 560 ≤ b.toNat ∧ b.toNat < top.toNat - 368 :=
    fun b h => by unfold InRange at h; rw [fw (k := 560) (by omega) rfl] at h; omega
  have kb : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b := fun b hb =>
    hf.getMem_below_next hnx hb fun h => by have := nS b h; omega
  have ka : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ InRange (slot top) 192 b → X.getMem b = M.getMem b :=
    fun b h1 h2 => hf.getMem_above (by omega) (by omega) h2
  have kt : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b := fun b h =>
    ka b (by omega) fun h' => by have := nS b h'; omega
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  have e6 : (r .x14).toNat = 6 := by rw [e14]; rfl
  have hnX : (env.next X).toNat ≤ (env.next M).toNat + Layout.BuildLayoutBudB.blBud 6 := by
    have h := hL.1.2
    unfold Layout.BuildLayoutBudB.blBudget at h
    rw [e6] at h
    exact h
  have hk := WalkT.post45_keep hlim hC hB hP hb hf hc hst
  obtain ⟨⟨hLT, -⟩, hpost⟩ := hL
  unfold Layout.BuildLayoutT.PostT at hLT
  rw [e10, e11, h19] at hLT
  unfold Spec.Layout.BuildLayout.Post at hpost
  rw [e10] at hpost
  unfold CallPost45Y CallPost45
  refine ⟨⟨hk.1, hk.2.1, hk.2.2, fun hne => ⟨r .x12, ?_⟩⟩, ⟨?_, ?_, nx45 hnX hnk cP45_ok⟩,
    posB_keepF hb hpos hf.1 kb kt, fun hne => ?_⟩
  · have h := hLT hne; rw [e14] at h; exact h
  · show X.getMem (tr top) = 0#64
    rw [ka _ (by omega) fun h => by have := nS _ h; omega]
    exact hg
  · refine Transcript.TranscriptOkB.StreamPlaced.frame hsp hB.2.2.1 hf hnx (by omega) (fun h => ?_) ?_
    · have := nS _ h
      rw [toNat_add_ofNat (by omega), etr] at this
      omega
    · intro k hk h
      have := nS _ h
      rw [hB.2.2.2, toNat_add_ofNat (by rcases hk with rfl | rfl <;> omega)] at this
      rcases hpO.1 with h1 | h1 <;> rcases hk with rfl | rfl <;> omega
  · cases hm : Model.buildLayoutRust bc.len (r .x12) rows with
    | none =>
      rw [hm] at hpost
      exact absurd (by simpa [Spec.Layout.BuildLayout.ResultLayoutAt, Spec.Layout.BuildLayout.errNiche] using hpost)
        hne
    | some l =>
      rw [hm] at hpost
      have e144 : X.getMem (slot top + BitVec.ofNat 64 Layouts.Layout.bytecode) = regs .x11 :=
        (hLT hne).2.2.2.2.2.2.1
      have hbc := hpost.bus.bytecode
      rw [e144] at hbc
      exact ⟨⟨bc, hbc⟩, l, bc, hpost, Layout.LayoutOkB.buildLayoutRust_okI hm hlen,
        Bus.BusBalB.PC.buildLayoutRust_rowsOk hm hlen, Layout.LayoutOkB.buildLayoutRust_busCols hm hlen⟩

/-- **`build_layout`'s two contracts at the one call**, from `I73B`'s memory `M1`: `CallPre45` to `CallPost45Y`. -/
theorem sealed45Y {p : Lprog (Op Reg) Reg} {j need45 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h45 : BlW env p j need45) (h45f : BlF env p j need45)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hI : I73B env ret top regs m R M1) :
    HoldsT env p j need45 (CallPre45 top (R .x19) (R .x9) M1) (CallPost45Y env ret top regs m)
      Layout.BuildLayoutT.OutT := by
  obtain ⟨bc, hbc⟩ := hI.2.2.1.1
  refine Isa.TContract.mono (blBoth h45 h45f bc (rows45 M1 (R .x9)))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, e13, e14, eM⟩ := hcp
    subst eM
    exact pre45B hlim htop hal hCB hI hbc e2 e10 e11 e13 e14
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, -, e14, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, hL⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hfr, hst, ?_⟩, hc⟩
    have hf : env.Frame (sp top) (fun b => InRange (slot top) 192 b) M1 M'' := by
      unfold Layout.BuildLayoutT.OutT at hfr; rw [e10] at hfr; exact hfr
    exact post45Y hlim hC hI e10 e11 e14 rows45_len hf hc hst hL

/-- The result's word at offset `c`. -/
private theorem inRY {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

private theorem inR0Y {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

/-- **`P45Y`**: `build_layout` with no abort, then `Ok` to `I85Y` or the error stored into the result to `X201`. -/
theorem p45Y (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need45 : Nat} (hn : 1264 + need45 ≤ need) (h45 : BlW env p L.buildLayout.idx need45)
    (h45f : BlF env p L.buildLayout.idx need45) : P45Y env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g85 : Goes env p i Q ret top rest regs m 170 I85Y := houts (170, I85Y) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 X201 := houts (402, X201) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hs := sealed45Y h45 h45f hlim htop hal hC hCB hI
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -, h22, -, -, -, h18a, h18b⟩, -, -, -⟩ := hI
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  have hRl : (regs .x10).toNat + 80 < 2 ^ 64 := by have := hC.wS.lt; simp at this; omega
  have hw8 : InWin env (R .x8) 80 := h8 ▸ hC.wS
  have ha8 : (R .x8).toNat % 8 = 0 := h8 ▸ hC.aS
  unfold InWin at hw8
  have hC0 := fun (_ : True) => hC
  replace h18a := fun (_ : True) => h18a
  replace h18b := fun (_ : True) => h18b
  clear hR houts hB hC hCB
  rv_introT hR'
  rv_symT hp stop [170, 402] with [hL, hlim] using [hs]
  · unfold CallPre45; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold CallPost45Y CallPost45 at hret1_16
    obtain ⟨⟨hB1, -, -, -⟩, -⟩ := hret1_16
    have hS := (hC0 trivial).hS
    have hQ1 : WalkT.QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    refine g201 _ _ ⟨rfl, ?_⟩
    refine (?_ : WalkT.QS env ret top regs m m1 _).1
    repeat (refine WalkT.qs_store hlim hS ?_ (by rw [h8]; first | exact inR0Y | exact inRY (by decide) hRl))
    exact hQ1
  · unfold CallPost45Y CallPost45 at hret1_16
    obtain ⟨⟨hB1, hP1, hb1, hLay⟩, hTB, hPos, hOk⟩ := hret1_16
    obtain ⟨hbc, hLM⟩ := hOk hc
    exact g85 _ _ ⟨⟨⟨rfl, h8, hB1, hP1⟩, h22, hb1, h18a trivial, h18b trivial, rfl, rfl, rfl, hc, hLay hc⟩,
      hTB, ⟨hbc, hPos⟩, hLM⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.p45Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.p45Y
