/-
  Rv64mc.Proof.WalkW.P45

  `walk`'s functional part `P45` (template labels 73 to 84 and 216 to 219): `WalkT.p45` re-run through
  `build_layout`'s functional total contract (`BuildLayoutF.SpecFA`) at the bytecode and the announced rows of
  `F73`. Its precondition beyond the total one: the bytecode `BytecodeAt` in the call's memory (`bytecodeAt_I73`,
  from `PreAl` and `Mem`'s frame, the bytecode apart from the result), the slot `sp + 0x2c0` in `walk`'s frame and
  apart from the bytecode, the six rows `WordsAt` and allocated. Its postcondition `ResultLayoutAt` of
  `Model.buildLayoutRust bc.len lm rows`: `none` (or the niche) fails `kBuild`'s `ofOption` and the result's `Err` is
  stored (`X201W`), `some layout` gives `I85W` with the rest `kLay` from the same transcript, kept across the call
  (`TranscriptAt.frameO`).

  ## Main definitions

  * `CallPre45W`, `CallPost45W`

  ## Main results

  * `bytecodeAt_I73`, `sealed45W`, `p45W`
-/

import Rv64mc.Proof.WalkW.Defs
import Rv64mc.Proof.WalkT.P45
import Rv64mc.Proof.Layout.BuildLayoutF.Total
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay
import Rv64mc.Proof.Transcript.TranscriptFrameW

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt ResultLayoutAt)
open Rv64mc.Spec.Walk.Execution (PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **The entry's bytecode in a later memory of `walk`**: `Mem`'s frame keeps the heap below the entry's `NEXT` and,
    at or above `top`, all but the result, which `PreAl` keeps apart from the bytecode. -/
theorem bytecodeAt_I73 {ret top : Word} {regs : Reg → Word} {m M : MachineState} {bc : Model.BytecodeRust}
    {pi : List (BitVec 8)} {pf : Proof} (hM : Mem env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (h2 : regs .x2 = top) (hPA : PreAl env bc pi pf regs m) :
    Spec.Walk.BytecodeAt env M (regs .x11) bc := by
  obtain ⟨⟨-, -, hOB, hBC, -, -, -, -, hAp, -, -⟩, -⟩ := hPA
  rw [h2] at hOB
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := hM.1.1.trans hM.1.2.1
  have hlay := env.layout
  have hS := hC.hS
  have hw := hC.wS
  unfold InWin at hw
  unfold Apart at hAp
  unfold Env.Owned at hOB
  simp only [Layouts.Bytecode.byteSize, Layouts.ResultSummary.byteSize] at hOB hAp hw
  refine Layout.BuildLayoutF.bytecodeAt_keep hBC hC.bc.2.1 hOB.2 hM.1.1 fun x hx => ?_
  rcases hx with hx | hx
  · exact hM.1.getMem_below_next hnx hx fun ho => by unfold Out InRange at ho; omega
  · rcases hOB.1 with h | h
    · exact hM.1.getMem_below_next hnx (by omega) fun ho => by unfold Out InRange at ho; omega
    · exact hM.1.getMem_above hlim (by omega) fun ho => by
        unfold Out InRange at ho; simp only [Layouts.ResultSummary.byteSize] at ho; omega

/-- `CallPre45` and `log_memory` `lm` in `a2`, sealed. -/
@[irreducible] def CallPre45W (top b q lm : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  CallPre45 top b q M1 r M' ∧ r .x12 = lm

/-- `CallPost45`, the Model's layout at the slot and the transcript at `tr top` kept, sealed. -/
@[irreducible] def CallPost45W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (lm : Word) (rows : List (BitVec 64)) (tk : Model.TState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  CallPost45 env ret top regs m r M r' M' ∧
    ResultLayoutAt env M' (WalkT.slot top) bc (Model.buildLayoutRust bc.len lm rows) ∧
    TranscriptAt env M' (tr top) tk

/-- **`build_layout`'s functional total contract at the one call**, from `I73W`'s memory `M1`. -/
theorem sealed45W {p : Lprog (Op Reg) Reg} {j need45 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h45 : Layout.BuildLayoutF.SpecFA env p j need45)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I73 env ret top regs m R M1) {bc : Model.BytecodeRust}
    (hBA : Spec.Walk.BytecodeAt env M1 (regs .x11) bc) {rows : List (BitVec 64)} (hl6 : rows.length = 6)
    (hW6 : WordsAt M1 (R .x9) rows) (hL6 : env.Live M1 (R .x9) 48) {tk : Model.TState}
    (hTF : TranscriptAt env M1 (tr top) tk) :
    HoldsT env p j need45 (CallPre45W top (R .x19) (R .x9) (R .x20) M1)
      (CallPost45W env ret top regs m bc (R .x20) rows tk) Layout.BuildLayoutT.OutT (Stop := AbortStop) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esl : (WalkT.slot top).toNat = top.toNat - 560 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have etr : (tr top).toNat = top.toNat - 1112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h19 : R .x19 = regs .x11 := hI.2.1
  have hbO := hI.2.2.2.1.2.2.1
  have hB := hI.1.2.2.1
  unfold Env.Owned at hbO
  simp only [Layouts.Bytecode.byteSize] at hbO
  have hnx : (env.next M1).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  refine Isa.TContract.mono (h45 bc rows) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre45W at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, e13, e14, eM⟩ := hcp
    subst eM
    refine ⟨⟨preT45_at hlim htop hal hI e2 e10 e11 e13 e14, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [e2, e10]
      exact ⟨.inr (by rw [esp, esl]; omega), by simp only [Layouts.Layout.byteSize]; rw [esl]; omega⟩
    · rw [e2, e11, h19]
      exact ⟨by rcases hbO.1 with h | h <;> [exact .inl h; exact .inr (by rw [esp]; omega)], hbO.2⟩
    · rw [e11, h19]; exact hBA
    · rw [e10, e11, h19]
      unfold Spec.Layout.Apart
      simp only [Layouts.Layout.byteSize, Layouts.Bytecode.byteSize]
      rcases hbO.1 with h | h
      · exact .inl (by rw [esl]; omega)
      · have e : ((192 : Nat) : Word).toNat = 192 := by decide
        exact .inr (by rw [e]; omega)
    · rw [e13, e14]; exact ⟨by rw [hl6], hW6⟩
    · rw [e13, hl6]; exact hL6
    · rw [e2, e10]; exact ⟨by rw [esp, esl]; omega, by simp only [Layouts.Layout.byteSize]; rw [esl]; omega⟩
    · rw [e10, e11, h19, esl]
      rcases hbO.1 with h | h
      · exact .inr (by omega)
      · exact .inl (by omega)
    · rw [← List.length_pos_iff_ne_nil, hl6]; decide
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre45W at hcp
    obtain ⟨hcp, e12⟩ := hcp
    unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, -, e14, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, hL, hS⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hfr, hst, ?_⟩, hc⟩
    have hf : env.Frame (sp top) (fun b => InRange (WalkT.slot top) 192 b) M1 M'' := by
      unfold Layout.BuildLayoutT.OutT at hfr; rw [e10] at hfr; exact hfr
    obtain ⟨⟨-, -, hB, hP⟩, h19', -, hb, -⟩ := hI
    unfold Layout.BuildLayoutT.PostT at hL
    rw [e10, e11, h19', e14] at hL
    unfold CallPost45W CallPost45
    obtain ⟨k1, k2, k3⟩ := post45_keep hlim hC hB hP hb hf hc hst
    refine ⟨⟨k1, k2, k3, fun hne => ⟨r .x12, hL hne⟩⟩, ?_, ?_⟩
    · unfold Spec.Layout.BuildLayout.Post at hS; rw [e10, e12] at hS; exact hS
    · have hpO := hC.pO
      unfold Env.Owned at hpO
      simp only [Layouts.Proof.byteSize] at hpO
      have hnm : (env.next m).toNat ≤ (env.next M1).toNat := hB.1.1.1
      have hpa : proofAddr M1 (tr top) = regs .x13 := hB.2.2.2
      refine hTF.frameO hf hnx (by omega) ⟨by rw [esp, etr]; omega,
        by simp only [Layouts.Transcript.byteSize]; rw [etr]; omega⟩ ?_ fun b hb => ?_
      · unfold ProofSafe; rw [hpa]
        rcases hpO.1 with h | h
        · exact .inl (by unfold Env.Live; simp only [Layouts.Proof.byteSize]; omega)
        · exact .inr (by rw [esp]; omega)
      · unfold InRange at hb
        rw [esl] at hb
        rw [hpa]
        unfold InRange
        simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize]
        rw [etr]
        refine ⟨by omega, by omega, ?_⟩
        rcases hpO.1 with h | h <;> omega

private theorem add_ofNat_zero (x : Word) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

/-- **An `Err` in three stores at the result `a`**: the result's tag. -/
private theorem retW_err3 {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} {a v w : Word} (ha : regs .x10 = a) (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false) :
    RetW bc pi pf regs (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) v).setMem (a + 16#64) w) := by
  refine RetW.of_err h ?_
  rw [ha, show Layouts.ResultSummary.tagOffset = 0 from rfl, add_ofNat_zero,
    MachineState.getMem_setMem_ne (by bv_omega), MachineState.getMem_setMem_ne (by bv_omega),
    MachineState.getMem_setMem_eq]

/-- The result's word at offset `c`. -/
private theorem inR {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

private theorem inR0 {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

/-- The niche is not a `Layout`'s first word. -/
private theorem built_ne {M : MachineState} {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : BuiltLayoutAt env M a l bc) : M.getMem a ≠ 18446744073709551615#64 := fun he => by
  obtain ⟨ptr, cap, hv, -⟩ := h.bus.tables
  have hcap := hv.cap_eq
  unfold vecCap at hcap
  rw [show Layouts.Layout.tables = 0 from rfl, show Layouts.Vec.cap = 0 from rfl, add_ofNat_zero, add_ofNat_zero,
    he] at hcap
  have h2 := hv.cap_lt
  have h3 : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : (18446744073709551615#64).toNat = 18446744073709551615 := rfl
  rw [← hcap] at h3
  omega

/-- **`P45W`**: `build_layout` at the Model's arguments, then `Ok` to `I85W` with the rest `kLay` or the error
    stored into the result to `X201W` where the whole run fails. -/
theorem p45W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need45 : Nat} (hn : 1264 + need45 ≤ need)
    (h45 : Layout.BuildLayoutF.SpecFA env p L.buildLayout.idx need45) : P45W env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk hal hW h2 hC hPA _ houts R M ⟨hI, lm, rows, rate, tk, ⟨hRun, hTF⟩,
    h20, hl6, hW6, hL6, h18⟩
  subst h20 h18
  have g85 : Goes env p i Q ret top rest regs m 170 (I85W bc pi pf) := houts (170, I85W) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 (X201W bc pi pf) := houts (402, X201W) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hBA := bytecodeAt_I73 hI.1.2.2.1.1 hC (by omega) h2 hPA
  have hs := sealed45W h45 hlim htop hal hC hI hBA hl6 hW6 hL6 hTF
  clear hBA hW6 hL6 hTF hPA
  obtain ⟨⟨hR, h8, hB, -⟩, -, h22, -, -, -, h18a, h18b⟩ := hI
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
  replace hl6 := fun (_ : True) => hl6
  clear hR houts hB hC
  rv_introT hR'
  rv_symT hp stop [170, 402] with [hL, hlim] using [hs]
  · unfold CallPre45W CallPre45; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    have hpost := hret1_16
    unfold CallPost45W at hpost
    obtain ⟨hP45, hRL, hTX⟩ := hpost
    unfold CallPost45 at hP45
    obtain ⟨hB1, hP1, hb1, hLay⟩ := hP45
  · have hfalse : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false := by
      rcases hbl : Model.buildLayoutRust bc.len (R .x20) rows with _ | l
      · exact RunEq.bind_none hRun (by rw [hbl]; rfl)
      · rw [hbl] at hRL; exact absurd hc (built_ne hRL)
    have hS := (hC0 trivial).hS
    have hQ1 : QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    refine g201 _ _ ⟨⟨rfl, ?_⟩, retW_err3 h8.symm hfalse⟩
    refine (?_ : QS env ret top regs m m1 _).1
    repeat (refine qs_store hlim hS ?_ (by rw [h8]; first | exact inR0 | exact inR (by decide) hRl))
    exact hQ1
  · rcases hbl : Model.buildLayoutRust bc.len (R .x20) rows with _ | l
    · rw [hbl] at hRL
      unfold ResultLayoutAt at hRL
      rw [show Layouts.Layout.tables = 0 from rfl, add_ofNat_zero] at hRL
      exact absurd hRL hc
    rw [hbl] at hRL
    exact g85 _ _ ⟨⟨⟨rfl, h8, hB1, hP1⟩, h22, hb1, h18a trivial, h18b trivial, rfl, rfl, rfl, hc, hLay hc⟩,
      l, rows, R .x18, tk, ⟨RunEq.bind_some (x := Model.TM.ofOption (Model.buildLayoutRust bc.len (R .x20) rows))
        (f := fun layout ↦ kLay bc pi layout rows (R .x18)) hRun (by rw [hbl]; rfl), hTX⟩, rfl, hRL,
        ⟨R .x20, hbl⟩, hl6 trivial⟩

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.p45W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.p45W
