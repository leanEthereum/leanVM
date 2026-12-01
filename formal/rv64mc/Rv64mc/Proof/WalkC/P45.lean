/-
  Rv64mc.Proof.WalkC.P45

  `walk`'s combined part `P45` (pc 146 to `I85C` at pc 170, or pc 402): `WalkB.p45Y`'s run with no abort carrying
  `WalkW.p45W`'s Model facts. `build_layout` is called by its no-abort contract and its functional partial one at once
  (`WalkB.blBoth`) at the entry's bytecode (`WalkW.bytecodeAt_I73`, from `PreAl`) and the six rows `F73` announces,
  which are the words of the rows' buffer (`rows_eq`). Its return gives `post45Y`'s facts, the Model's layout at the
  slot (`ResultLayoutAt`) and the transcript kept (`TranscriptAt.frameO`): `none` (the niche) fails `kBuild`'s
  `ofOption` and the result's `Err` is stored (`X201C`), `some layout` gives `I85C` with the rest `kLay`.

  ## Main definitions

  * `CallPost45C`

  ## Main results

  * `rows_eq`, `sealed45C`, `p45C`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkW.P45
import Rv64mc.Proof.WalkB.P45Y

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.WalkT (Goes Ctx I73 sp tr CallPre45 CallPost45 QS qs_store post45_keep)
open Rv64mc.Proof.WalkW (RunEq RetW t0 kAnn kLay CallPre45W bytecodeAt_I73)
open Rv64mc.Proof.WalkB (CtxB I73B BlW BlF blBoth rows45 rows45_len pre45B CallPost45Y post45Y)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt ResultLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- Six words at `q` are the rows' buffer's words. -/
theorem rows_eq {M : MachineState} {q : Word} {rows : List Word} (h : WordsAt M q rows) (hl : rows.length = 6) :
    rows = rows45 M q :=
  List.ext_getElem (by rw [hl, rows45_len]) fun k h1 _ => by
    simp only [rows45, List.getElem_ofFn]; exact (h.2 k h1).symm

/-- `CallPost45Y`, the Model's layout at the slot and the transcript at `tr top` kept, sealed. -/
@[irreducible] def CallPost45C (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (lm : Word) (rows : List (BitVec 64)) (tk : Model.TState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  CallPost45Y env ret top regs m r M r' M' ∧
    ResultLayoutAt env M' (WalkT.slot top) bc (Model.buildLayoutRust bc.len lm rows) ∧
    TranscriptAt env M' (tr top) tk

/-- **`build_layout`'s no-abort and functional contracts at the one call**, from `I73B`'s memory `M1`, the bytecode
    `bc` there and the transcript `tk`. -/
theorem sealed45C {p : Lprog (Op Reg) Reg} {j need45 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h45 : BlW env p j need45) (h45f : BlF env p j need45)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hI : I73B env ret top regs m R M1)
    {bc : Model.BytecodeRust} (hbc : Spec.Walk.BytecodeAt env M1 (regs .x11) bc) {tk : Model.TState}
    (hTF : TranscriptAt env M1 (tr top) tk) :
    HoldsT env p j need45 (CallPre45W top (R .x19) (R .x9) (R .x20) M1)
      (CallPost45C env ret top regs m bc (R .x20) (rows45 M1 (R .x9)) tk) Layout.BuildLayoutT.OutT := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esl : (WalkT.slot top).toNat = top.toNat - 560 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have etr : (tr top).toNat = top.toNat - 1112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Isa.TContract.mono (blBoth h45 h45f bc (rows45 M1 (R .x9)))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre45W at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, e13, e14, eM⟩ := hcp
    subst eM
    exact pre45B hlim htop hal hCB hI hbc e2 e10 e11 e13 e14
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre45W at hcp
    obtain ⟨hcp, e12⟩ := hcp
    unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, -, e14, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, hL⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hfr, hst, ?_⟩, hc⟩
    have hf : env.Frame (sp top) (fun b => InRange (WalkT.slot top) 192 b) M1 M'' := by
      unfold Layout.BuildLayoutT.OutT at hfr; rw [e10] at hfr; exact hfr
    have hS := hL.2
    unfold CallPost45C
    refine ⟨post45Y hlim hC hI e10 e11 e14 rows45_len hf hc hst hL, ?_, ?_⟩
    · unfold Spec.Layout.BuildLayout.Post at hS; rw [e10, e12] at hS; exact hS
    · obtain ⟨⟨-, -, hB, -⟩, -, -, -, -⟩ := hI.1
      have hnx : (env.next M1).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
      have hnm : (env.next m).toNat ≤ (env.next M1).toNat := hB.1.1.1
      have hpO := hC.pO
      unfold Env.Owned at hpO
      simp only [Layouts.Proof.byteSize] at hpO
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

/-- **`P45C`**: `build_layout` with no abort at the Model's arguments, then `Ok` to `I85C` with the rest `kLay`, or
    the error stored into the result to `X201C` where the whole run fails. -/
theorem p45C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need45 : Nat} (hn : 1264 + need45 ≤ need) (h45 : BlW env p L.buildLayout.idx need45)
    (h45f : BlF env p L.buildLayout.idx need45) : P45C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hPA _ houts R M ⟨hI, lm, rows, rate, tk, ⟨hRun, hTF⟩,
    h20, hl6, hW6, _, h18⟩
  subst h20 h18
  obtain rfl := rows_eq hW6 hl6
  have g85 : Goes env p i Q ret top rest regs m 170 (I85C bc pi pf) := houts (170, I85C) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 (X201C bc pi pf) := houts (402, X201C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hBA := bytecodeAt_I73 hI.1.1.2.2.1.1 hC (by omega) h2 hPA
  have hs := sealed45C h45 h45f hlim htop hal hC hCB hI hBA hTF
  clear hBA hW6 hTF hPA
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
  replace hl6 := fun (_ : True) => hl6
  clear hR houts hB hC hCB
  rv_introT hR'
  rv_symT hp stop [170, 402] with [hL, hlim] using [hs]
  · unfold CallPre45W CallPre45; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    have hpost := hret1_16
    unfold CallPost45C at hpost
    obtain ⟨hP45, hRL, hTX⟩ := hpost
    unfold CallPost45Y CallPost45 at hP45
  · obtain ⟨⟨hB1, -, -, -⟩, -⟩ := hP45
    have hfalse : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false := by
      rcases hbl : Model.buildLayoutRust bc.len (R .x20) (rows45 M (R .x9)) with _ | l
      · exact RunEq.bind_none hRun (by rw [hbl]; rfl)
      · rw [hbl] at hRL; exact absurd hc (built_ne hRL)
    have hS := (hC0 trivial).hS
    have hQ1 : QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    refine g201 _ _ ⟨⟨rfl, ?_⟩, retW_err3 h8.symm hfalse⟩
    refine (?_ : QS env ret top regs m m1 _).1
    repeat (refine qs_store hlim hS ?_ (by rw [h8]; first | exact inR0 | exact inR (by decide) hRl))
    exact hQ1
  · obtain ⟨⟨hB1, hP1, hb1, hLay⟩, hTB, hPos, hOk⟩ := hP45
    obtain ⟨hbc, hLM⟩ := hOk hc
    rcases hbl : Model.buildLayoutRust bc.len (R .x20) (rows45 M (R .x9)) with _ | l
    · rw [hbl] at hRL
      unfold ResultLayoutAt at hRL
      rw [show Layouts.Layout.tables = 0 from rfl, add_ofNat_zero] at hRL
      exact absurd hRL hc
    rw [hbl] at hRL
    exact g85 _ _ ⟨⟨⟨⟨rfl, h8, hB1, hP1⟩, h22, hb1, h18a trivial, h18b trivial, rfl, rfl, rfl, hc, hLay hc⟩,
      hTB, ⟨hbc, hPos⟩, hLM⟩, l, rows45 M (R .x9), R .x18, tk,
      ⟨RunEq.bind_some (x := Model.TM.ofOption (Model.buildLayoutRust bc.len (R .x20) (rows45 M (R .x9))))
        (f := fun layout ↦ kLay bc pi layout (rows45 M (R .x9)) (R .x18)) hRun (by rw [hbl]; rfl), hTX⟩, rfl, hRL,
        ⟨R .x20, hbl⟩, hl6 trivial⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.p45C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.p45C
