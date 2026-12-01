/-
  Rv64mc.Proof.WalkT.P66

  `walk`'s part `P66` (`p66`, template labels 691 to 701): from `I691`, `verify_stacked_opening` (66) of the
  transcript (`sp + 0x98`), the root (`sp + 0x380`), `stack_log`, `log_inv_rate` and the stack claims' slice, then
  `Ok` to `I702` or the error stored into the result to `X712`. The call goes through `sealed66`, which restates
  `VerifyStackedOpeningT.specT` at this one site: its precondition from `I691` (`preT_at`), its postcondition
  carried to `BaseM`, `LayS` and `W3` of the return's memory (`post_keep`): the callee writes only the transcript and
  the root (`O66`), both in `walk`'s frame below the saved slots and apart from the `Layout` and `W3`'s words.

  ## Main definitions

  * `O66`, `CallPre66`, `CallPost66`

  ## Main results

  * `preT_at`, `post_keep`, `sealed66`, `p66`
-/

import Rv64mc.Proof.WalkT.S10
import Rv64mc.Proof.WalkT.S8
import Rv64mc.Proof.Whir.VerifyStackedOpeningT.Defs

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- What `verify_stacked_opening` writes of `walk`'s at the call: the transcript and the root (`sp + 0x380`). -/
def O66 (top b : Word) : Prop :=
  InRange (tr top) Layouts.Transcript.byteSize b ∨ InRange (top + 18446744073709551248#64) 32 b

/-- `verify_stacked_opening`'s arguments at the one call, sealed: the stack pointer, the transcript, the root, the
    claims' pointer `q` and count `n`, the memory `M1`. -/
@[irreducible] def CallPre66 (top q n : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = tr top ∧ r .x11 = top + 18446744073709551248#64 ∧ r .x14 = q ∧ r .x15 = n ∧ M' = M1

/-- What `I702` and `X712` need of the return: `BaseM`, `LayS`, `W3`. -/
@[irreducible] def CallPost66 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) : Prop :=
  BaseM env ret top regs m M' ∧ LayS env top regs M' ∧ W3 env top M'

/-- **`verify_stacked_opening`'s `PreT` at the call**, from `I691`'s memory: the transcript and its proof's openings
    (`K`), the root in the frame, the claims' slice in the heap (`Scl`'s `BufT`), each claim's weight (`Scl`). -/
theorem preT_at {ret top : Word} {regs R r : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I691 env ret top regs m R M) (e2 : r .x2 = sp top) (e10 : r .x10 = tr top)
    (e11 : r .x11 = top + 18446744073709551248#64) (e14 : r .x14 = R .x21) (e15 : r .x15 = R .x22) :
    Whir.VerifyStackedOpeningT.PreT env r M := by
  have hlay := env.layout
  obtain ⟨⟨-, -, ⟨hM, hT, hO, h328⟩, hP⟩, -, -, ⟨hbuf, hnc, -, hwt⟩, -⟩ := hI
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hM.1.1
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have ert : (top + 18446744073709551248#64).toNat = top.toNat - 368 := fw (by omega) rfl
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  have hq : (R .x22).toNat = 0 ∨ (0x10000000 ≤ (R .x21).toNat ∧
      (R .x21).toNat + 80 * (R .x22).toNat ≤ (env.next M).toNat ∧ (R .x21).toNat % 8 = 0) := by
    rcases hbuf with h | ⟨h1, h2, h3⟩
    · exact .inl (by omega)
    · unfold Env.Live at h2
      have : 80 * (R .x22).toNat ≤ (vecCap M (top + 18446744073709551464#64)).toNat * 80 := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hnc
      exact .inr ⟨h1, by omega, h3⟩
  unfold Whir.VerifyStackedOpeningT.PreT
  rw [e2, e10, e11, e14, e15, h328]
  refine ⟨hT, hO, by rw [esp, etr]; omega, hP, .inr ⟨by rw [ert]; omega, by rw [ert]; omega⟩,
    by rw [ert]; omega, by rw [esp, ert]; omega,
    .inr (by rw [ert, etr]; simp only [Layouts.Transcript.byteSize]; omega), ?_, ?_, fun j hj => ?_⟩
  · rcases hpO.1 with h | h
    · exact .inr (by rw [ert]; simp only [Layouts.Proof.byteSize]; omega)
    · exact .inl (by rw [ert]; omega)
  · rcases hq with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩
  · rcases hq with h | ⟨-, h2, -⟩
    · omega
    · have e : (R .x21 + BitVec.ofNat 64 (80 * j)).toNat = (R .x21).toNat + 80 * j :=
        toNat_add_ofNat (by have := (env.next M).isLt; omega)
      refine ⟨hwt j hj, .inl ?_, .inl ?_⟩
      · rw [e, etr]; omega
      · rw [e, ert]; omega

/-- **`BaseM`, `LayS` and `W3` across `verify_stacked_opening`**: it writes of the frame only the transcript and the
    root (`O66`), and leaves the transcript `TranscriptAtT`, owned, with its proof's address. -/
theorem post_keep {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hB : BaseM env ret top regs m M) (hL : LayS env top regs M) (hW : W3 env top M)
    (hf : env.Frame (sp top) (O66 top) M X) (hc : X.code = M.code) (hst : env.Static X)
    (hT : TranscriptAtT env X (tr top)) (hO : OwnedT env X (sp top) (tr top))
    (hP : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)) :
    BaseM env ret top regs m X ∧ LayS env top regs X ∧ W3 env top X := by
  have hlay := env.layout
  obtain ⟨hM, -, -, h328⟩ := hB
  obtain ⟨⟨lm, hLay⟩, hs1, hs2⟩ := hL
  obtain ⟨hW1, hW2, hW3, hW4, hW5⟩ := hW
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hnX : (env.next M).toNat ≤ (env.next X).toNat := hf.1
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have nO : ∀ b : Word, O66 top b → (top.toNat - 1112 ≤ b.toNat ∧ b.toNat < top.toNat - 752) ∨
      (top.toNat - 368 ≤ b.toNat ∧ b.toNat < top.toNat - 336) := fun b h => by
    unfold O66 InRange at h
    rw [fw (k := 1112) (by omega) rfl, fw (k := 368) (by omega) rfl] at h
    simp only [Layouts.Transcript.byteSize] at h
    omega
  have kb : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b := fun b hb =>
    hf.getMem_below_next hnx hb fun h => by have := nO b h; omega
  have ka : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ O66 top b → X.getMem b = M.getMem b := fun b h1 h2 =>
    hf.getMem_above (by omega) (by omega) h2
  have kw : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → b.toNat < top.toNat - 1112 → X.getMem b = M.getMem b :=
    fun b h1 h2 => ka b h1 fun h => by have := nO b h; omega
  have kl : ∀ b : Word, top.toNat - 752 ≤ b.toNat → b.toNat < top.toNat - 368 → X.getMem b = M.getMem b :=
    fun b h1 h2 => ka b ((Nat.sub_le_sub_left (by decide) _).trans h1) fun h => by have := nO b h; omega
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := fw (by omega) rfl
  have e2a8 : (top + 18446744073709551032#64).toNat = top.toNat - 584 := fw (by omega) rfl
  have e68 : (top + 18446744073709550456#64).toNat = top.toNat - 1160 := fw (by omega) rfl
  have e50 : (top + 18446744073709550432#64).toNat = top.toNat - 1184 := fw (by omega) rfl
  have e58 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := fw (by omega) rfl
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  have e78 : (top + 18446744073709550472#64).toNat = top.toNat - 1144 := fw (by omega) rfl
  have e80 : (top + 18446744073709550480#64).toNat = top.toNat - 1136 := fw (by omega) rfl
  have k2a8 := kl _ (by rw [e2a8]; omega) (by rw [e2a8]; omega)
  have k68 := kw _ (by rw [e68]; omega) (by rw [e68]; omega)
  have k50 := kw _ (by rw [e50]; omega) (by rw [e50]; omega)
  have k58 := kw _ (by rw [e58]; omega) (by rw [e58]; omega)
  have k60 := kw _ (by rw [e60]; omega) (by rw [e60]; omega)
  have k78 := kw _ (by rw [e78]; omega) (by rw [e78]; omega)
  have k80 := kw _ (by rw [e80]; omega) (by rw [e80]; omega)
  refine ⟨⟨(hM.call_at (K := 104) (F := 1264) slots (by omega) hlim esp hf
      (fun a ha => by have := nO a ha; omega)
      (fun a ha hna => ka a (by have := BitVec.le_def.1 ha; omega) hna) hc hst).1, hT, hO, hP.trans h328⟩,
    ⟨⟨lm, hLay.keep hnX kb (fun b h1 h2 => kl b (by omega) (by omega)) (by omega)⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k2a8]; exact hs1
  · rw [k2a8]; exact hs2
  · rw [k68]; exact hW1
  · rw [k68]; exact hW2
  · rw [k50, k58, k60]; exact hW3.mono hnX
  · rw [k78, k80]; exact busForms_keep hW4 hnX kb
  · rw [k78, k80]; exact hW5.mono hnX

/-- **`verify_stacked_opening`'s contract at the one call**, from `I691`'s memory `M1`: `CallPre66` to
    `CallPost66`. -/
theorem sealed66 {p : Lprog (Op Reg) Reg} {j need66 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h66 : Whir.VerifyStackedOpeningT.specT env p j need66)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I691 env ret top regs m R M1) :
    HoldsT env p j need66 (CallPre66 top (R .x21) (R .x22) M1) (CallPost66 env ret top regs m)
      Whir.VerifyStackedOpeningT.Out (Stop := AbortStop) := by
  refine Isa.TContract.mono h66 (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre66 at hcp
    obtain ⟨e2, e10, e11, e14, e15, eM⟩ := hcp
    subst eM
    exact preT_at hlim htop hal hC hI e2 e10 e11 e14 e15
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre66 at hcp
    obtain ⟨e2, e10, e11, -, -, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, hT, hO, hP⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hfr, hst, ?_⟩, hc⟩
    have hf : env.Frame (sp top) (O66 top) M1 M'' := by
      unfold Whir.VerifyStackedOpeningT.Out at hfr; rw [e10, e11] at hfr; exact hfr
    rw [e10] at hT hP
    rw [e2, e10] at hO
    obtain ⟨⟨-, -, hB, -⟩, hL, hW, -⟩ := hI
    unfold CallPost66
    exact post_keep hlim hB hL hW hf hc hst hT hO hP

/-- The result's word at offset `c`. -/
private theorem inR {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

private theorem inR0 {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

/-- **`P66`**: `verify_stacked_opening`, then `Ok` to `I702` or the error stored into the result to `X712`. -/
theorem p66 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need66 : Nat} (hn : 1264 + need66 ≤ need)
    (h66 : Whir.VerifyStackedOpeningT.specT env p L.verifyStackedOpening.idx need66) : P66 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g702 : Goes env p i Q ret top rest regs m 1404 I702 := houts (1404, I702) (by simp)
  have g712 : Goes env p i Q ret top rest regs m 1424 X712 := houts (1424, X712) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hs := sealed66 h66 hlim htop hal hC hI
  obtain ⟨⟨hR, h8, hB, -⟩, -, -, -, h23⟩ := hI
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
  clear hR houts hB hC
  rv_introT hR'
  rv_symT hp stop [1404, 1424] with [hL, hlim] using [hs]
  · unfold CallPre66; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold CallPost66 at hret1_16
    obtain ⟨hB1, hL1, hW31⟩ := hret1_16
    exact g702 _ _ ⟨rfl, h8, hB1, hL1, hW31, h23⟩
  · unfold CallPost66 at hret1_16
    obtain ⟨hB1, ⟨⟨lm, hLay1⟩, -⟩, hW31⟩ := hret1_16
    have hQ1 : QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    have hS := (hC0 trivial).hS
    refine g712 _ _ (x712_of hlim ?_ rfl hLay1 hW31.2.2.2.2 hret1_14.2.1)
    refine qs_store hlim hS ?_ (by rw [h8]; exact inR0)
    refine qs_store hlim hS ?_ (by rw [h8]; exact inR (by decide) hRl)
    refine qs_store hlim hS ?_ (by rw [h8]; exact inR (by decide) hRl)
    exact hQ1

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.p66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.p66
