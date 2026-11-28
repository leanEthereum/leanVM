/-
  Rv64mc.Proof.WalkT.P45

  `walk`'s part `P45` (`p45`, template labels 73 to 84 and 216 to 219): from `I73`, `build_layout` (45) into the
  callees' slot (`sp + 0x2c0`) from the bytecode, `log_memory` and the six rows, then its result's first three words
  loaded and either `Ok` to `I85` or the error stored into the result to `X201`. The call goes through `sealed45`,
  which restates `BuildLayoutT.SpecT` at this one site: its precondition from `I73` (`preT45_at`), its postcondition
  carried to `BaseM`, the proof's openings, the bytecode and the `Layout` of the return's memory (`post45_keep`):
  the callee writes only the slot (`OutT`), in `walk`'s frame below the saved slots, apart from the transcript and
  from every object owned at `top` or allocated before.

  ## Main definitions

  * `Slot`, `CallPre45`, `CallPost45`

  ## Main results

  * `bcT_keepF`, `preT45_at`, `post45_keep`, `sealed45`, `p45`
-/

import Rv64mc.Proof.WalkT.S10
import Rv64mc.Proof.WalkT.S8
import Rv64mc.Proof.Layout.BuildLayoutT.Base

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf vecT_keep)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- The callees' slot at `sp + 0x2c0`: the 192 bytes `build_layout` writes. -/
abbrev slot (top : Word) : Word := top + 18446744073709551056#64

/-- **The bytecode kept** by a memory agreeing below `NEXT` and at or above `top`, `NEXT` no lower. -/
theorem bcT_keepF {M X : MachineState} {top a : Word} (h : BcT env M top a)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (kb : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (kt : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) : BcT env X top a := by
  obtain ⟨hw, hal, ho, hv, hb⟩ := h
  have hh : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 64 → X.getMem b = M.getMem b := fun b h1 h2 => by
    rcases ho.1 with h3 | h3
    · exact kb b (by simp only [Layouts.Bytecode.byteSize] at h3; omega)
    · exact kt b (by omega)
  have hlt := ho.2
  simp only [Layouts.Bytecode.byteSize] at hlt
  have ep : vecPtr X a = vecPtr M a := hh _ (by rw [Layouts.Vec.ptr, toNat_add_ofNat (by omega)]; omega)
    (by rw [Layouts.Vec.ptr, toNat_add_ofNat (by omega)]; omega)
  have el : vecLen X a = vecLen M a := hh _ (by rw [Layouts.Vec.len, toNat_add_ofNat (by omega)]; omega)
    (by rw [Layouts.Vec.len, toNat_add_ofNat (by omega)]; omega)
  refine ⟨hw, hal, ⟨by rcases ho.1 with h3 | h3 <;> omega, ho.2⟩,
    vecT_keep hv hn fun b h1 h2 => hh b h1 (by omega), ?_⟩
  rw [ep, el]
  refine hb.keep (fun j hj => ⟨fun b hb' => ?_, fun b hb' => ?_⟩) hn
  · obtain ⟨e1, e2⟩ := elem_lt (s := 24) hv hj
    unfold InRange at hb'; rw [e1] at hb'
    exact kb b (by omega)
  · obtain ⟨hbuf, -, -⟩ := vecT_buf (hb j hj).1
    unfold InRange at hb'
    rcases hbuf with h0 | ⟨-, hL, -⟩
    · omega
    · unfold Env.Live at hL; rw [Nat.mul_comm _ 32] at hL; exact kb b (by omega)

/-- `build_layout`'s arguments at the one call, sealed: the stack pointer, the slot, the bytecode `b`, the rows `q`,
    their count six, the memory `M1`. -/
@[irreducible] def CallPre45 (top b q : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = slot top ∧ r .x11 = b ∧ r .x13 = q ∧ r .x14 = 6#64 ∧ M' = M1

/-- What `I85` and `X201` need of the return: `BaseM`, the proof's openings, the bytecode, and unless `Err` the
    `Layout` at the slot. -/
@[irreducible] def CallPost45 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) : Prop :=
  BaseM env ret top regs m M' ∧ OpeningsT env M' (regs .x13) ∧ BcT env M' top (regs .x11) ∧
    (M'.getMem (slot top) ≠ 18446744073709551615#64 → ∃ lm, LayW env M' (slot top) (regs .x11) lm 6)

/-- **`build_layout`'s `PreT` at the call**, from `I73`: the slot a frame object, the bytecode's first 32 bytes
    (`BcT`), the six rows (`I73`). -/
theorem preT45_at {ret top : Word} {regs R r : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hI : I73 env ret top regs m R M) (e2 : r .x2 = sp top) (e10 : r .x10 = slot top) (e11 : r .x11 = R .x19)
    (e13 : r .x13 = R .x9) (e14 : r .x14 = 6#64) : Layout.BuildLayoutT.PreT env r M := by
  obtain ⟨-, h19, -, ⟨hbw, hba, -⟩, hrw, hra, -⟩ := hI
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have esl : (slot top).toNat = top.toNat - 560 := fw (by omega) rfl
  unfold Layout.BuildLayoutT.PreT
  rw [e2, e10, e11, e13, e14, h19]
  refine ⟨⟨by rw [esp, esl]; omega, by rw [esl]; omega⟩, by rw [esl]; omega, ?_, hba, .inr ⟨hrw, hra⟩⟩
  unfold InWin at hbw ⊢
  simp only [Layouts.Bytecode.byteSize] at hbw
  omega

/-- **`BaseM`, the proof's openings and the bytecode across `build_layout`**: it writes of the frame only the slot
    (`OutT`), and nothing owned at `top` or allocated before. -/
theorem post45_keep {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hP : OpeningsT env M (regs .x13)) (hb : BcT env M top (regs .x11))
    (hf : env.Frame (sp top) (fun b => InRange (slot top) 192 b) M X) (hc : X.code = M.code) (hst : env.Static X) :
    BaseM env ret top regs m X ∧ OpeningsT env X (regs .x13) ∧ BcT env X top (regs .x11) := by
  have hlay := env.layout
  obtain ⟨hM, hT, hO, h328⟩ := hB
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hM.1.1
  have hnX : (env.next M).toNat ≤ (env.next X).toNat := hf.1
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
  have nq : ∀ k, k + 8 ≤ 48 → ¬ InRange (slot top) 192 (regs .x13 + BitVec.ofNat 64 k) := fun k hk h => by
    have := nS _ h
    rw [toNat_add_ofNat (by omega)] at this
    rcases hpO.1 with h1 | h1 <;> omega
  have hq : ∀ k, k + 8 ≤ 48 →
      X.getMem (regs .x13 + BitVec.ofNat 64 k) = M.getMem (regs .x13 + BitVec.ofNat 64 k) := fun k hk => by
    have e := toNat_add_ofNat (a := regs .x13) (k := k) (by omega)
    rcases hpO.1 with h | h
    · exact kb _ (by omega)
    · exact kt _ (by omega)
  obtain ⟨hT', hO', h328'⟩ := hT.frame hO hf hnx (by omega)
    (fun k hk h => by
      have := nS _ h
      rw [toNat_add_ofNat (by omega), etr] at this
      omega)
    (fun k hk => by rw [h328]; exact nq k (by omega))
  refine ⟨⟨(hM.call_at (K := 104) (F := 1264) slots (by omega) hlim esp hf
      (fun a ha => by have := nS a ha; exact ⟨(Nat.sub_le_sub_left (by decide) _).trans this.1, by omega⟩)
      (fun a ha hna => ka a (by have := BitVec.le_def.1 ha; omega) hna) hc hst).1, hT', hO', h328'.trans h328⟩,
    Whir.VerifyWhirT.openings_keep hP kb (hq 32 (by omega)) (hq 40 (by omega)) hnX, bcT_keepF hb hnX kb kt⟩

/-- **`build_layout`'s contract at the one call**, from `I73`'s memory `M1`: `CallPre45` to `CallPost45`. -/
theorem sealed45 {p : Lprog (Op Reg) Reg} {j need45 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h45 : Layout.BuildLayoutT.SpecT env p j need45)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I73 env ret top regs m R M1) :
    HoldsT env p j need45 (CallPre45 top (R .x19) (R .x9) M1) (CallPost45 env ret top regs m)
      Layout.BuildLayoutT.OutT (Stop := AbortStop) := by
  refine Isa.TContract.mono h45 (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, e13, e14, eM⟩ := hcp
    subst eM
    exact preT45_at hlim htop hal hI e2 e10 e11 e13 e14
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
    obtain ⟨⟨-, -, hB, hP⟩, h19, -, hb, -⟩ := hI
    unfold Layout.BuildLayoutT.PostT at hL
    rw [e10, e11, h19, e14] at hL
    unfold CallPost45
    obtain ⟨k1, k2, k3⟩ := post45_keep hlim hC hB hP hb hf hc hst
    exact ⟨k1, k2, k3, fun hne => ⟨r .x12, hL hne⟩⟩

/-- The result's word at offset `c`. -/
private theorem inR {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

private theorem inR0 {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

/-- **`P45`**: `build_layout`, then `Ok` to `I85` or the error stored into the result to `X201`. -/
theorem p45 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need45 : Nat} (hn : 1264 + need45 ≤ need)
    (h45 : Layout.BuildLayoutT.SpecT env p L.buildLayout.idx need45) : P45 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g85 : Goes env p i Q ret top rest regs m 170 I85 := houts (170, I85) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 X201 := houts (402, X201) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hs := sealed45 h45 hlim htop hal hC hI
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
  clear hR houts hB hC
  rv_introT hR'
  rv_symT hp stop [170, 402] with [hL, hlim] using [hs]
  · unfold CallPre45; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold CallPost45 at hret1_16
    obtain ⟨hB1, -, -, -⟩ := hret1_16
    have hS := (hC0 trivial).hS
    have hQ1 : QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    refine g201 _ _ ⟨rfl, ?_⟩
    refine (?_ : QS env ret top regs m m1 _).1
    repeat (refine qs_store hlim hS ?_ (by rw [h8]; first | exact inR0 | exact inR (by decide) hRl))
    exact hQ1
  · unfold CallPost45 at hret1_16
    obtain ⟨hB1, hP1, hb1, hLay⟩ := hret1_16
    exact g85 _ _ ⟨⟨rfl, h8, hB1, hP1⟩, h22, hb1, h18a trivial, h18b trivial, rfl, rfl, rfl, hc, hLay hc⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.p45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.p45
