/-
  Rv64mc.Proof.WalkT.S0

  `walk`'s part `S0` (template labels 14 to 22): the arguments moved, `Transcript::new` into the frame's slot `tr top`,
  then `I23`. `I14` (`Cuts.lean`) gives the memory only as `Mem`, whose frame lets the memory differ from the entry's
  on the result (`Out`), which `Ctx` does not set apart from the bytecode or the proof: from `I14` alone the proof's
  stream words (`ProofT`) may have changed. So `S0` is proved from `I14a`, `I14` and the memory at or above `top` as at
  the entry (`agree_entry`: then it agrees with the entry's as `Agree` says), and `totalA` is `Total.total` with
  `S0a` for `S0`: the prologue's state, its thirteen stores below `top`, gives `I14a`.

  ## Main definitions

  * `I14a`, `S0a`, `NewPre`, `NewPost`

  ## Main results

  * `getMem_setMem_top`, `agree_entry`, `newSealed`, `s0`, `totalA`
-/

import Rv64mc.Proof.WalkT.KeepPre
import Rv64mc.Proof.WalkT.Total
import Rv64mc.Proof.Transcript.TranscriptNewT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A store below `top`, into a slot `top + c` of the 1264 bytes below it, keeps the words at or above `top`. -/
theorem getMem_setMem_top {M : MachineState} {top b c v : Word} (hc : 2 ^ 64 - 1264 ≤ c.toNat)
    (ht : 1264 ≤ top.toNat) (hb : top.toNat ≤ b.toNat) : (M.setMem (top + c) v).getMem b = M.getMem b :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := c.isLt; rw [BitVec.toNat_add]; omega))

/-- `I14`, and the memory at or above `top` as at the entry. -/
def I14a : Inv := fun env ret top regs m R M =>
  I14 env ret top regs m R M ∧ ∀ b : Word, top.toNat ≤ b.toNat → M.getMem b = m.getMem b

/-- `S0` from `I14a`: through `Transcript::new`. -/
def S0a (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := Part env p i need 28 I14a [(46, I23)]

/-- `Transcript::new`'s arguments at `walk`'s call (step 22), sealed: the stack pointer, the transcript's slot, the
    proof, the IV (`a1 + 32`), the public input, the memory `M1`. -/
@[irreducible] def NewPre (top : Word) (regs : Reg → Word) (M1 : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = tr top ∧ r .x11 = regs .x13 ∧ r .x12 = regs .x11 + 32#64 ∧ r .x13 = regs .x12 ∧ M' = M1

/-- `Transcript::new`'s postcondition at `walk`'s call, sealed: the transcript at `tr top`, owned at `sp top` with its
    proof, the argument. -/
@[irreducible] def NewPost (env : Env) (top : Word) (regs : Reg → Word) (_r : Reg → Word) (_M : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  TranscriptAtT env M' (tr top) ∧ OwnedT env M' (sp top) (tr top) ∧ M'.getMem (tr top + 328#64) = regs .x13

/-- **`Transcript::new`'s contract at `walk`'s call**, from the entry's objects in the memory `M1` it sees. -/
theorem newSealed {p : Lprog (Op Reg) Reg} {j needN : Nat} (hnew : Transcript.TranscriptNewT.specT env p j needN)
    {top : Word} {regs : Reg → Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hbc : BcT env M1 top (regs .x11)) (hpT : ProofT env M1 (regs .x13))
    (hpO : env.Owned M1 top (regs .x13) Layouts.Proof.byteSize)
    (wI : inWindow (regs .x12) Layouts.Digest.byteSize = true)
    (oI : OffStack env top (regs .x12) Layouts.Digest.byteSize) :
    HoldsT env p j needN (NewPre top regs M1) (NewPost env top regs)
      (Spec.Whir.SretOut Layouts.Transcript.byteSize) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono hnew (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold NewPre at hcp
    obtain ⟨e2, e10, e11, e12, e13, rfl⟩ := hcp
    obtain ⟨hw, -, ho, -, -⟩ := hbc
    simp only [Layouts.Bytecode.byteSize, Layouts.Proof.byteSize, Layouts.Digest.byteSize] at hw ho hpO wI oI ⊢
    have hnx := h4'
    unfold Transcript.TranscriptNewT.PreT
    rw [e10, e11, e12, e13, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Digest.byteSize, Layouts.Transcript.byteSize]
    have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by have := ho.2; omega)
    refine ⟨by rw [etr]; omega, .inr ⟨by omega, by omega⟩, ⟨.inr (by omega), by omega⟩, hpT,
      ⟨by rcases hpO.1 with h | h <;> [exact .inl h; exact .inr (by omega)], hpO.2⟩, ?_, ?_, ?_, wI, ?_⟩
    · unfold Apart; rcases hpO.1 with h | h <;> omega
    · exact (hw.sub (x := regs .x11 + 32#64) (w := 32) (by omega) (by omega)).inWindow hW'
    · unfold OffStack; rcases ho.1 with h | h <;> omega
    · unfold OffStack at oI ⊢; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NewPre at hcp
    obtain ⟨e2, e10, e11, -, -, -⟩ := hcp
    obtain ⟨h1, h2, h3⟩ := hP
    unfold NewPost
    rw [e10, e2] at h2
    rw [e10, e11] at h3
    rw [e10] at h1
    exact ⟨h1, h2, h3⟩

/-- A memory agreeing with the entry's at or above `top`, its frame `Mem`'s, agrees with it as `Agree` says. -/
theorem agree_entry {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hM : Mem env ret top regs m M)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hab : ∀ b : Word, top.toNat ≤ b.toNat → M.getMem b = m.getMem b) : Agree env top m M := by
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := hM.1.1.trans hM.1.2.1
  refine ⟨hM.1.1, fun b hb => hM.1.getMem_below_next hnx hb fun ho => ?_, hab⟩
  have := hC.hS
  unfold Out InRange at ho
  omega

/-- **`S0`**: from `I14a` (the prologue done), `Transcript::new`, then `I23`. -/
theorem s0 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 1264 + needN ≤ need) (hnew : Transcript.TranscriptNewT.specT env p L.new.idx needN) :
    Part env p i need 28 I14a [(46, I23)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g23 : Goes env p i Q ret top rest regs m 46 I23 := houts (46, I23) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, h10, h11, h12, h13, hM⟩, hab⟩ := hI
  have hA := agree_entry hM hC (by omega) hab
  have hbc := hC.bc.keep hA
  have hpT := ProofT.keep hC.pT hC.pO hA
  have hpO := hA.owned_keep hC.pO
  have hpM := OpeningsT.keep hC.pM hC.pO hA
  have hnew' := newSealed hnew (regs := regs) (M1 := M) hlim hW.top_le hal hbc hpT hpO hC.wI
    ((show OffStack env top (regs .x12) 32 from hC.oI))
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
      R .x12 = regs .x12 ∧ R .x13 = regs .x13 := ⟨hR, h10, h11, h12, h13⟩
  clear hR h10 h11 h12 h13 houts hab
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [46] with [hL, hlim] using [hnew']
  · unfold NewPre; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hpost := hret1_16
    unfold NewPost at hpost
    obtain ⟨hT, hO, h328⟩ := hpost
    have etr : (top + 18446744073709550504#64).toNat = top.toNat - 1112 := by tn
    have hout : ∀ (r : Reg → Word) a, r .x10 = top + 18446744073709550504#64 →
        Spec.Whir.SretOut Layouts.Transcript.byteSize r M a →
        top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 752 ≤ top.toNat := fun r a e ha => by
      simp only [Spec.Whir.SretOut, InRange, e, Layouts.Transcript.byteSize] at ha
      omega
    obtain ⟨hM1, -⟩ := hM.call_at slots (by omega) hlim esp hret1_14 (fun a ha => by have := hout _ a rfl ha; omega)
      (Tactic.frame_above_out hret1_14 (by omega)) hret1_17 hret1_15
    have hA1 : Agree env top M m1 := Agree.of_frame hret1_14 (by omega) (by omega) hnx fun a ha => by
      have := hout _ a rfl ha; omega
    exact g23 _ _ ⟨⟨rfl, rfl, ⟨hM1, hT, hO, h328⟩, OpeningsT.keep hpM hpO hA1⟩, rfl, rfl, hbc.keep hA1⟩

/-- **`walk` is total**, given its parts, with `S0a` for `S0`: `Total.total`'s chaining, the prologue's state giving
    `I14a`. -/
theorem totalA (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need)
    (h0 : S0a env p i need) (h1 : S1 env p i need) (h45 : P45 env p i need) (h2 : S2 env p i need)
    (h48 : P48 env p i need) (h3 : S3 env p i need) (h4 : S4 env p i need) (h5 : S5 env p i need)
    (h6 : S6 env p i need) (h7 : S7 env p i need) (h8 : S8 env p i need) (h9 : S9 env p i need)
    (h66 : P66 env p i need) (h10 : S10 env p i need) (e712 : E712 env p i need) (e192 : E192 env p i need)
    (e236 : E236 env p i need) :
    specT env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1264 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have g201 := ret_ok env p i L hp hk hpre_3 hn hpre_7 hpre_8
  have g236 := e236 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g201)
  have g192 := e192 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g236)
  have g712 := e712 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g192)
  have g702 := h10 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g712)
  have g691 := h66 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g702 g712)
  have g665 := h9 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g691 g192)
  have g661 := h8 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g665 g192)
  have g541 := h7 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g661 g192)
  have g524 := h6 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g541 g192)
  have g285 := h5 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g524 g192)
  have g252 := h4 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g285 g192)
  have g138 := h3 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g252 g192)
  have g129 := h48 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g138 g236)
  have g85 := h2 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g129 g236)
  have g73 := h45 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g85 g201)
  have g23 := h1 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g73 g201)
  have g14 := h0 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g23)
  refine g14 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  clear g14 g23 g73 g85 g129 g138 g252 g285 g524 g541 g661 g665 g691 g702 g712 g192 g236 g201 h0 h1 h45 h2 h48 h3
    h4 h5 h6 h7 h8 h9 h66 h10 e712 e192 e236 hk hstop
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · intro b hb
    have ht : 1264 ≤ top.toNat := by omega
    simp (disch := first | exact ht | exact hb | decide) only [getMem_setMem_top]

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.totalA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.totalA
