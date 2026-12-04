/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.P0

  **Part R0 of `read_ood`** (labels 0 to 66, 21 to 31, 147, 148): the prologue (`proM`), `grind_check(transcript,
  15)`; its `Err` stored in the slot and returned; on `Ok` (`S32`) the capacity check, the samples' buffer allocated
  (inlined `GlobalAlloc::alloc`), to R1 at sample `0` or, for `vars = 0`, to R2.

  ## Main definitions

  * `proM`: the memory after the prologue; `S32`: the state after the grind's `Ok`

  ## Main results

  * `pro_fr`, `pro_keep`: the frame and the transcript after the prologue
  * `r0_proof`: `R0Goal`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.Keep
import Rv64mcFaithful.ProofF.Whir.ReadOod.P2Post
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **The memory after the prologue** (labels 1 to 9): the nine saved registers stored. -/
def proM (X : Ctx) : MachineState :=
  ((((((((X.m.setMem (X.sp + 88#64) (X.regs .x1)).setMem (X.sp + 80#64) (X.regs .x8)).setMem (X.sp + 72#64)
    (X.regs .x9)).setMem (X.sp + 64#64) (X.regs .x18)).setMem (X.sp + 56#64) (X.regs .x19)).setMem (X.sp + 48#64)
    (X.regs .x20)).setMem (X.sp + 40#64) (X.regs .x21)).setMem (X.sp + 32#64) (X.regs .x22)).setMem (X.sp + 24#64)
    (X.regs .x23)

/-- The whole stack below the entry's `sp`, down to the stack limit. -/
def StkW (X : Ctx) (a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat

theorem sm_off {M : MachineState} {t v : Word} {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (h : c ≠ d) :
    (M.setMem (t + BitVec.ofNat 64 d) v).getMem (t + BitVec.ofNat 64 c) = M.getMem (t + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => h (by
    have := congrArg BitVec.toNat ((BitVec.add_right_inj t).1 he)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at this)

theorem pro_stk (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) : FrameW (StkW X) X.m (proM X) := by
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hw : ∀ o, o < 96 → StkW X (X.sp + BitVec.ofNat 64 o) := fun o ho => by
    have := at_toNat F hE ho
    unfold Ctx.at_ at this
    unfold StkW
    omega
  unfold proM
  repeat refine FrameW.setMem ?_ (hw _ (by decide))
  exact FrameW.refl _ _

/-- **The frame after the prologue.** -/
theorem pro_fr (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {r : Reg → Word} (h2 : r .x2 = X.sp)
    (h24 : r .x24 = X.regs .x24) (h25 : r .x25 = X.regs .x25) (h26 : r .x26 = X.regs .x26)
    (h27 : r .x27 = X.regs .x27) : Fr X r (proM X) := by
  have hk := pro_stk F hE
  have hl := X.env.layout
  have hS : X.env.Static X.m := hE.1.2.2.1
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h24, h25, h26, h27, ?_, ?_, ?_⟩
  rotate_left 9
  · refine hk.mono fun a ha => HeapW.stack ha.1 ha.2
  · exact X.env.static_frameW hS hk fun a ha => .inr (by unfold StkW at ha; omega)
  · unfold proM; simp only [MachineState.code_setMem]
  all_goals unfold proM Ctx.at_; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]

/-- **What the prologue keeps**: the transcript, `grind_check`'s precondition at the frame's `sp`, the allocator. -/
theorem pro_keep (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {M : MachineState}
    (hf : FrameW (StkW X) X.m M) :
    Tr X M X.t ∧ TranscPre X.env X.sp (X.regs .x11) X.t X.bs M ∧
      ∀ {g : LHeap}, AllocAt X.env.alloc X.m g X.live → AllocAt X.env.alloc M g X.live := by
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hpl := tr_place hE
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨-, ⟨hT, hdA, hrQ, hbA⟩, -⟩ := tslot hE
  have hbs : ∀ b ∈ X.bs, InHeapB X.env b := fun b hb => hT.proof.heap b hb
  have hq : ∀ x : Word, (proofAddr X.m (X.regs .x11)).toNat / 8 * 8 ≤ x.toNat →
      x.toNat < (proofAddr X.m (X.regs .x11)).toNat + GenF.Layouts.Proof.byteSize → ¬ StkW X x := by
    intro x h1 h2 hx
    unfold ReadOk at hrQ
    unfold StkW at hx
    simp only [GenF.Layouts.Proof.byteSize] at hrQ h2
    omega
  have hpa : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11) := by
    unfold proofAddr
    refine hf.getMem fun hx => ?_
    unfold StkW at hx
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] at hx
    simp only [GenF.Layouts.Transcript.proof] at hx
    omega
  have hT' := hT.keep hf (fun x h1 h2 hx => by
      unfold StkW at hx; simp only [GenF.Layouts.Transcript.byteSize] at h2; omega) hq
    (fun b hb x h1 h2 hx => by
      have := hbs b hb; unfold InHeapB at this; unfold StkW at hx; omega)
  refine ⟨⟨hT', hpa⟩, ⟨hT', ?_, ?_, hbA⟩, fun hA => allocAt_keep' hA hf fun a ha => ?_⟩
  · unfold DstOk at hdA ⊢; omega
  · rw [hpa]
    unfold ReadOk at hrQ ⊢
    rcases hrQ with h | ⟨hw, h⟩
    · exact .inl h
    · exact .inr ⟨hw, by omega⟩
  · unfold StkW at ha
    exact Auto.keepA_out hA.1 ⟨by omega, by omega⟩

/-- The registers at label 10, after the prologue. -/
def P20 (X : Ctx) (r : Reg → Word) : Prop :=
  r .x2 = X.sp ∧ r .x10 = X.regs .x10 ∧ r .x11 = X.regs .x11 ∧ r .x12 = X.regs .x12 ∧ r .x19 = X.regs .x19 ∧
    r .x20 = X.regs .x20 ∧ r .x21 = X.regs .x21 ∧ r .x22 = X.regs .x22 ∧ r .x23 = X.regs .x23 ∧
    r .x24 = X.regs .x24 ∧ r .x25 = X.regs .x25 ∧ r .x26 = X.regs .x26 ∧ r .x27 = X.regs .x27

/-- **The frame's allocation** (label 0). -/
theorem s0 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k2 : AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m) : AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  unfold AtV
  rv_symTH hp stop [2] with [hL]
  exact k2

/-- **The prologue** (labels 1 to 9). -/
theorem s1 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k20 : ∀ r, P20 X r → AtV p i Q ret top rest 20 r (proM X)) :
    AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hal := F.al
  unfold AtV
  rv_symTH hp stop [20] with [hL]
  exact k20 _ (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Lprog.updReg_apply])

/-- **After the grind's `Ok`** (label 32): the frame, the arguments' registers, the allocator as at entry, the
transcript at the grind's state `t₁`. -/
def S32 (X : Ctx) (t₁ : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ Hp X M [] 0 ∧ Tr X M t₁ ∧ (Model.TM.grindCheck readOodBits).run X.t = some ((), t₁)

/-- The allocator after the prologue, with no block of the function's. -/
theorem hp0 (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {g : LHeap}
    (hAt : AllocAt X.env.alloc X.m g X.live) (hhi : g.list.hi ≤ X.τ) : Hp X (proM X) [] 0 :=
  ⟨g, X.live, (pro_keep F hE (pro_stk F hE)).2.2 hAt, by simp, by simp, by simpa using hhi⟩

/-- **After `grind_check`** (its stack and the transcript written): the frame and the allocator. -/
theorem g_tw (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {g : LHeap}
    (hAt : AllocAt X.env.alloc X.m g X.live) (hhi : g.list.hi ≤ X.τ) {r : Reg → Word} {m1 : MachineState}
    (hf : FrameW (TW X) (proM X) m1) (hst : X.env.Static m1) (hc : m1.code = (proM X).code) (r2 : r .x2 = X.sp)
    (h24 : r .x24 = X.regs .x24) (h25 : r .x25 = X.regs .x25) (h26 : r .x26 = X.regs .x26)
    (h27 : r .x27 = X.regs .x27) : Fr X r m1 ∧ Hp X m1 [] 0 := by
  obtain ⟨hF, hH, -⟩ := tw_keep F hE (pro_fr F hE r2 h24 h25 h26 h27) (hp0 F hE hAt hhi) hf r2 rfl rfl rfl rfl hst hc
  exact ⟨hF, hH⟩

/-- **The grind's `Ok`**: `S32`. -/
theorem g_ok (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {g : LHeap}
    (hAt : AllocAt X.env.alloc X.m g X.live) (hhi : g.list.hi ≤ X.τ) {r : Reg → Word} {m1 : MachineState}
    {t₁ : Model.TState} (hf : FrameW (TW X) (proM X) m1) (hst : X.env.Static m1) (hc : m1.code = (proM X).code)
    (r2 : r .x2 = X.sp) (r8 : r .x8 = X.regs .x10) (r9 : r .x9 = X.regs .x12) (r18 : r .x18 = X.regs .x11)
    (h24 : r .x24 = X.regs .x24) (h25 : r .x25 = X.regs .x25) (h26 : r .x26 = X.regs .x26)
    (h27 : r .x27 = X.regs .x27) (hT : TranscriptAtH X.env m1 (X.regs .x11) t₁ X.bs)
    (hq : proofAddr m1 (X.regs .x11) = proofAddr (proM X) (X.regs .x11))
    (hg : (Model.TM.grindCheck readOodBits).run X.t = some ((), t₁)) : S32 X t₁ r m1 := by
  obtain ⟨hF, hH⟩ := g_tw F hE hAt hhi hf hst hc r2 h24 h25 h26 h27
  exact ⟨hF, ⟨r8, r9, r18⟩, hH, ⟨hT, hq.trans (pro_keep F hE (pro_stk F hE)).1.2⟩, hg⟩

/-- **The grind's `Err`** stored in the slot (labels 19, 20): the frame and `ReadOodC`'s `none` post. -/
theorem g_err (hH : Hyp env p i L n need X Q ret top) {g : LHeap}
    (hAt : AllocAt X.env.alloc X.m g X.live) (hhi : g.list.hi ≤ X.τ) {r : Reg → Word} {m1 : MachineState} {w : Word}
    (hf : FrameW (TW X) (proM X) m1) (hst : X.env.Static m1) (hc : m1.code = (proM X).code) (r2 : r .x2 = X.sp)
    (h24 : r .x24 = X.regs .x24) (h25 : r .x25 = X.regs .x25) (h26 : r .x26 = X.regs .x26)
    (h27 : r .x27 = X.regs .x27)
    (hw : w = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∨
      w = BitVec.ofNat 64 GenF.Layouts.VerifierError.GrindingNonce.tag)
    (hnf : ¬ grindFail readOodBits X.t) (hg : (Model.TM.grindCheck readOodBits).run X.t = none) :
    Fr X r ((m1.setMem (X.regs .x10) 18446744073709551615#64).setMem (X.regs .x10 + 8#64) w) ∧
      HeapPost X.env.alloc X.live [] X.τ (readOodP X.vars) (fun live' => ReadOodPost X.env X.t X.bs X.live X.regs
        X.m ((m1.setMem (X.regs .x10) 18446744073709551615#64).setMem (X.regs .x10 + 8#64) w) live')
        ((m1.setMem (X.regs .x10) 18446744073709551615#64).setMem (X.regs .x10 + 8#64) w) := by
  have N := nums_of hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hF1, hH1⟩ := g_tw F hE hAt hhi hf hst hc r2 h24 h25 h26 h27
  have hs : Rg X (X.regs .x10) := by
    have := N.sw; have := N.wf; unfold WinFacts at this; unfold Rg; omega
  have hR : FrameW (Rg X) m1 ((m1.setMem (X.regs .x10) 18446744073709551615#64).setMem (X.regs .x10 + 8#64) w) :=
    ((FrameW.refl _ _).setMem hs).setMem (rg_slot N (k := 8) (by decide))
  obtain ⟨g', lv, hA, hperm, -, -⟩ := hp_keep N hH1 hR
  have hperm' : lv.Perm X.live := by simpa using hperm
  have hs40 : (X.regs .x10).toNat + 40 < 2 ^ 64 := by
    have := N.sw; have := N.wf; unfold WinFacts at this; omega
  refine ⟨fr_keep N hF1 hR (by simp only [MachineState.code_setMem]) r2 rfl rfl rfl rfl, g', lv, hA,
    ⟨fun b hb _ => hperm'.symm.subset hb, fun b hb hbl => absurd (hperm'.subset hb) hbl⟩, ?_⟩
  unfold ReadOodPost
  rw [show (Model.readOodRust (X.regs .x12).toNat readOodBits).run X.t = none by
    simp [Model.readOodRust, StateT.run_bind, hg]]
  refine ⟨hperm', ?_, ?_, ?_⟩
  · rw [show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset = X.regs .x10 from BitVec.add_zero _,
      MachineState.getMem_setMem_ne (Proof.Transcript.ne_add_self (n := 40) hs40 (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · unfold ErrWordOk
    rw [show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0 = X.regs .x10 + 8#64 from rfl,
      MachineState.getMem_setMem_eq]
    exact GrindCheckC.err_lt hw
  · rintro (h | ⟨t₁, h1, -⟩)
    · exact hnf h
    · rw [hg] at h1
      cases h1

set_option maxHeartbeats 260000 in -- one executor run with the entry's whole context, then three closers
/-- **`grind_check(transcript, 15)`** (labels 10 to 20): `Ok` to label 32, `Err` stored in the slot to the
epilogue, or its panic. -/
theorem s2 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) (hk : Rets X p Q ret top rest)
    (k64 : ∀ t₁ r M, S32 X t₁ r M → AtV p i Q ret top rest 64 r M) (g : LHeap)
    (hAt : AllocAt X.env.alloc X.m g X.live) (hhi : g.list.hi ≤ X.τ) (r : Reg → Word) (hr : P20 X r) :
    AtV p i Q ret top rest 20 r (proM X) := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hGr := F.hGr X.t X.bs
  obtain ⟨hT0, hpre, hA0⟩ := pro_keep F hE (pro_stk F hE)
  have hSt : X.env.Static (proM X) := (pro_fr F hE hr.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1
    hr.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := hr
  unfold P20 at hR
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hroom := F.room
  have hal16 := F.al
  have hrm : X.env.stackLimit.toNat + n ≤ X.sp.toNat := by rw [hx2] at hs2 hs3 hs1; omega
  have hsp16 : X.sp.toNat % 16 = 0 := by rw [hx2] at hs1; omega
  have hpc : (proM X).code = X.m.code := by unfold proM; simp only [MachineState.code_setMem]
  have hWs : WindowsH X.env X.sp (proM X) := (F.win.callee (by rw [hx2] at hs1; omega)).after hpc
  have N := nums_of ⟨rfl, F, hE, hS⟩
  have ws0 : inWindow (X.regs .x10) 8 = true := by
    have := N.sw; have := N.wf; unfold WinFacts at this; rw [inWindow_iff]; omega
  have ws8 : inWindow (X.regs .x10 + 8#64) 8 = true := by
    have := N.sw; have := N.wf; unfold WinFacts at this
    rw [inWindow_iff, show X.regs .x10 + 8#64 = X.regs .x10 + BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega)]
    omega
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [42, 64] with [hL] using [hGr]
  · exact hpre.1
  · exact hpre.2.2.1
  · exact hpre.2.2.2
  · intro fr st r' m' h
    exact hS fr st r' m' ⟨h.1, .inr (.inl h.2)⟩
  · have e15 : (15#64 : Word).toNat = readOodBits := rfl
    rw [e15] at hret1_16
    rcases hgg : (Model.TM.grindCheck readOodBits).run X.t with _ | ⟨⟨⟩, t₁⟩ <;> rw [hgg] at hret1_16
    · exact absurd (hc.trans rfl) (GrindCheckC.err_ne_ok hret1_16.1)
    · exact k64 _ _ _ (g_ok F hE hAt hhi hret1_14 hret1_15 hret1_17 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) hret1_16.2.1 hret1_16.2.2 hgg)
  · have e15 : (15#64 : Word).toNat = readOodBits := rfl
    rw [e15] at hret1_16
    rcases hgg : (Model.TM.grindCheck readOodBits).run X.t with _ | ⟨⟨⟩, t₁⟩ <;> rw [hgg] at hret1_16
    · obtain ⟨hF2, hH2⟩ := g_err ⟨rfl, F, hE, hS⟩ hAt hhi hret1_14 hret1_15 hret1_17 (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) hret1_16.1
        hret1_16.2 hgg
      exact epi F hE hk hF2 hH2
    · exact absurd (hret1_16.1.trans rfl) hc

/-! ## The capacity check and the allocation -/

/-- No overflow at labels 32 to 39: `vars < 2^59`. -/
theorem ovf_no {v : Word}
    (h : BinOp.ult.eval 0#64 (v >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (v <<< 4) = 0#64) :
    v.toNat < 2 ^ 59 := by
  simp only [BinOp.eval] at h
  split_ifs at h with h1 h2 <;> simp at h
  simp only [BitVec.ult_iff_lt, BitVec.lt_def] at *
  bv_omega

/-- The overflow at labels 32 to 39: `vars ≥ 2^59`. -/
theorem ovf_yes {v : Word}
    (h : ¬ BinOp.ult.eval 0#64 (v >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (v <<< 4) = 0#64) :
    2 ^ 59 ≤ v.toNat := by
  simp only [BinOp.eval] at h
  split_ifs at h with h1 h2 <;> simp at h <;> simp only [BitVec.ult_iff_lt, BitVec.lt_def] at *
  all_goals bv_omega

theorem shl4 {v : Word} (h : v.toNat < 2 ^ 59) : (v <<< 4).toNat = 16 * v.toNat := by bv_omega

/-- `read_ood`'s peak for `vars > 0`, the buffer's aligned size. -/
theorem readOodP_pos (h : 0 < X.vars) : readOodP X.vars = alignSize (16 * X.vars) := by
  unfold readOodP allocP
  simp only [GenF.Layouts.E.byteSize]
  split_ifs with h0
  · omega
  · rfl

/-- **`capacity_overflow`'s stop**: no `Room` for the buffer. -/
theorem cap_room {M : MachineState} (hW : WindowsH X.env top M) (h : 2 ^ 59 ≤ X.vars) :
    ¬ Room X.env.alloc X.τ (readOodP X.vars) := fun hR => by
  unfold Room at hR
  rw [readOodP_pos (by omega)] at hR
  have := le_alignSize (16 * X.vars)
  have := hW.heapEnd_le
  omega

/-- **The allocation's `halt`**: no `Room` for the buffer. -/
theorem alloc_room {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv) (hhi : g.list.hi ≤ X.τ)
    (hv : 0 < X.vars) (hn : galloc g (16 * X.vars) 8 = none) : ¬ Room X.env.alloc X.τ (readOodP X.vars) := by
  rw [readOodP_pos hv]
  exact galloc_none_not_room hg hhi ⟨1, rfl⟩ hn

/-- The run's rest after a good grind. -/
theorem rest0 {t₁ : Model.TState} (h : (Model.TM.grindCheck readOodBits).run X.t = some ((), t₁)) :
    Rest X (restK X.vars []) t₁ ∧ PRest X (restFail X.vars) t₁ := by
  refine ⟨?_, ?_⟩
  · simp only [Rest, Ctx.run, Model.readOodRust, restK, StateT.run_bind, h, List.nil_append]
    rfl
  · have hg : ¬ grindFail readOodBits X.t := fun hf => by rw [grindFail_none hf] at h; cases h
    simp only [PRest, readOodFail, hg, false_or, restFail, h]
    constructor
    · rintro ⟨t₁', h1, rest⟩; cases h1; exact rest
    · intro hr; exact ⟨t₁, rfl, hr⟩

/-- The allocation's write set at the frame's `sp`: a step's and the slot's three words. -/
def W0 (X : Ctx) (lv : List Hole) (a : Word) : Prop :=
  StepW X.env lv X.sp a ∨ a = X.sp ∨ a = X.sp + 8 ∨ a = X.sp + 16

/-- **A word a step at `sp` does not write**: at or above `sp`, in a block in use, or below the stack outside the
heap and the allocator's static. -/
theorem nW {g : LHeap} {lv : List Hole} {M : MachineState} (hAt : AllocAt X.env.alloc M g lv)
    (hlo : X.env.stackLimit.toNat ≤ X.sp.toNat) {x : Word}
    (hx : X.sp.toNat ≤ x.toNat ∨ (∃ b ∈ lv, b.Mem x.toNat) ∨
      (x.toNat < X.env.stackLimit.toNat ∧ (x.toNat < X.env.alloc.bottom ∨ X.env.alloc.top ≤ x.toNat) ∧
        (x.toNat < X.env.alloc.heap ∨ X.env.alloc.heap + X.env.alloc.statSize ≤ x.toNat))) :
    ¬ StepW X.env lv X.sp x := by
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  intro hw
  unfold StepW MayWriteH at hw
  rcases hx with hx | ⟨b, hb, hm⟩ | ⟨h1, h2, h3⟩
  · rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega
  · have hk := hAt.1.2.2.1.block b hb
    have e1 := hAt.1.1
    have e2 := hAt.1.2.1
    simp only [Hole.Mem, Hole.stop] at hk hm
    rcases hw with h | h | h | ⟨-, -, h⟩
    · omega
    · exact h
    · omega
    · exact h ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega

theorem sp8 (N : Nums X top) {k : Nat} (hk : k < 96) : (X.sp + BitVec.ofNat 64 k).toNat = X.sp.toNat + k := by
  have := N.sp; have := N.room; have := N.wf; unfold WinFacts at this
  exact toNat_add_ofNat (by omega)

/-- **The allocation's writes and the frame**: inside the entry's write set, below the saved registers' slots. -/
theorem w0_fr (N : Nums X top) {lv : List Hole} (hl : ∀ c ∈ X.live, c ∈ lv) {a : Word} (h : W0 X lv a) :
    X.Wr a ∧ (a.toNat < X.sp.toNat + 24 ∨ (X.regs .x2).toNat ≤ a.toNat) := by
  have hsp := N.sp
  have hx2 := N.x2
  have hroom := N.room
  have hst := X.env.stat_le_stack
  have hl' := X.env.layout
  have e8 := sp8 N (k := 8) (by decide)
  have e16 := sp8 N (k := 16) (by decide)
  rcases h with h | rfl | rfl | rfl
  · refine ⟨stepW_wr N hl h, .inl ?_⟩
    rcases h with h | h | h | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · exact ⟨.inl ⟨by omega, by rw [hx2]; omega⟩, .inl (by omega)⟩
  · exact ⟨.inl ⟨by rw [show X.sp + 8 = X.sp + BitVec.ofNat 64 8 from rfl, e8]; omega, by
      rw [show X.sp + 8 = X.sp + BitVec.ofNat 64 8 from rfl, e8, hx2]; omega⟩,
      .inl (by rw [show X.sp + 8 = X.sp + BitVec.ofNat 64 8 from rfl, e8]; omega)⟩
  · exact ⟨.inl ⟨by rw [show X.sp + 16 = X.sp + BitVec.ofNat 64 16 from rfl, e16]; omega, by
      rw [show X.sp + 16 = X.sp + BitVec.ofNat 64 16 from rfl, e16, hx2]; omega⟩,
      .inl (by rw [show X.sp + 16 = X.sp + BitVec.ofNat 64 16 from rfl, e16]; omega)⟩

/-- **`Fr` kept** by a change inside the entry's write set, below the saved registers' slots or above the frame. -/
theorem fr_keepS (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {r r' : Reg → Word}
    {M M' : MachineState} {W : Word → Prop} (hFr : Fr X r M) (hf : FrameW W M M')
    (hW : ∀ a, W a → X.Wr a ∧ (a.toNat < X.sp.toNat + 24 ∨ (X.regs .x2).toNat ≤ a.toNat))
    (h2 : r' .x2 = X.sp) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26)
    (h27 : r' .x27 = r .x27) (hst : X.env.Static M') (hc : M'.code = M.code) : Fr X r' M' := by
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have sl : ∀ o, 24 ≤ o → o < 96 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 ho => hf.getMem fun hw => by
    have := (hW _ hw).2
    rw [at_toNat F hE ho] at this
    omega
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, g24, g25, g26, g27, hFW, -, hC⟩ := hFr
  exact ⟨h2, (sl _ (by decide) (by decide)).trans f1, (sl _ (by decide) (by decide)).trans f2,
    (sl _ (by decide) (by decide)).trans f3, (sl _ (by decide) (by decide)).trans f4,
    (sl _ (by decide) (by decide)).trans f5, (sl _ (by decide) (by decide)).trans f6,
    (sl _ (by decide) (by decide)).trans f7, (sl _ (by decide) (by decide)).trans f8,
    (sl _ (by decide) (by decide)).trans f9, h24.trans g24, h25.trans g25, h26.trans g26, h27.trans g27,
    hFW.trans hf fun a ha => (hW a ha).1, hst, hc.trans hC⟩

/-- **The transcript kept** by the allocation's writes. -/
theorem w0_tr (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) (N : Nums X top) {g : LHeap}
    {lv : List Hole} {M M' : MachineState} (hAt : AllocAt X.env.alloc M g lv) (hl : ∀ c ∈ X.live, c ∈ lv)
    (hf : FrameW (W0 X lv) M M') {t : Model.TState} (hT : Tr X M t) : Tr X M' t := by
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hlo : X.env.stackLimit.toNat ≤ X.sp.toNat := by omega
  have hae := F.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hwf := N.wf
  unfold WinFacts at hwf
  have hpl := tr_place hE
  have e8 := sp8 N (k := 8) (by decide)
  have e16 := sp8 N (k := 16) (by decide)
  have h8 : X.sp + 8 = X.sp + BitVec.ofNat 64 8 := rfl
  have h16 : X.sp + 16 = X.sp + BitVec.ofNat 64 16 := rfl
  obtain ⟨hbsl, ⟨-, -, hrQ, -⟩, hOT, hOP, -⟩ := tslot hE
  obtain ⟨hT1, hq⟩ := hT
  have hTn := hT1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hTn
  -- a word not written: not a step's and not the slot's
  have nw : ∀ x : Word, ¬ StepW X.env lv X.sp x → x.toNat ≠ X.sp.toNat → x.toNat ≠ X.sp.toNat + 8 →
      x.toNat ≠ X.sp.toNat + 16 → ¬ W0 X lv x := by
    rintro x h0 h1 h2 h3 (h | rfl | rfl | rfl)
    · exact h0 h
    · exact h1 rfl
    · exact h2 (by rw [h8, e8])
    · exact h3 (by rw [h16, e16])
  have hTnW : ∀ x : Word, (X.regs .x11).toNat ≤ x.toNat → x.toNat < (X.regs .x11).toNat + 360 → ¬ W0 X lv x :=
    fun x h1 h2 => by
      refine nw x (rg_notStep N hl (.inl ⟨h1, h2⟩)) (by omega) (by omega) (by omega)
  have hpq : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := by
    unfold proofAddr
    refine hf _ (hTnW _ ?_ ?_) <;> rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
      simp only [GenF.Layouts.Transcript.proof] <;> omega
  refine ⟨TranscriptAtH.keep hT1 hf (fun x h1 h2 => hTnW x h1 (by simpa using h2)) (fun x h1 h2 => ?_)
    (fun b hb x h1 h2 => ?_), hpq.trans hq⟩
  · rw [hq] at h1 h2
    unfold ReadOk at hrQ
    unfold OffFree at hOP
    simp only [GenF.Layouts.Proof.byteSize] at hrQ hOP h2
    have hfar : (proofAddr X.m (X.regs .x11)).toNat + 48 ≤ X.env.stackLimit.toNat ∨
        (X.regs .x2).toNat ≤ (proofAddr X.m (X.regs .x11)).toNat / 8 * 8 := by
      rcases hrQ with h | ⟨-, h | h⟩ <;> omega
    refine nw x (nW hAt hlo ?_) (by omega) (by omega) (by omega)
    rcases hfar with hr | hr
    · rcases hOP with h | ⟨h3, h4⟩ | ⟨b, hb, hb1, hb2⟩
      · omega
      · exact .inr (.inr ⟨by omega, by omega, by omega⟩)
      · have h8 := (hAt.1.2.2.1.block b (hl b hb)).2.1
        exact .inr (.inl ⟨b, hl b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)
    · exact .inl (by omega)
  · have hbl := hl b (hbsl b hb)
    have h8 := (hAt.1.2.2.1.block b hbl).2.1
    have hk := allocAt_block hAt hbl
    refine nw x (nW hAt hlo (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩))) ?_ ?_ ?_ <;> omega

/-- **R1 at sample `0`** after the allocation (labels 52 to 66). -/
theorem r1_entry (hH : Hyp env p i L n need X Q ret top) {t₁ : Model.TState} {r : Reg → Word} {M : MachineState}
    (hC : S32 X t₁ r M) {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm ([] ++ X.live)) {A : Word} (eA : A.toNat = X.env.alloc.heap)
    (hov : X.vars < 2 ^ 59) (hv : ¬ X.regs .x12 = 0#64) {m1 : MachineState} {r' : Reg → Word}
    (hf : ∀ a, ¬(StepW X.env lv X.sp a ∨ a = X.sp ∨ a = X.sp + 8 ∨ a = X.sp + 16) → m1.getMem a = M.getMem a)
    (hst : X.env.Static m1) (hcd : m1.code = M.code)
    (hpost : (∃ q g', Auto.AffNew X.env g lv X.τ (X.regs .x12 <<< 4).toNat (8#64).toNat q g' X.sp.toNat A m1) ∨
      Auto.AffErr g (X.regs .x12 <<< 4).toNat (8#64).toNat X.sp.toNat m1)
    (hne : ¬ m1.getMem (X.sp + 8#64) = 0#64)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = X.regs .x10) (r9 : r' .x9 = X.regs .x12) (r18 : r' .x18 = X.regs .x11)
    (r19 : r' .x19 = m1.getMem X.sp) (r20 : r' .x20 = X.regs .x12) (r21 : r' .x21 = m1.getMem X.sp + 8#64)
    (r22 : r' .x22 = X.regs .x12) (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) (r26 : r' .x26 = r .x26)
    (r27 : r' .x27 = r .x27)
    (r10 : r' .x10 = (m1.setMem A (m1.getMem A + m1.getMem (X.sp + 16#64))).getMem (X.regs .x11)) :
    R1At X 0 [] t₁ r' (m1.setMem A (m1.getMem A + m1.getMem (X.sp + 16#64))) := by
  have N := nums_of hH
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, -, -, hTr, hg⟩ := hC
  have hae := F.hae
  have hs48 : X.env.alloc.statSize = 48 := by rw [hae]; rfl
  have hv0 : 0 < X.vars := by
    unfold Ctx.vars
    rcases Nat.eq_zero_or_pos (X.regs .x12).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hv
    · exact h
  obtain ⟨q, g', hN⟩ := Auto.AffNew.of_ne hpost (sp8 N (k := 8) (by decide)) hne
  have hD := hN.done (X.sp + 16#64) (sp8 N (k := 16) (by decide))
  have hq := hN.ptr X.sp rfl
  have es : (X.regs .x12 <<< 4).toNat = 16 * X.vars := shl4 hov
  have h8 : (8#64 : Word).toNat = 8 := rfl
  rw [es, h8] at hD
  have hperm' : lv.Perm X.live := by simpa using hperm
  have hl : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm'.symm.subset hc
  have hAs : StepW X.env lv X.sp A := StepW.static (by omega) (by omega)
  have hfW : FrameW (W0 X lv) M (m1.setMem A (m1.getMem A + m1.getMem (X.sp + 16#64))) :=
    (show FrameW (W0 X lv) M m1 from hf).setMem (.inl hAs)
  have hst' : X.env.Static (m1.setMem A (m1.getMem A + m1.getMem (X.sp + 16#64))) :=
    EnvH.static_setMem hst (StepW.static_apart hAs)
  have hsz := le_alignSize (16 * X.vars)
  have hlo := hD.lo
  have hhi2 := hD.hi
  have hwf := N.wf
  unfold WinFacts at hwf
  have hb : (⟨q, alignSize (16 * X.vars)⟩ : Hole) ∉ X.live := fun h => hD.fresh (hl _ h)
  refine ⟨fr_keepS F hE hFr hfW (fun a ha => w0_fr N hl ha) r2 r24 r25 r26 r27 hst'
      (by simp only [MachineState.code_setMem, hcd]), ⟨r8, r9, r18⟩, hv0, rfl, by rw [r21, r19]; rfl, ?_, r10,
    [⟨q, alignSize (16 * X.vars)⟩], ⟨r20, Nat.zero_le _, ?_, ?_, ⟨by simpa using (r' .x19).isLt, by simp⟩⟩,
    ⟨g', _, hD.mem, hperm'.cons _, fun c hc => by rw [List.mem_singleton.1 hc]; exact hb,
      by rw [readOodP_pos hv0]; exact hD.top⟩, w0_tr F hE N hA hl hfW hTr, grindCheck_nPending hg, ?_, ?_⟩
  · rw [r22]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.sub_zero]
    exact (Nat.mod_eq_of_lt (X.regs .x12).isLt).symm
  · rw [r19, hq]; simp only [GenF.Layouts.E.byteSize]; omega
  · refine .inr ⟨by simp only [GenF.Layouts.E.byteSize]; omega, _, rfl, by rw [r19, hq], by
      simp only [GenF.Layouts.E.byteSize]⟩
  · rw [Nat.sub_zero]; exact (rest0 hg).1
  · rw [Nat.sub_zero]; exact (rest0 hg).2

/-- **R2 for `vars = 0`** (labels 60 to 62): no buffer, the pointer `8`. -/
theorem r2_entry {t₁ : Model.TState} {r : Reg → Word} {M : MachineState} (hC : S32 X t₁ r M)
    (hv : X.regs .x12 = 0#64) {r' : Reg → Word} (r2 : r' .x2 = X.sp) (r8 : r' .x8 = X.regs .x10)
    (r9 : r' .x9 = X.regs .x12) (r18 : r' .x18 = X.regs .x11) (r19 : r' .x19 = 8#64) (r20 : r' .x20 = 0#64)
    (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) (r26 : r' .x26 = r .x26) (r27 : r' .x27 = r .x27) :
    R2At X [] t₁ r' M := by
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, g24, g25, g26, g27, hFW, hSt, hcd⟩, -, hHp, hTr, hg⟩ := hC
  have hv0 : X.vars = 0 := by unfold Ctx.vars; rw [hv]; rfl
  have hR := rest0 hg
  rw [hv0] at hR
  refine ⟨⟨r2, f1, f2, f3, f4, f5, f6, f7, f8, f9, r24.trans g24, r25.trans g25, r26.trans g26, r27.trans g27, hFW,
    hSt, hcd⟩, ⟨r8, r9, r18⟩, by rw [hv0]; rfl, [], ⟨r20.trans hv.symm, ?_⟩, ?_, hTr, grindCheck_nPending hg, hR.1,
    hR.2⟩
  · rw [hv0, r19]
    exact ⟨le_rfl, by decide, Or.inl ⟨rfl, rfl⟩, by simp [Contracts.EListAtH]⟩
  · rw [hv0, show readOodP 0 = 0 by simp [readOodP, allocP]]
    exact hHp

/-- **The capacity check and the samples' buffer** (labels 32 to 66, 147, 148): to R1 at sample `0`, or R2 for
`vars = 0`; the stops at `capacity_overflow` and at the allocation's `halt`. -/
theorem s3 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ t' r M, R1At X 0 [] t' r M → AtV p i Q ret top rest 144 r M)
    (k2 : ∀ t' r M, R2At X [] t' r M → AtV p i Q ret top rest 170 r M) (t₁ : Model.TState) (r : Reg → Word)
    (M : MachineState) (hC : S32 X t₁ r M) : AtV p i Q ret top rest 64 r M := by
  have N := nums_of hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  obtain ⟨i1, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans F.hDA
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = X.env.alloc.heap := by rw [hA8, i1]; rfl
  obtain ⟨hFr, ⟨h8, h9, h18⟩, ⟨g, lv, hA, hperm, -, hhi⟩, hTr, hg⟩ := id hC
  have hhi' : g.list.hi ≤ X.τ := by simpa using hhi
  have hgA := F.hA.site hae (g := g) (lv := lv) hhi' eA
  have hH := F.hH
  have hCO := F.hCO
  have h2 : r .x2 = X.sp := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcM
  have hAS : Auto.AllocAtS X.env M g lv := ⟨hA⟩
  have hspn := N.sp
  have hx2 := N.x2
  have hal := F.al
  have hroom := F.room
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsl : X.env.stackLimit.toNat ≤ X.sp.toNat := by omega
  have hsl0 : X.env.stackLimit.toNat + 0 ≤ X.sp.toNat := by omega
  have ws0 : inWindow X.sp 8 = true := inWindow_iff.2 (.inr ⟨by omega, by omega⟩)
  have ws8 : inWindow (X.sp + 8#64) 8 = true := inWindow_iff.2 (.inr (by rw [sp8 N (k := 8) (by decide)]; omega))
  have ws16 : inWindow (X.sp + 16#64) 8 = true :=
    inWindow_iff.2 (.inr (by rw [sp8 N (k := 16) (by decide)]; omega))
  obtain ⟨w11, -⟩ := tr_win F hE (c := 0) (by decide)
  have w11' : inWindow (X.regs .x11) 8 = true := by simpa using w11
  have hal11 := tr_al hTr
  have hcap := fun h => cap_room (X := X) hWM h
  have stash := StashR.mk (And.intro hC (And.intro hE (And.intro F (And.intro N (And.intro hS (And.intro k1 k2))))))
  have stA := StashR.mk (And.intro hA hperm)
  clear hC hE F N hS k1 k2 hFr hTr hhi hA hperm w11
  have hR := And.intro h2 (And.intro h8 (And.intro h9 h18))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [144, 170] with [hL] using [hgA, hH, hCO]
  · obtain ⟨hC, -, -, -, -, -, k2⟩ := stash.out
    exact k2 _ _ _ (r2_entry hC hc (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
  · simpa using w11'
  · have h0 := shl4 (ovf_no hc_1)
    rw [hc_2] at h0
    exact absurd (BitVec.eq_of_toNat_eq (by simp at h0; simp [h0])) hc
  · decide
  · rw [shl4 (ovf_no hc_1)]
    have := ovf_no hc_1
    simp only [show (8#64 : Word).toNat = 8 from rfl]
    omega
  · obtain ⟨-, -, -, -, hS, -, -⟩ := stash.out
    intro fr st r' m' h10 hac
    have hn := Auto.AffErr.of_eq hret1_16 (sp8 (X := X) (top := top) (by
      obtain ⟨-, -, -, N, -⟩ := stash.out; exact N) (k := 8) (by decide)) hc
    rw [shl4 (ovf_no hc_1), show (8#64 : Word).toNat = 8 from rfl] at hn
    have hv0 : 0 < X.vars := by
      unfold Ctx.vars
      rcases Nat.eq_zero_or_pos (X.regs .x12).toNat with h | h
      · have e : X.regs .x12 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
        rw [e] at hc_2
        exact absurd rfl hc_2
      · exact h
    obtain ⟨hA, -⟩ := stA.out
    exact hS fr st r' m' ⟨h10, .inl (alloc_room hA.1 hhi' hv0 hn)⟩ hac
  · simpa using w11'
  · obtain ⟨hC, hE, F, N, hS, k1, -⟩ := stash.out
    obtain ⟨hA, hperm⟩ := stA.out
    exact k1 _ _ _ (r1_entry ⟨rfl, F, hE, hS⟩ hC hA hperm eA (ovf_no hc_1) hc hret1_14 hret1_15 hret1_17 hret1_16
      hc_3 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x10 ..))
  · rw [hc] at hc_2
    exact absurd rfl hc_2
  · obtain ⟨-, -, -, -, hS, -, -⟩ := stash.out
    intro fr st r' m' h10 hac
    exact hS fr st r' m' ⟨h10, .inl (hcap (ovf_yes hc))⟩ hac

/-- **`R0Goal`**: the prologue, the grind, the capacity check and the allocation. -/
theorem r0_proof : R0Goal env p i L n need := by
  intro X Q ret top rest hH hk k1 k2 r M h0
  obtain ⟨rfl, rfl, -, g, hAt, hhi⟩ := h0
  exact s0 X Q ret top rest hH (s1 X Q ret top rest hH (s2 X Q ret top rest hH hk (s3 X Q ret top rest hH k1 k2)
    g hAt hhi))

end Rv64mc.ProofF.Whir.ReadOod

/-- info: 'Rv64mc.ProofF.Whir.ReadOod.r0_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.ReadOod.r0_proof
