/-
  Rv64mc.Proof.Bus.GkrW.HeadCalls

  The head's callees with their functional contracts, sealed for the executor as `GkrT.Head` seals the total ones:
  each sealed precondition is `GkrT`'s with the transcript at a named state (and what the functional precondition
  adds), each sealed postcondition `GkrT`'s with the mirror's outcome and, for the transcript calls, the heap below
  `NEXT` kept.

  * `grind_check` of `0` bits (`gcF`): the total and partial contracts combined; it returns `Ok` and keeps the state.
  * `Sponge::sample` (`smpF`): the combiner's limbs, the transcript's sponge sampled (`TranscriptAt.through`).
  * `spec_from_iter_nested` (`fiF`, over `FromIterOptE.FnT`): `NewVecOptE` of the point's `Some`s, the transcript
    kept.
  * `sumcheck` (`scF`, over `SumcheckW.FnT`): the mirror's `sumcheck` from the claim, of count `(1 << step) + 1`,
    over the equalities, as a match on its run (`ScQ`).

  ## Main definitions

  * `HK`, `GcPreF`, `GcPostF`, `SmpPreF`, `SmpPostF`, `FiPreF`, `FiPostF`, `ScPreF`, `ScQ`, `ScPostF`

  ## Main results

  * `gcF`, `smpF`, `fiF`, `scF`, `EListAt.keepL`
-/

import Rv64mc.Proof.Bus.GkrW.Layer
import Rv64mc.Proof.Bus.GkrT.Head
import Rv64mc.Proof.Runtime.FromIterOptE.Defs
import Rv64mc.Proof.Transcript.SumcheckW

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (BaseM GcPre TrPost FiPre FiPost ScPre ScPost frs fr_apart tr_out base_post fkeep_of
  sret_out sponge_keep ns_out vecOk_of)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}

/-- Every word below `NEXT` in `M'` kept in `m'`. -/
def HK (env : Env) (M' m' : MachineState) : Prop :=
  ∀ a : Word, a.toNat < (env.next M').toNat → m'.getMem a = M'.getMem a

theorem HK.trans {X Y Z : MachineState} (h1 : HK env X Y) (h2 : HK env Y Z)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) : HK env X Z :=
  fun a ha => (h2 a (by omega)).trans (h1 a ha)

/-- A store at or above `NEXT` keeps the heap below it. -/
theorem hk_set {X : MachineState} {a v : Word} (ha : (env.next X).toNat ≤ a.toNat) : HK env X (X.setMem a v) :=
  fun _ hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **A slice with `SlOk`**: empty, or live. -/
theorem slice_live {q l : Word} {xs : List E} (hS : GkrT.SlOk env M q l)
    (h : SliceArgs EListAt M q l (xs.map Model.limbs)) :
    xs.map Model.limbs = [] ∨ env.Live M q (Layouts.E.byteSize * (xs.map Model.limbs).length) := by
  obtain ⟨c, hb, hl, -⟩ := hS
  obtain ⟨hlen, hE⟩ := h
  have hlt := hE.1
  simp only [Layouts.E.byteSize] at hlt
  have e : l.toNat = (xs.map Model.limbs).length := by
    rw [hlen, BitVec.toNat_ofNat]; omega
  rcases hb with h0 | ⟨-, h2, -⟩
  · left; apply List.eq_nil_of_length_eq_zero; omega
  · right; unfold Env.Live at h2 ⊢; simp only [Layouts.E.byteSize]; omega

/-- **A slice kept** by a memory keeping the heap below `NEXT`: empty, or live. -/
theorem EListAt.keepL {X Y : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt X a es)
    (hl : es = [] ∨ env.Live X a (Layouts.E.byteSize * es.length)) (hk : HK env X Y) : EListAt Y a es := by
  rcases hl with rfl | hl
  · exact ⟨h.1, fun k hk => absurd hk (by simp)⟩
  · exact h.keep fun b hb => hk b (by unfold InRange at hb; unfold Env.Live at hl; omega)

/-- A transcript call's `out` lies at or above `top`. -/
theorem tr_hi (h : Ent env t top regs m) {a : Word} (ha : InRange (regs .x12) Layouts.Sponge.byteSize a ∨
    a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) : top.toNat ≤ a.toNat := by
  have hx := h.x12
  rcases ha with ha | ha
  · unfold InRange at ha; omega
  · rw [ha, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega

/-- `HK` across a call from `sp` whose `out` lies at or above `top`. -/
theorem hk_call {out' : Word → Prop} {X : MachineState} (hB : BaseM env ret top regs m M)
    (hf : env.Frame (top + 18446744073709551200#64) out' M X) (hout : ∀ a, out' a → top.toNat ≤ a.toNat)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) : HK env M X := fun a ha => by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  exact hf.getMem_below_next hnM ha fun h => by have := hout a h; omega

/-! ### `grind_check` -/

/-- `grind_check`'s arguments, sealed: `GcPre`, `0` bits, the transcript at `tj`. -/
@[irreducible] def GcPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ r .x11 = 0#64 ∧ TranscriptAt env M' (regs .x12) tj

/-- After `grind_check`, sealed: `TrPost`, `Ok`, the transcript at `tj`, the heap kept. -/
@[irreducible] def GcPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ r' .x10 = 18446744073709551615#64 ∧ TranscriptAt env m' (regs .x12) tj ∧
    HK env M' m'

/-- **`grind_check` of `0` bits at the head**, from `GcPreF` to `GcPostF`. -/
theorem gcF {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : Transcript.GrindCheckT.specT env p j needG)
    (hgcP : GrindCheck.spec env p j needG) (h : Ent env t top regs m) (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (tj : Model.TState) :
    HoldsT env p j needG (GcPreF env ret top regs m tj) (GcPostF env ret top regs m tj) GrindCheck.Out
      (Stop := AbortStop) := by
  have hx := h.x12
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono ((GkrT.gc_sealed (ret := ret) hgc hO hlim).of_holds (hgcP tj))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreF at hcp
    obtain ⟨hg, e11, hT⟩ := hcp
    refine ⟨hg, ?_⟩
    unfold GcPre at hg
    obtain ⟨e2, e10, hB⟩ := hg
    unfold GrindCheck.Pre InFrame
    rw [e2, e10, e11]
    exact ⟨hT, ⟨by rw [hsp]; omega, hx.2⟩, psG h hB (by rw [hsp]; omega), by decide⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold GcPreF at hcp
    obtain ⟨hg, e11, -⟩ := hcp
    have hg' := hg
    unfold GcPre at hg'
    obtain ⟨e2, e10, hB⟩ := hg'
    have he := hpre.1.1
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hrun : (Model.TM.grindCheck (r .x11).toNat).run tj = some ((), tj) := by rw [e11]; rfl
    unfold GrindCheck.Post at hP2
    rw [hrun] at hP2
    rw [e10] at hP2
    unfold GcPostF
    exact ⟨hP1, hP2.1, hP2.2, hk_call hB hf (fun a ha' => tr_hi h (by unfold GrindCheck.Out at ha'; rwa [e10] at ha'))
      hlim⟩

/-! ### `Sponge::sample` -/

/-- `sample`'s arguments, sealed: `GcPre`, the transcript at `tj`. -/
@[irreducible] def SmpPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) tj

/-- After `sample`, sealed: `TrPost`, the sample's limbs, the transcript's sponge sampled, the heap kept. -/
@[irreducible] def SmpPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ r' .x10 = (Model.limbs tj.sponge.sample.1).1 ∧
    r' .x11 = (Model.limbs tj.sponge.sample.1).2 ∧
    TranscriptAt env m' (regs .x12) { tj with sponge := tj.sponge.sample.2 } ∧ HK env M' m'

/-- **`Sponge::sample` at the head**, from `SmpPreF` to `SmpPostF`. -/
theorem smpF {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SampleT.specT env p j needS)
    (hsaP : Sample.spec env p j needS) (h : Ent env t top regs m) (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (tj : Model.TState) :
    HoldsT env p j needS (SmpPreF env ret top regs m tj) (SmpPostF env ret top regs m tj) Sample.Out
      (Stop := AbortStop) := by
  have hx := h.x12
  have hlay := env.layout
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono ((GkrT.smp_sealed (ret := ret) hsa hO hlim).of_holds (hsaP tj.sponge))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold SmpPreF at hcp
    obtain ⟨hg, hT⟩ := hcp
    refine ⟨hg, ?_⟩
    unfold GcPre at hg
    obtain ⟨e2, e10, hB⟩ := hg
    unfold Sample.Pre InFrame
    rw [e2, e10]
    have hs := hT.sponge
    simp only [Layouts.Transcript.sponge, BitVec.add_zero] at hs
    exact ⟨hs, by rw [hsp]; omega, by simp only [Layouts.Sponge.byteSize]; omega⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold SmpPreF at hcp
    obtain ⟨hg, hT⟩ := hcp
    have hg' := hg
    unfold GcPre at hg'
    obtain ⟨e2, e10, hB⟩ := hg'
    have he := hpre.1.1
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold Sample.Post at hP2
    rw [e10] at hP2
    obtain ⟨q10, q11, hS⟩ := hP2
    have hnM := hB.1.1.2.1
    have ho : ∀ b, Sample.Out r M' b → InRange (regs .x12) Layouts.Sponge.byteSize b := fun b hb => by
      unfold Sample.Out at hb; rwa [e10] at hb
    unfold SmpPostF
    refine ⟨hP1, q10, q11, hT.through (top := top + 18446744073709551200#64) (by simpa using hS)
      (by simp only [Layouts.Transcript.byteSize]; omega) (by rw [hsp]; omega) (psG h hB (by rw [hsp]; omega))
      hf.1 hnM (by rw [hsp]; omega) fun b hb1 hb2 => ?_,
      hk_call hB hf (fun a ha' => tr_hi h (.inl (ho a ha'))) hlim⟩
    have hno : ¬ Sample.Out r M' b := fun hb => hb1 (by simpa [Layouts.Sponge.byteSize] using ho b hb)
    rcases hb2 with hb2 | hb2
    · exact hf.getMem_below_next hnM hb2 hno
    · exact hf.getMem_above (by rw [hsp]; omega) hb2 hno

/-! ### `spec_from_iter_nested` -/

/-- `from_iter`'s arguments, sealed: `FiPre`, the point's elements `pt` at `a1`, up to `a2`, owned; the
    transcript at `tk`. -/
@[irreducible] def FiPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt : List E)
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) : Prop :=
  FiPre env ret top regs m r M' ∧ EListAt M' (r .x11) (pt.map Model.limbs) ∧
    (r .x12).toNat = (r .x11).toNat + Layouts.E.byteSize * pt.length ∧
    env.Owned M' (r .x2) (r .x11) (Layouts.E.byteSize * pt.length) ∧ TranscriptAt env M' (regs .x12) tk

/-- After `from_iter`, sealed: `FiPost`, the equalities `NewVecOptE` at `sp + 0x70`, the transcript kept. -/
@[irreducible] def FiPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt : List E)
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FiPost env ret top regs m r M' r' m' ∧
    Spec.Keccak.PointSome.NewVecOptE env M' m' (top + 18446744073709551312#64) (pt.map some) ∧
    TranscriptAt env m' (regs .x12) tk ∧
    (pt = [] → (m'.getMem (top + 18446744073709551320#64)).toNat ≤ (env.next m').toNat)

/-- **`spec_from_iter_nested` at the head**, from `FiPreF` to `FiPostF`. -/
theorem fiF {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfi : Runtime.FromIterOptE.FnT env p j needF)
    (h : Ent env t top regs m) (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (pt : List E) (tk : Model.TState)
    (hpf : tk.proof = t.proof) :
    HoldsT env p j needF (FiPreF env ret top regs m pt tk) (FiPostF env ret top regs m pt tk) SretVecOut
      (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551312#64).toNat = top.toNat - 304 := by tn
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono (hfi pt) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, ⟨hP1, hP2⟩, hP3⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold FiPreF at hcp
    obtain ⟨hfp, hE, hlen, hown, -⟩ := hcp
    unfold FiPre at hfp
    obtain ⟨e2, e10, hsrc, hB⟩ := hfp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551312#64) (n := 24) (by omega)
      (by omega)
    unfold Runtime.FromIterOptW.PreF Runtime.FromIterOptT.FromIterPreT Spec.Keccak.PointSome.Pre SretPre
    rw [e2, e10]
    rw [e2] at hown
    exact ⟨⟨ho, hw, by rw [hsl]; omega, hsrc⟩, ⟨ho, hE, hlen, hown⟩⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold FiPreF at hcp
    obtain ⟨hfp, -, -, -, hT⟩ := hcp
    have hfp' := hfp
    unfold FiPre at hfp'
    obtain ⟨e2, e10, -, hB⟩ := hfp'
    have he := hpre.1.1
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    have hW' := hpre.2
    have hlay := env.layout
    have hnM := hB.1.1.2.1
    have hx := h.x12
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FiPostF FiPost
    unfold Spec.Keccak.PointSome.Post at hP2
    obtain ⟨hV, -, -⟩ := hP1
    rw [e10] at hV hP2
    have hso : ∀ a, SretVecOut r M' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h =>
      sret_out (k := 112) hlim (by rw [e10, hsl]; omega) (by omega) h
    have hb1 : BaseM env ret top regs m m' := base_post hB hlim hf hc hst (fun a h => .inl (hso a h))
      (sponge_keep (out' := SretVecOut r M') hB hlim (fun a h1 h2 => by
        rcases h1 with h1 | h1
        · exact hf.getMem_below_next hnM h1 h2
        · exact hf.getMem_above (by tn) h1 h2) hso)
    refine ⟨⟨hb1, fkeep_of (lo := top.toNat - 304) (hi := top.toNat - 280) hO hB hlim hf fun a h => .inl (by
        have h' : InRange (r .x10) Layouts.Vec.byteSize a := h
        rw [e10] at h'
        unfold InRange at h'
        have h24 : Layouts.Vec.byteSize = 24 := rfl
        rw [hsl, h24] at h'
        constructor <;> omega), ?_⟩, hP2, ?_, fun he => ?_⟩
    · obtain ⟨-, ⟨-, -, hb, hcap⟩, hl⟩ := hV
      have ec : rvCapAt (top + 18446744073709551312#64) = top + 18446744073709551312#64 := by
        simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
      have ep : rvPtrAt (top + 18446744073709551312#64) = top + 18446744073709551320#64 := by
        simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
      have el : top + 18446744073709551312#64 + 16#64 = top + 18446744073709551328#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ec, ep] at hb
      rw [ec] at hcap
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el] at hl
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · left
        have : (m'.getMem (top + 18446744073709551328#64)).toNat = 0 := by omega
        exact BitVec.eq_of_toNat_eq this
      · right
        unfold Env.Live at h2
        refine ⟨?_, h3⟩
        rw [inWindow_iff]
        have := hW'.heapEnd_le
        have := hf.2.1
        left; constructor <;> omega
    · exact trK h (by omega) hb1 hT hpf fun b hb => hf.getMem_above (by rw [hsp]; omega) (by rw [hsp]; omega)
        fun ho => by have := hso b ho; omega
    · have := hP3 (by rw [he])
      rw [e10] at this
      simpa only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd] using this

/-! ### `sumcheck` -/

/-- `sumcheck`'s arguments, sealed: `ScPre`, the transcript at `ts`, the claim `cl0`, the count `cnt`, the
    equalities `eqs`, live or static. -/
@[irreducible] def ScPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ts : Model.TState)
    (cl0 : E) (cnt : ℕ) (eqs : List (Option E)) (r : Reg → Word) (M' : MachineState) : Prop :=
  ScPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) ts ∧ r .x12 = (Model.limbs cl0).1 ∧
    r .x13 = (Model.limbs cl0).2 ∧ (r .x14).toNat = cnt ∧ SliceArgs Sumcheck.OptionsAt M' (r .x15) (r .x16) eqs ∧
    (env.Live M' (r .x15) (Layouts.OptionE.byteSize * eqs.length) ∨
      InStatic env (r .x15) (Layouts.OptionE.byteSize * eqs.length))

/-- `sumcheck`'s outcome in the result `sp + 0x88`: on the mirror's `some ((x, cl), t2)`, a fresh vector of `x`,
    the claim's limbs at `sp + 0xa0`, the transcript at `t2`; on `none`, `Err`'s niche. -/
def ScQ (env : Env) (top : Word) (regs : Reg → Word) (ts : Model.TState) (cl0 : E) (cnt : ℕ)
    (eqs : List (Option E)) (M' m' : MachineState) : Prop :=
  match (Model.TM.sumcheck cl0 cnt eqs).run ts with
  | some ((x, cl), t2) => Spec.Multilinear.FreshVecE env M' m' (top + 18446744073709551336#64) x ∧
      m'.getMem (top + 18446744073709551360#64) = (Model.limbs cl).1 ∧
      m'.getMem (top + 18446744073709551368#64) = (Model.limbs cl).2 ∧ TranscriptAt env m' (regs .x12) t2
  | none => m'.getMem (top + 18446744073709551336#64) = 18446744073709551615#64

/-- After `sumcheck`, sealed: `ScPost` and `ScQ`. -/
@[irreducible] def ScPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ts : Model.TState)
    (cl0 : E) (cnt : ℕ) (eqs : List (Option E)) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ScPost env ret top regs m r M' r' m' ∧ ScQ env top regs ts cl0 cnt eqs M' m'

/-- **`sumcheck` at the head**, from `ScPreF` to `ScPostF`. -/
theorem scF {p : Lprog (Op Reg) Reg} {j needC : Nat} (hsc : Transcript.SumcheckW.FnT env p j needC)
    (h : Ent env t top regs m) (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (ts : Model.TState) (cl0 : E) (cnt : ℕ)
    (eqs : List (Option E)) :
    HoldsT env p j needC (ScPreF env ret top regs m ts cl0 cnt eqs) (ScPostF env ret top regs m ts cl0 cnt eqs)
      Transcript.SumcheckT.Out (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hx := h.x12
  refine Isa.TContract.mono (hsc ts cl0 eqs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScPreF at hcp
    obtain ⟨hs, hT, e12, e13, -, hsl', hlv⟩ := hcp
    unfold ScPre at hs
    obtain ⟨e2, e10, e11, heq, hB⟩ := hs
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 40)
      (by omega) (by omega)
    unfold Transcript.SumcheckW.PreF Transcript.SumcheckT.PreT Sumcheck.PreS NextScalar.SlotArgs InFrame
    rw [e2, e10, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, heq⟩,
      hT, ⟨⟨by rw [hsp]; omega, hx.2⟩,
        ⟨by rw [hsp, hsl]; omega, by rw [hsl]; simp only [Layouts.ResultVecEE.byteSize]; omega⟩,
      psG h hB (by rw [hsp]; omega), hap1, hap2⟩, e12, e13, hsl', hlv⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold ScPreF at hcp
    obtain ⟨hs, -, -, -, e14, -, -⟩ := hcp
    have hs' := hs
    unfold ScPre at hs'
    obtain ⟨e2, e10, e11, -, hB⟩ := hs'
    have he := hpre.1.1
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScPostF ScPost ScQ
    unfold Sumcheck.Post at hP2
    rw [e14, e10, e11] at hP2
    rw [Transcript.SumcheckT.PostT, e10, e11] at hP1
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => ns_out (k := 136) (n := 40) hlim (by rw [e10]; tn)
      (by omega) e11 h) hP1.1.1, fkeep_of (lo := top.toNat - 280) (hi := top.toNat - 240) hO hB hlim hf
      fun a h => ?_, fun h => ?_⟩, ?_⟩
    · unfold Transcript.SumcheckT.Out NextScalar.Out at h
      rw [e10, e11] at h
      rcases h with h | h | h
      · unfold InRange at h; rw [hsl] at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · have := vecOk_of (hP1.2.2.2 h).1
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this
    · rcases hrun : (Model.TM.sumcheck cl0 cnt eqs).run ts with _ | ⟨⟨x, cl⟩, t2⟩ <;> rw [hrun] at hP2
      · simpa only [Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, BitVec.add_zero] using hP2
      · obtain ⟨hF, hE, hT2⟩ := hP2
        simp only [EAt, Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero,
          BitVec.add_assoc, BitVec.reduceAdd] at hF hE
        exact ⟨hF, hE.1, hE.2, hT2⟩

end Rv64mc.Proof.Bus.GkrW
