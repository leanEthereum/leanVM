/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.Entry

  `next_scalars`' entry (labels 0 to 49): the prologue's thirteen saves, the empty `Vec` where `count` is zero, the
  first `next_scalar` inlined (`Err` where the stream is exhausted, the panic where a ground challenge waits,
  `duplex` where four scalars wait, the push), to the cut `Fst` at label 50. The run writes its frame, the slot
  and the transcript only (`frame_of`), so the allocator and the blocks in use stay as at the entry.

  ## Main definitions

  * `Pro`, `Pro2`, `Read`, `Mid`, `PushAt`: the internal cuts at labels 17, 22, 31 and 38, and the push at a slot
  * `savesMem`: the prologue's saves

  ## Main results

  * `frame_of`, `ret_of`, `zero_ret`, `err_ret`, `push_fst`: what the run keeps, and the posts it leaves
  * `entry_a0`, `entry_a1`, `entry_a2`, `entry_a`, `entry_b`, `push0` .. `push3`, `push_ok`, `entry_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Exit

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.TranscriptStep (base base_lt' run_some run_none sponge0 ground_word elem stream_none)
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalars (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw)

/-- **The prologue's thirteen saves** below `top`. -/
abbrev savesMem (m : MachineState) (ret top : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64) (regs .x22)).setMem
    (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64) (regs .x24)).setMem
    (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64) (regs .x26)).setMem
    (top + 18446744073709551512#64) (regs .x27)

theorem savesMem_saves {m : MachineState} {ret top : Word} {regs : Reg → Word} :
    Saves ret top regs (savesMem m ret top regs) := by
  unfold Saves
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]

theorem savesMem_frame {env : EnvH} {m : MachineState} {ret top : Word} {regs : Reg → Word} {W : Word → Prop}
    (ht : env.stackLimit.toNat + 160 ≤ top.toNat) :
    FrameW (StackW env top W) m (savesMem m ret top regs) := by
  intro x hx
  simp only [StackW, not_or, not_and, not_lt] at hx
  have e : ∀ c : Word, 2 ^ 64 - 104 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c hc => by
    rw [BitVec.toNat_add]; have := c.isLt; omega
  have n : ∀ c : Word, 2 ^ 64 - 104 ≤ c.toNat → x ≠ top + c := fun c hc he => by
    have := congrArg BitVec.toNat he; rw [e c hc] at this; have := c.isLt
    by_cases h : env.stackLimit.toNat ≤ x.toNat
    · have := hx.1 h; omega
    · omega
  simp only [savesMem]
  repeat rw [MachineState.getMem_setMem_ne (n _ (by decide))]

/-- **What the run keeps**, from a frame over its own stack, the slot and the transcript: the contract's frame and
the allocator. -/
theorem frame_of {env : EnvH} {live bs : List Hole} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top) {g : LHeap} (hA : AllocAt env.alloc m g live)
    (hst : env.Static m) {M : MachineState} (hM : FrameW (StackW env top (Out regs m)) m M)
    (hcode : M.code = m.code) : AllocAt env.alloc M g live ∧ Frame env live top regs m M := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hAw := C.aw
  have hSw := C.sw
  have hroom := C.room
  refine ⟨Auto.allocAt_frame hA hM fun a ha => ?_, fun y hy => hM y fun hw => hy ?_,
    env.static_frameW hst hM fun a ha => ?_, C.win.after hcode, hcode⟩
  · rcases ha with ha | ha | ha
    · exact Auto.keepA_out hA.1 (by omega)
    · exact keepA_of_unw hA.1 (fun b hb => hb) (C.uS a ha.1 ha.2)
    · exact keepA_of_unw hA.1 (fun b hb => hb) (C.uT a ha.1 ha.2)
  · rcases hw with hw | hw
    · exact HeapW.stack hw.1 (by rw [h2]; exact hw.2)
    · exact HeapW.out hw
  · have e1 : GenF.Layouts.ResultVecE.byteSize = 24 := rfl
    have e2 : GenF.Layouts.Transcript.byteSize = 360 := rfl
    simp only [StackW] at ha
    omega

/-- The saves through a run that keeps them. -/
theorem saves_keep {ret top : Word} {regs : Reg → Word} {M M' : MachineState} (hS : Saves ret top regs M)
    (hk : ∀ c : Word, 2 ^ 64 - 104 ≤ c.toNat → M'.getMem (top + c) = M.getMem (top + c)) :
    Saves ret top regs M' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hS
  exact ⟨(hk _ (by decide)).trans s1, (hk _ (by decide)).trans s2, (hk _ (by decide)).trans s3,
    (hk _ (by decide)).trans s4, (hk _ (by decide)).trans s5, (hk _ (by decide)).trans s6,
    (hk _ (by decide)).trans s7, (hk _ (by decide)).trans s8, (hk _ (by decide)).trans s9,
    (hk _ (by decide)).trans s10, (hk _ (by decide)).trans s11, (hk _ (by decide)).trans s12,
    (hk _ (by decide)).trans s13⟩

/-- The transcript through a run that writes only its stack and the slot. -/
theorem transcript_keep {env : EnvH} {live bs : List Hole} {top : Word} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} (C : Cx env live bs top regs m) (hT : TranscriptAtH env m (regs .x11) t bs)
    {M : MachineState}
    (hM : FrameW (StackW env top fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) m M) :
    TranscriptAtH env M (regs .x11) t bs := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hAs := C.ast
  have hSA := C.sa
  have hS8 := C.s8
  have hSs := C.sst
  refine hT.keep hM (fun x h1 h3 hx => ?_) (fun x h1 h3 hx => ?_) fun b hb x h1 h3 hx => ?_
  · simp only [StackW, GenF.Layouts.Transcript.byteSize] at hx h3; omega
  · have := C.q8
    have := C.qs
    have := C.qsa
    simp only [StackW, proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1 h3 hx
    rw [show (BitVec.ofNat 64 328 : Word) = 328#64 from rfl] at h1 h3
    omega
  · obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
    have := C.bsa b hb
    simp only [StackW] at hx
    omega

/-- **`Ret` from the saves and a frame over the stack and the slot**: the run allocates nothing, so the contract's
post is its `Spec` at the entry's live set and allocator. -/
theorem ret_of {env : EnvH} {live bs : List Hole} {τ : Nat} {t : Model.TState} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} (C : Cx env live bs top regs m)
    (hT : TranscriptAtH env m (regs .x11) t bs) (h2 : regs .x2 = top) {g : LHeap} (hA : AllocAt env.alloc m g live)
    (hst : env.Static m) {M : MachineState}
    (hM : FrameW (StackW env top fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) m M)
    (hcode : M.code = m.code) (hS : Saves ret top regs M)
    (hspec : TranscriptAtH env M (regs .x11) t bs → proofAddr M (regs .x11) = proofAddr m (regs .x11) →
      Spec env t bs live regs m M live) {R : Reg → Word} (hR : R .x2 = top + 18446744073709551456#64) :
    Ret env live bs τ ret top regs m t R M := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hAs := C.ast
  have hSA := C.sa
  have hS8 := C.s8
  have hSs := C.sst
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hM' : FrameW (StackW env top (Out regs m)) m M := fun y hy => hM y fun h => hy (h.imp id Or.inl)
  obtain ⟨hAM, hF⟩ := frame_of C h2 hA hst hM' hcode
  have hTM := transcript_keep C hT hM
  have hpa : proofAddr M (regs .x11) = proofAddr m (regs .x11) := hM _ fun hx => by
    simp only [StackW, GenF.Layouts.Transcript.proof] at hx
    rw [toNat_add_ofNat (by omega)] at hx
    omega
  exact ⟨hR, hS, ⟨g, live, hAM, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, hspec hTM hpa⟩, hF⟩

theorem nextScalars_zero (t : Model.TState) : (Model.TM.nextScalars 0).run t = some ([], t) := rfl

/-- **`count` zero** (labels 125 to 130): the empty `Vec`, capacity `0` and the dangling pointer `8`. -/
theorem zero_ret {env : EnvH} {live bs : List Hole} {τ : Nat} {t : Model.TState} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} (C : Cx env live bs top regs m)
    (hT : TranscriptAtH env m (regs .x11) t bs) (h2 : regs .x2 = top) {g : LHeap} (hA : AllocAt env.alloc m g live)
    (hst : env.Static m) (hc : regs .x12 = 0#64) {R : Reg → Word} (hR : R .x2 = top + 18446744073709551456#64) :
    Ret env live bs τ ret top regs m t R (okMem (savesMem m ret top regs) (regs .x10) 0#64 8#64 (regs .x12)) := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hroom := C.room
  have hSw := C.sw
  have ha : (regs .x10).toNat + 24 ≤ 2 ^ 64 := by omega
  refine ret_of C hT h2 hA hst (fun y hy => ?_) (by simp only [MachineState.code_setMem]) ?_ (fun hTM hpa => ?_) hR
  · rw [okMem_keep ha fun h => hy (.inr h)]
    exact savesMem_frame hroom y hy
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := savesMem_saves (m := m) (ret := ret)
      (top := top) (regs := regs)
    have hsv : ∀ c : Word, ∀ k, 8 ≤ k → k ≤ 104 → c.toNat + k = 2 ^ 64 →
        (okMem (savesMem m ret top regs) (regs .x10) 0#64 8#64 (regs .x12)).getMem (top + c) =
          (savesMem m ret top regs).getMem (top + c) :=
      fun c k hk1 hk2 hck => okMem_keep ha (by have := C.sst; rw [toNat_neg hck (by omega)]; omega)
    exact ⟨by rw [hsv _ 8 (by omega) (by omega) rfl, s1], by rw [hsv _ 16 (by omega) (by omega) rfl, s2],
      by rw [hsv _ 24 (by omega) (by omega) rfl, s3], by rw [hsv _ 32 (by omega) (by omega) rfl, s4],
      by rw [hsv _ 40 (by omega) (by omega) rfl, s5], by rw [hsv _ 48 (by omega) (by omega) rfl, s6],
      by rw [hsv _ 56 (by omega) (by omega) rfl, s7], by rw [hsv _ 64 (by omega) (by omega) rfl, s8],
      by rw [hsv _ 72 (by omega) (by omega) rfl, s9], by rw [hsv _ 80 (by omega) (by omega) rfl, s10],
      by rw [hsv _ 88 (by omega) (by omega) rfl, s11], by rw [hsv _ 96 (by omega) (by omega) rfl, s12],
      by rw [hsv _ 104 (by omega) (by omega) rfl, s13]⟩
  · dsimp only [Spec]
    rw [hc] at hTM hpa ⊢
    rw [show (0#64 : Word).toNat = 0 from rfl, nextScalars_zero]
    refine ⟨[], List.Perm.refl _, by simp, ?_, by simp [collectCap_zero], hTM, hpa⟩
    exact vecAt_okMem (es := []) (cap := 0) ha le_rfl (by norm_num) (by simp) (.inl ⟨rfl, rfl⟩)
      (fun k h => absurd h (by simp)) fun k h => absurd h (by simp)

/-- **The stream exhausted at the first read** (labels 131 to 134): `Err(StreamExhausted)`, the niche `-1` in the
slot's first word, `2` in its second. -/
theorem err_ret {env : EnvH} {live bs : List Hole} {τ : Nat} {t : Model.TState} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} (C : Cx env live bs top regs m)
    (hT : TranscriptAtH env m (regs .x11) t bs) (h2 : regs .x2 = top) {g : LHeap} (hA : AllocAt env.alloc m g live)
    (hst : env.Static m) (hc0 : ¬ regs .x12 = 0#64)
    (hc : m.getMem (m.getMem (regs .x11 + 328#64) + 16#64) ≤ m.getMem (regs .x11 + 336#64)) {R : Reg → Word}
    (hR : R .x2 = top + 18446744073709551456#64) :
    Ret env live bs τ ret top regs m t R
      (((savesMem m ret top regs).setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) 2#64) := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hroom := C.room
  have hSw := C.sw
  have hSs := C.sst
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have hkeep : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
      (((savesMem m ret top regs).setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64)
        2#64).getMem y = (savesMem m ret top regs).getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine ret_of C hT h2 hA hst (fun y hy => ?_) (by simp only [MachineState.code_setMem]) ?_ (fun _ _ => ?_) hR
  · rw [hkeep y fun h => hy (.inr h)]
    exact savesMem_frame hroom y hy
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := savesMem_saves (m := m) (ret := ret)
      (top := top) (regs := regs)
    have hsv : ∀ c : Word, ∀ k, 8 ≤ k → k ≤ 104 → c.toNat + k = 2 ^ 64 →
        (((savesMem m ret top regs).setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64)
          2#64).getMem (top + c) = (savesMem m ret top regs).getMem (top + c) :=
      fun c k hk1 hk2 hck => hkeep _ (by rw [toNat_neg hck (by omega)]; omega)
    exact ⟨by rw [hsv _ 8 (by omega) (by omega) rfl, s1], by rw [hsv _ 16 (by omega) (by omega) rfl, s2],
      by rw [hsv _ 24 (by omega) (by omega) rfl, s3], by rw [hsv _ 32 (by omega) (by omega) rfl, s4],
      by rw [hsv _ 40 (by omega) (by omega) rfl, s5], by rw [hsv _ 48 (by omega) (by omega) rfl, s6],
      by rw [hsv _ 56 (by omega) (by omega) rfl, s7], by rw [hsv _ 64 (by omega) (by omega) rfl, s8],
      by rw [hsv _ 72 (by omega) (by omega) rfl, s9], by rw [hsv _ 80 (by omega) (by omega) rfl, s10],
      by rw [hsv _ 88 (by omega) (by omega) rfl, s11], by rw [hsv _ 96 (by omega) (by omega) rfl, s12],
      by rw [hsv _ 104 (by omega) (by omega) rfl, s13]⟩
  · have hn : 0 < (regs .x12).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x12).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hc0
      · exact h
    obtain ⟨hnone, hnf⟩ := exhausted_of_prefix (nextScalars_zero t) (stream_none hT hc) hn
    dsimp only [Spec]
    rw [hnone]
    refine ⟨List.Perm.refl _, ⟨rfl, ?_⟩, ?_, hnf⟩
    · simp only [GenF.Layouts.ResultVecE.tagOffset, GenF.Layouts.ResultVecE.Err.tag]
      rw [BitVec.add_zero, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_eq]
    · simp only [GenF.Layouts.ResultVecE.Err.f0, GenF.Layouts.VerifierError.StreamExhausted.tag]
      rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, MachineState.getMem_setMem_eq]

/-- **The cut at label 31**: the first scalar `v` read (its limbs in `s4`, `s7`), the cursor stored past it, no
ground challenge waiting; the slot, the count (not zero) and the transcript in `s0`, `s1`, `s2`; the saves; the frame
over the stack, the slot and the transcript. -/
def Read (env : EnvH) (bs : List Hole) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (v : E) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧ R .x18 = regs .x11 ∧
      R .x20 = (Model.limbs v).1 ∧ R .x23 = (Model.limbs v).2) ∧
    Saves ret top regs M ∧ 1 ≤ (regs .x12).toNat ∧
    TranscriptAtH env M (regs .x11) { t with streamOffset := t.streamOffset + 1 } bs ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    FrameW (StackW env top (Out regs m)) m M ∧ env.Static M ∧ M.code = m.code ∧
    t.proof.stream[t.streamOffset]? = some v ∧ t.sponge.ground = none

/-- **The cut at label 17**, after the prologue: the thirteen saves, the slot and the count in `s0`, `s1`, the
transcript and the count (not zero) still in `a1`, `a2`. -/
def Pro (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  M = savesMem m ret top regs ∧ (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
    R .x11 = regs .x11 ∧ R .x12 = regs .x12) ∧ ¬ regs .x12 = 0#64

/-- **The cut at label 22**: `Pro` past the stream's check, the offset below the stream's length; the transcript in
`s2`, the proof's reference and the offset in `a1`, `a0`. -/
def Pro2 (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  M = savesMem m ret top regs ∧ (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
    R .x18 = regs .x11 ∧ R .x11 = m.getMem (regs .x11 + 328#64) ∧ R .x10 = m.getMem (regs .x11 + 336#64)) ∧
    ¬ regs .x12 = 0#64 ∧ m.getMem (regs .x11 + 336#64) < m.getMem (m.getMem (regs .x11 + 328#64) + 16#64)

set_option maxHeartbeats 480000 in -- one executor run: labels 22 to 30, the stop and the cut
set_option rv_sym.heap true in
/-- **The element's read** (labels 22 to 30): the stop where a ground challenge waits, else to `Read`. -/
theorem entry_a2 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA : Nat} (habort : AbortsH env p L.panicFmt.idx needA)
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (hT : TranscriptAtH env m (regs .x11) t bs)
    (hnA : env.stackLimit.toNat + (160 + needA) ≤ top.toNat) (hst : env.Static m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hread : ∀ v R M, Read env bs ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hP : Pro2 ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 44, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨rfl, hRr, hz, hlt0⟩ := hP
  obtain ⟨hW, hroom, hal, hA8, hAw, hAs, hS8, hSw, hSs, hSA, hQ8, hQw, hQs, -, -, -, -, -⟩ := id C
  have hS0 := sponge0 hT
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hoff := hT.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  dsimp only [savesMem]
  rv_introT hRr
  rv_symTH hp stop [62] with [hL] using [habort]
  -- the element's loads: in the heap, 8-aligned
  all_goals
    obtain ⟨v, hv, hE, hp8, hpb, hpt, hv0, hv1⟩ := elem hT hlt0
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (m.getMem (m.getMem (regs .x11 + 328#64) + 8#64) + m.getMem (regs .x11 + 336#64) <<< 4 +
        8#64).toNat = (m.getMem (m.getMem (regs .x11 + 328#64) + 8#64)).toNat + 16 * t.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
    have hn1 : 1 ≤ (regs .x12).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x12).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hz
      · exact h
  · rw [inWindow_iff, hE]; omega
  · rw [hE]; omega
  · rw [inWindow_iff, hE8]; omega
  · rw [hE8]; omega
  -- a ground challenge waits: the stop
  · obtain ⟨n, hn⟩ : ∃ n, (regs .x12).toNat = n + 1 := ⟨(regs .x12).toNat - 1, by omega⟩
    refine Or.inr ?_
    rw [hn]
    refine Or.inl ⟨by simp [hv], ?_⟩
    rcases ground_word hS0 with h | h
    · exact absurd h.2 hc
    · exact Option.isSome_iff_ne_none.2 h.1
  -- to the cut after the read
  · have hg : t.sponge.ground = none := by
      rcases ground_word hS0 with h | h
      · exact h.1
      · exact absurd (h.2.symm.trans hc) (by decide)
    have hF0 : FrameW (StackW env top fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) m
        (savesMem m ret top regs) := savesMem_frame hroom
    have hT0 := transcript_keep C hT hF0
    have hT1 := TranscriptStep.nextScalar_cursor hT0 (fun b hb => (C.bsa b hb).1) hv
    rw [← hoff] at hT1
    have hx336 : (regs .x11 + 336#64).toNat = (regs .x11).toNat + 336 := toNat_add_ofNat (by omega)
    have hx328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
    refine hread v _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_, hn1, ?_, ?_, ?_, ?_, ?_, hv, hg⟩
    · exact (savesMem_frame (W := fun _ => False) hroom _ (by simp only [StackW, or_false]; rw [hE]; omega)).trans hv0
    · exact (savesMem_frame (W := fun _ => False) hroom _ (by simp only [StackW, or_false]; rw [hE8]; omega)).trans hv1
    · refine saves_keep savesMem_saves fun c hc' => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
        rw [BitVec.toNat_add]; have := c.isLt; omega
      rw [e, hx336]; omega
    · exact hT1
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hF0 _ (by simp only [StackW]; omega)
    · exact FrameW.setMem (fun y hy => hF0 y fun h => hy (h.imp id Or.inl)) (.inr (.inr ⟨by omega, by
        simp only [GenF.Layouts.Transcript.byteSize]; omega⟩))
    · rv_staticTH
    · simp only [MachineState.code_setMem]

set_option maxHeartbeats 760000 in -- one executor run: labels 17 to 21, the exhausted exit by `err_ret`
set_option rv_sym.heap true in
/-- **The stream's check** (labels 17 to 21): `Err` where the stream is exhausted, else to `Pro2`. -/
theorem entry_a1 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {g : LHeap} {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (hT : TranscriptAtH env m (regs .x11) t bs) (hA : AllocAt env.alloc m g live)
    (h2 : regs .x2 = top) (hst : env.Static m)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpro2 : ∀ R M, Pro2 ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 44, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hP : Pro ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨rfl, hRr, hz⟩ := hP
  obtain ⟨hW, hroom, hal, hA8, hAw, hAs, hS8, hSw, hSs, hSA, hQ8, hQw, hQs, -, -, -, -, -⟩ := id C
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  dsimp only [savesMem]
  rv_introT hRr
  rv_symTH hp stop [44, 270]
  -- the stream exhausted: `Err`
  · exact ret_ok hp h2 hroom hal hk (err_ret C hT h2 hA hst hz hc (by rw [Tactic.rf_get_x2]))
  · exact hpro2 _ _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hz, hc⟩

set_option maxHeartbeats 750000 in -- two executor runs: labels 0 to 16, the zero exit by `zero_ret`
set_option rv_sym.heap true in
/-- **The prologue** (labels 0 to 16): the empty `Vec` where `count` is zero, else to `Pro`. -/
theorem entry_a0 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {g : LHeap} {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (hT : TranscriptAtH env m (regs .x11) t bs) (hA : AllocAt env.alloc m g live)
    (h1 : regs .x1 = ret) (h2 : regs .x2 = top) (hst : env.Static m)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpro : ∀ R M, Pro ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨hW, hroom, hal, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id C
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hR : regs .x1 = ret ∧ regs .x2 = top := ⟨h1, h2⟩
  rv_introT hR
  rv_symTH hp stop [34, 270]
  -- `count` zero: the empty `Vec`
  · rv_symTH hp stop [270]
    exact ret_ok hp h2 hroom hal hk (zero_ret C hT h2 hA hst hc (by rw [Tactic.rf_get_x2]))
  · exact hpro _ _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, hc⟩

/-- **The prologue and the first read** (labels 0 to 30). -/
theorem entry_a {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA : Nat} (habort : AbortsH env p L.panicFmt.idx needA)
    {g : LHeap} {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (hT : TranscriptAtH env m (regs .x11) t bs) (hA : AllocAt env.alloc m g live)
    (hnA : env.stackLimit.toNat + (160 + needA) ≤ top.toNat)
    (h1 : regs .x1 = ret) (h2 : regs .x2 = top) (hst : env.Static m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hread : ∀ v R M, Read env bs ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ :=
  entry_a0 hp C hT hA h1 h2 hst hk fun _ _ hP => entry_a1 hp C hT hA h2 hst hk
    (fun _ _ hP2 => entry_a2 hp hL habort C hT hnA hst hstop hread hP2) hP

/-- **The cut at label 38**, before the bounds check: `Read` with the sponge `base t.sponge` (permuted where four
scalars waited) and its count in `a0`, `4` in `s3`. -/
def Mid (env : EnvH) (bs : List Hole) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (v : E) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧ R .x18 = regs .x11 ∧
      R .x20 = (Model.limbs v).1 ∧ R .x23 = (Model.limbs v).2 ∧
      R .x10 = BitVec.ofNat 64 (base t.sponge).nPending ∧ R .x19 = 4#64) ∧
    Saves ret top regs M ∧ 1 ≤ (regs .x12).toNat ∧
    TranscriptAtH env M (regs .x11) { t with streamOffset := t.streamOffset + 1, sponge := base t.sponge } bs ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    FrameW (StackW env top (Out regs m)) m M ∧ env.Static M ∧ M.code = m.code ∧
    t.proof.stream[t.streamOffset]? = some v ∧ t.sponge.ground = none

set_option rv_sym.heap true in
/-- **`absorb` up to its bounds check** (labels 31 to 37): `duplex` where four scalars wait; to `Mid`. -/
theorem entry_b {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD : Nat} (hdup : DuplexC env p L.duplex.idx needD) {live bs : List Hole}
    {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Lprog.Frame} {regs : Reg → Word}
    {m : MachineState} (C : Cx env live bs top regs m) (hnD : env.stackLimit.toNat + (160 + needD) ≤ top.toNat)
    (hmid : ∀ v R M, Mid env bs ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩)
    {v : E} {R : Reg → Word} {M : MachineState} (hR : Read env bs ret top regs m t v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id C
  obtain ⟨hRr, hS, hn1, hT, h328, hF, hst, hcd, hv, hg⟩ := hR
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hSp : SpongeAt M (regs .x11) t.sponge := sponge0 (t := { t with streamOffset := t.streamOffset + 1 }) hT
  have hcnt := hT.count
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  rv_introT hRr
  rv_symTH hp stop [76] with [hL] using [hdup t.sponge]
  -- the queue not full
  · have hn4 : t.sponge.nPending ≠ 4 := fun h => hc (by have := hcnt.1; rw [h] at this; exact this)
    have hb : base t.sponge = t.sponge := TranscriptStep.base_ne hn4
    refine hmid v _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [hb]; exact hcnt.1, rfl⟩, hS, hn1, by rw [hb]; exact hT,
      h328, hF, hst, hcd, hv, hg⟩
  -- four scalars waited: `duplex`
  · have hn4 : t.sponge.nPending = 4 := by
      have h := hcnt.1
      have hi := hcnt.2
      rw [hc] at h
      exact ((Proof.Transcript.ofNat_inj (by omega) (by omega)).1 h).symm
    have esp : (top + 18446744073709551456#64).toNat = top.toNat - 160 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have hQs := C.qs
    have hT2 := TranscriptStep.nextScalar_duplex (sp := top + 18446744073709551456#64) hT
      (fun b hb => (C.bsa b hb).1) hn4 hret1_16 hret1_14
      (by simp only [GenF.Layouts.Transcript.byteSize]; rw [esp]; omega)
      (by simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize]
          rw [show (BitVec.ofNat 64 328 : Word) = 328#64 from rfl, h328, esp]; omega)
    have hD : ∀ x : Word, ¬ (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < top.toNat - 160) →
        ¬ ((regs .x11).toNat ≤ x.toNat ∧ x.toNat < (regs .x11).toNat + 328) → m1.getMem x = M.getMem x :=
      fun x h1 h3 => hret1_14 x (by simp only [StackW, esp, GenF.Layouts.Sponge.byteSize]; omega)
    have hx328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
    refine hmid v _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hT2.count.1, rfl⟩, ?_, hn1, hT2,
      (hD _ (by omega) (by omega)).trans h328, fun y hy => ?_, hret1_15, hret1_17.trans hcd, hv, hg⟩
    · refine saves_keep hS fun c hc' => hD _ ?_ ?_ <;>
      · have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
          rw [BitVec.toNat_add]; have := c.isLt; omega
        rw [e]; omega
    · refine (hD y (fun h => hy (.inl ⟨h.1, by omega⟩)) fun h => hy (.inr (.inr ⟨h.1, ?_⟩))).trans (hF y hy)
      simp only [GenF.Layouts.Transcript.byteSize]; omega

/-- **The push at slot `k`**: from `Mid` with `k` scalars waiting in `base t.sponge`, to `Fst`. -/
def PushAt (k : Nat) : Prop := ∀ {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link},
  p[i]? = some (tmpl L) → ∀ {g : LHeap} {live bs : List Hole} {t : Model.TState} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}, Cx env live bs top regs m →
    regs .x2 = top → AllocAt env.alloc m g live → env.Static m →
    (∀ R M, Fst env live bs g ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩) → (base t.sponge).nPending = k →
    ∀ {v : E} {R : Reg → Word} {M : MachineState}, Mid env bs ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩

/-- `absorb`'s stores write the queue's slots and count only (offsets `224` to `327`). -/
theorem pushMem_keep {M : MachineState} {a : Word} {k : Nat} {c0 c1 tag y : Word} (ha : a.toNat + 360 < 2 ^ 64)
    (hk : k < 4) (hy : y.toNat < a.toNat + 224 ∨ a.toNat + 328 ≤ y.toNat) :
    (Proof.Transcript.pushMem M a k c0 c1 tag).getMem y = M.getMem y := by
  have hak : ∀ j, j ≤ 360 → (a + BitVec.ofNat 64 j).toNat = a.toNat + j := fun j hj => toNat_add_ofNat (by omega)
  simp only [Proof.Transcript.pushMem]
  rw [show (320#64 : Word) = BitVec.ofNat 64 320 from rfl,
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak _ (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak _ (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak _ (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak _ (by omega)]; omega))]

/-- **What the push leaves** (labels 39 to 49): `Fst`, from `Mid` with `k` scalars waiting, through `absorb`'s
stores (`TranscriptStep.nextScalar_push`). -/
theorem push_fst {env : EnvH} {live bs : List Hole} {g : LHeap} {ret top : Word} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hA : AllocAt env.alloc m g live) (hst : env.Static m) {v : E} {M : MachineState} {k : Nat}
    (hkk : (base t.sponge).nPending = k) (hS : Saves ret top regs M) (hn1 : 1 ≤ (regs .x12).toNat)
    (hT : TranscriptAtH env M (regs .x11) { t with streamOffset := t.streamOffset + 1, sponge := base t.sponge } bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64))
    (hF : FrameW (StackW env top (Out regs m)) m M) (hcd : M.code = m.code)
    (hv : t.proof.stream[t.streamOffset]? = some v) (hg : t.sponge.ground = none) {R : Reg → Word}
    (hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧ R .x18 = regs .x11 ∧
      R .x20 = (Model.limbs v).1 ∧ R .x23 = (Model.limbs v).2 ∧ R .x24 = 1#64) :
    Fst env live bs g ret top regs m t R
      (Proof.Transcript.pushMem M (regs .x11) k (Model.limbs v).1 (Model.limbs v).2 1#64) := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hAs := C.ast
  have hroom := C.room
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hk : k < 4 := hkk ▸ TranscriptStep.base_lt' (sponge0 hT).inv
  obtain ⟨hrun, hT'⟩ := TranscriptStep.nextScalar_push hT (fun b hb => (C.bsa b hb).1) hv hg
  rw [hkk] at hT'
  have hFW : FrameW (StackW env top (Out regs m)) m
      (Proof.Transcript.pushMem M (regs .x11) k (Model.limbs v).1 (Model.limbs v).2 1#64) := fun y hy => by
    have hy' := hy
    simp only [StackW, Out, GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize, not_or] at hy'
    rw [pushMem_keep hAn hk (by omega)]
    exact hF y hy
  obtain ⟨hAM, hFr⟩ := frame_of C h2 hA hst hFW (by simp only [MachineState.code_setMem]; exact hcd)
  refine ⟨v, _, hR, saves_keep hS fun c hc => pushMem_keep hAn hk ?_, hn1, hrun, hT',
    (pushMem_keep hAn hk (by rw [toNat_add_ofNat (by omega)]; omega)).trans h328, hAM, hFr⟩
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
    rw [BitVec.toNat_add]; have := c.isLt; omega
  rw [e]; omega

set_option hygiene false in
/-- One executor run of the push at slot `k` (`hkk`), its goal closed by `push_fst`. -/
local macro "ns_push" : tactic => `(tactic| (
  obtain ⟨hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id C
  obtain ⟨hRr, hS, hn1, hT, h328, hF, hstM, hcd, hv, hg⟩ := hM
  rw [hkk] at hRr
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hcnt : M.getMem (regs .x11 + 320#64) = BitVec.ofNat 64 (base t.sponge).nPending := hT.count.1
  rw [hkk] at hcnt
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  rv_introT hRr
  rv_symTH hp stop [100]
  rw [hcnt]
  exact hfst _ _ (push_fst C h2 hA hst hkk hS hn1 hT h328 hF hcd hv hg ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))

set_option rv_sym.heap true in
/-- The push at slot `0`. -/
theorem push0 : PushAt 0 := by
  intro env p i L hp g live bs t Q ret top rest regs m C h2 hA hst hfst hkk v R M hM; ns_push

set_option rv_sym.heap true in
/-- The push at slot `1`. -/
theorem push1 : PushAt 1 := by
  intro env p i L hp g live bs t Q ret top rest regs m C h2 hA hst hfst hkk v R M hM; ns_push

set_option rv_sym.heap true in
/-- The push at slot `2`. -/
theorem push2 : PushAt 2 := by
  intro env p i L hp g live bs t Q ret top rest regs m C h2 hA hst hfst hkk v R M hM; ns_push

set_option rv_sym.heap true in
/-- The push at slot `3`. -/
theorem push3 : PushAt 3 := by
  intro env p i L hp g live bs t Q ret top rest regs m C h2 hA hst hfst hkk v R M hM; ns_push

/-- **The bounds check and the push** (labels 38 to 49), from `Mid`: one executor run per slot. -/
theorem push_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {g : LHeap} {live bs : List Hole} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState} (C : Cx env live bs top regs m)
    (h2 : regs .x2 = top) (hA : AllocAt env.alloc m g live) (hst : env.Static m)
    (hfst : ∀ R M, Fst env live bs g ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩)
    {v : E} {R : Reg → Word} {M : MachineState} (hM : Mid env bs ret top regs m t v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  have hlt4 := TranscriptStep.base_lt' (sponge0 hM.2.2.2.1).inv
  generalize hkk : (base t.sponge).nPending = k at hlt4
  interval_cases k
  · exact push0 hp C h2 hA hst hfst hkk hM
  · exact push1 hp C h2 hA hst hfst hkk hM
  · exact push2 hp C h2 hA hst hfst hkk hM
  · exact push3 hp C h2 hA hst hfst hkk hM

/-- **The entry** (labels 0 to 49): the empty `Vec` where `count` is zero, `Err` where the stream is exhausted at
the first read, the stop where a ground challenge waits, else to `Fst`. -/
theorem entry_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD needA : Nat}
    (hdup : DuplexC env p L.duplex.idx needD) (habort : AbortsH env p L.panicFmt.idx needA)
    {g : LHeap} {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (hT : TranscriptAtH env m (regs .x11) t bs) (hA : AllocAt env.alloc m g live)
    (hnD : env.stackLimit.toNat + (160 + needD) ≤ top.toNat) (hnA : env.stackLimit.toNat + (160 + needA) ≤ top.toNat)
    (h1 : regs .x1 = ret) (h2 : regs .x2 = top) (hst : env.Static m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hfst : ∀ R M, Fst env live bs g ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ :=
  entry_a hp hL habort C hT hA hnA h1 h2 hst hstop hk fun _ _ _ hR =>
    entry_b hp hL hdup C hnD (fun _ _ _ hM => push_ok hp C h2 hA hst hfst hM) hR

end Rv64mc.ProofF.Transcript.NextScalars
