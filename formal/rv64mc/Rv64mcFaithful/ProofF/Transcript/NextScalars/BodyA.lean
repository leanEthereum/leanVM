/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.BodyA

  **The read in `next_scalars`' loop** (labels 77 to 107, with the panic at 169 to 175): from the loop's head `Hd`
  at `j`, the stream's check (exhausted: the cut `Er`), the element's read and the cursor's store, the stop where a
  ground challenge waits, `absorb` (`duplex` where four scalars wait) and the push, to the cut `Pu`. The run writes
  the callee's stack and the transcript only, so the buffer and the frame stay (`loop_keep`). The stop's Model fact
  (`ground_fail`, the no-abort side) and the exhausted stream's (`exhausted_er`, the complete side) are lemmas of
  their own.

  ## Main definitions

  * `RdL`, `MdL`: the internal cuts at labels 90 and 96

  ## Main results

  * `ground_fail`, `exhausted_er`, `body_read`, `body_absorb`, `body_push`, `body_a`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Loop

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.TranscriptStep (base run_some sponge0 ground_word elem stream_none)
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalars (Link tmpl)

/-- **The cut at label 90**: `Hd` at `j` with the `j + 1`-th scalar `v` read (its limbs in `s10`, `s11`), the
cursor stored past it, no ground challenge waiting. -/
def RdL (env : EnvH) (live bs : List Hole) (τ : Nat) (A ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (j : Nat) (v : E) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ xs tj g' Q, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧ R .x22 = Q ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64 ∧ R .x26 = (Model.limbs v).1 ∧
      R .x27 = (Model.limbs v).2) ∧
    Saves ret top regs M ∧ M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j) ∧
    M.getMem (top + 18446744073709551472#64) = Q ∧ 1 ≤ j ∧ j < (regs .x12).toNat ∧
    (Model.TM.nextScalars j).run t = some (xs, tj) ∧
    TranscriptAtH env M (regs .x11) { tj with streamOffset := tj.streamOffset + 1 } bs ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧ Buf env live τ j g' Q xs M ∧
    Frame env live top regs m M ∧ tj.proof.stream[tj.streamOffset]? = some v ∧ tj.sponge.ground = none

/-- **The cut at label 96**, before `absorb`'s bounds check: `RdL` with the sponge `base tj.sponge` and its count in
`a0`. -/
def MdL (env : EnvH) (live bs : List Hole) (τ : Nat) (A ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (j : Nat) (v : E) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ xs tj g' Q, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧ R .x22 = Q ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64 ∧ R .x26 = (Model.limbs v).1 ∧
      R .x27 = (Model.limbs v).2 ∧ R .x10 = BitVec.ofNat 64 (base tj.sponge).nPending) ∧
    Saves ret top regs M ∧ M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j) ∧
    M.getMem (top + 18446744073709551472#64) = Q ∧ 1 ≤ j ∧ j < (regs .x12).toNat ∧
    (Model.TM.nextScalars j).run t = some (xs, tj) ∧
    TranscriptAtH env M (regs .x11) { tj with streamOffset := tj.streamOffset + 1, sponge := base tj.sponge } bs ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧ Buf env live τ j g' Q xs M ∧
    Frame env live top regs m M ∧ tj.proof.stream[tj.streamOffset]? = some v ∧ tj.sponge.ground = none

/-- **The panic's Model fact** (the no-abort side): a ground challenge waiting after `j < n` reads panics the
`n`-read. -/
theorem ground_fail {j n : Nat} {t tj : Model.TState} {xs : List E} {v : E}
    (hrun : (Model.TM.nextScalars j).run t = some (xs, tj)) (hjn : j < n)
    (hv : tj.proof.stream[tj.streamOffset]? = some v) (hg : tj.sponge.ground ≠ none) : nextScalarsFail n t :=
  fail_of_prefix hrun ⟨by simp [hv], Option.isSome_iff_ne_none.2 hg⟩ hjn

/-- **The exhausted stream's cut** (the complete side): from `Hd`'s facts with the stream exhausted at `tj`, `Er`. -/
theorem exhausted_er {env : EnvH} {live bs : List Hole} {τ : Nat} {A ret top : Word} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {j : Nat} {xs : List E} {tj : Model.TState} {g' : LHeap} {Q : Word}
    {R : Reg → Word} {M : MachineState}
    (hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x19 = A + 8#64 ∧ R .x21 = A)
    (hS : Saves ret top regs M) (hcap : M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j))
    (hQs : M.getMem (top + 18446744073709551472#64) = Q) (hj1 : 1 ≤ j) (hjn : j < (regs .x12).toNat)
    (hrun : (Model.TM.nextScalars j).run t = some (xs, tj)) (hT : TranscriptAtH env M (regs .x11) tj bs)
    (hc : M.getMem (M.getMem (regs .x11 + 328#64) + 16#64) ≤ M.getMem (regs .x11 + 336#64))
    (hB : Buf env live τ j g' Q xs M) (hF : Frame env live top regs m M) :
    Er env live τ A ret top regs m t R M := by
  have he := stream_none hT hc
  exact ⟨j, xs, g', Q, hR, hS, hcap, hQs, hj1, hjn, none_of_exhausted hrun he hjn, notFail_of_exhausted hrun he hjn,
    hB, hF⟩

set_option rv_sym.heap true in
/-- **The stream's check and the element's read** (labels 77 to 89): `Er` where the stream is exhausted, the stop
where a ground challenge waits, else to `RdL`. -/
theorem body_read {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA : Nat} (habort : AbortsH env p L.panicFmt.idx needA)
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {A ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hnA : env.stackLimit.toNat + (160 + needA) ≤ top.toNat)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (her : ∀ R M, Er env live τ A ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 300, ret, top⟩ :: rest, R, M⟩)
    {j : Nat} (hrd : ∀ v R M, RdL env live bs τ A ret top regs m t j v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 180, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hH : Hd env live bs τ A ret top regs m t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨xs, tj, g', Qw, hRr, hS, hcap, hQs, hj1, hjn, hrun, hT, h328, hB, hF⟩ := hH
  obtain ⟨hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, hQ8, hQw, hQs', -, -, -, -, -, -, -⟩ := id C
  rw [← h328] at hQ8 hQw hQs'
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
  have hWM : WindowsH env top M := hF.2.2.1
  have hstM : env.Static M := hF.2.1
  rv_introT hRr
  rv_symTH hp stop [180, 300] with [hL] using [habort]
  -- the stream exhausted: `Er`
  · exact her _ _ (exhausted_er ⟨rfl, rfl, rfl, rfl⟩ hS hcap hQs hj1 hjn hrun hT hc hB hF)
  all_goals
    obtain ⟨v, hv, hE, hp8, hpb, hpt, hv0, hv1⟩ := elem hT ‹M.getMem (regs .x11 + 336#64) < _›
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (M.getMem (M.getMem (regs .x11 + 328#64) + 8#64) + M.getMem (regs .x11 + 336#64) <<< 4 +
        8#64).toNat = (M.getMem (M.getMem (regs .x11 + 328#64) + 8#64)).toNat + 16 * tj.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
  · rw [inWindow_iff, hE]; omega
  · rw [hE]; omega
  · rw [inWindow_iff, hE8]; omega
  · rw [hE8]; omega
  -- a ground challenge waits: the stop
  · refine Or.inr (ground_fail hrun hjn hv ?_)
    rcases ground_word hS0 with h | h
    · exact absurd h.2 hc
    · exact h.1
  -- to the cut after the read
  · have hg : tj.sponge.ground = none := by
      rcases ground_word hS0 with h | h
      · exact h.1
      · exact absurd (h.2.symm.trans hc) (by decide)
    have hT1 := TranscriptStep.nextScalar_cursor hT (fun b hb => (C.bsa b hb).1) hv
    rw [← hoff] at hT1
    have hk : FrameW (RdW env top (regs .x11)) M
        (M.setMem (regs .x11 + 336#64) (M.getMem (regs .x11 + 336#64) + 1#64)) :=
      (FrameW.refl _ M).setMem (.inr (.inr (by rw [toNat_add_ofNat (by omega)]; omega)))
    obtain ⟨hS', hc', hq', h328', hB', hF'⟩ :=
      loop_keep C h2 (by omega) hk (by simp only [MachineState.code_setMem]) hS h328 hB hF
    exact hrd v _ _ ⟨xs, tj, g', Qw, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv0, hv1⟩, hS',
      hc'.trans hcap, hq'.trans hQs, hj1, hjn, hrun, hT1, h328', hB', hF', hv, hg⟩

set_option rv_sym.heap true in
/-- **`absorb` up to its bounds check** (labels 90 to 95): `duplex` where four scalars wait; to `MdL`. -/
theorem body_absorb {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD : Nat} (hdup : DuplexC env p L.duplex.idx needD) {live bs : List Hole} {τ : Nat}
    {t : Model.TState} {Q : State rvIsa → Prop} {A ret top : Word} {rest : List Lprog.Frame} {regs : Reg → Word}
    {m : MachineState} (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hnD : env.stackLimit.toNat + (160 + needD) ≤ top.toNat)
    {j : Nat} (hmd : ∀ v R M, MdL env live bs τ A ret top regs m t j v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    {v : E} {R : Reg → Word} {M : MachineState} (hR : RdL env live bs τ A ret top regs m t j v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 180, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨xs, tj, g', Qw, hRr, hS, hcap, hQs, hj1, hjn, hrun, hT, h328, hB, hF, hv, hg⟩ := hR
  obtain ⟨hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id C
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hSp : SpongeAt M (regs .x11) tj.sponge := sponge0 (t := { tj with streamOffset := tj.streamOffset + 1 }) hT
  have hcnt := hT.count
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  have hWM : WindowsH env top M := hF.2.2.1
  have hstM : env.Static M := hF.2.1
  rv_introT hRr
  rv_symTH hp stop [192] with [hL] using [hdup tj.sponge]
  -- the queue not full
  · have hn4 : tj.sponge.nPending ≠ 4 := fun h => hc (by have := hcnt.1; rw [h] at this; exact this)
    have hb : base tj.sponge = tj.sponge := TranscriptStep.base_ne hn4
    exact hmd v _ _ ⟨xs, tj, g', Qw, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [hb]; exact hcnt.1⟩, hS, hcap, hQs, hj1, hjn, hrun, by rw [hb]; exact hT, h328, hB, hF, hv, hg⟩
  -- four scalars waited: `duplex`
  · have hn4 : tj.sponge.nPending = 4 := by
      have h := hcnt.1
      have hi := hcnt.2
      rw [hc] at h
      exact ((Proof.Transcript.ofNat_inj (by omega) (by omega)).1 h).symm
    have esp : (top + 18446744073709551456#64).toNat = top.toNat - 160 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have hQs' := C.qs
    have hT2 := TranscriptStep.nextScalar_duplex (sp := top + 18446744073709551456#64) hT
      (fun b hb => (C.bsa b hb).1) hn4 hret1_16 hret1_14
      (by simp only [GenF.Layouts.Transcript.byteSize]; rw [esp]; omega)
      (by simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize]
          rw [show (BitVec.ofNat 64 328 : Word) = 328#64 from rfl, h328, esp]; omega)
    have hk : FrameW (RdW env top (regs .x11)) M m1 := fun x hx => hret1_14 x fun h => hx (by
      simp only [StackW, esp, GenF.Layouts.Sponge.byteSize] at h
      unfold RdW
      omega)
    obtain ⟨hS', hc', hq', h328', hB', hF'⟩ := loop_keep C h2 (by omega) hk hret1_17 hS h328 hB hF
    exact hmd v _ _ ⟨xs, tj, g', Qw, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hT2.count.1⟩, hS', hc'.trans hcap, hq'.trans hQs, hj1, hjn, hrun, hT2, h328', hB', hF', hv, hg⟩

/-- **What the push leaves** (labels 97 to 107): `Pu`, from `MdL`'s facts with `k` scalars waiting in
`base tj.sponge`, through `absorb`'s stores (`TranscriptStep.nextScalar_push`). -/
theorem push_pu {env : EnvH} {live bs : List Hole} {τ : Nat} {A ret top : Word} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (C : Cx env live bs top regs m) (h2 : regs .x2 = top) {j : Nat}
    {xs : List E} {tj : Model.TState} {g' : LHeap} {Qw : Word} {v : E} {M : MachineState} {k : Nat}
    (hkk : (base tj.sponge).nPending = k) (hS : Saves ret top regs M)
    (hcap : M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j))
    (hQs : M.getMem (top + 18446744073709551472#64) = Qw) (hj1 : 1 ≤ j) (hjn : j < (regs .x12).toNat)
    (hrun : (Model.TM.nextScalars j).run t = some (xs, tj))
    (hT : TranscriptAtH env M (regs .x11) { tj with streamOffset := tj.streamOffset + 1, sponge := base tj.sponge } bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hB : Buf env live τ j g' Qw xs M)
    (hF : Frame env live top regs m M) (hv : tj.proof.stream[tj.streamOffset]? = some v)
    (hg : tj.sponge.ground = none) {R : Reg → Word}
    (hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧ R .x22 = Qw ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64 ∧ R .x26 = (Model.limbs v).1 ∧
      R .x27 = (Model.limbs v).2 ∧ R .x12 = BitVec.ofNat 64 (collectCap j)) :
    Pu env live bs τ A ret top regs m t j R
      (Proof.Transcript.pushMem M (regs .x11) k (Model.limbs v).1 (Model.limbs v).2 1#64) := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hk : k < 4 := hkk ▸ TranscriptStep.base_lt' (sponge0 hT).inv
  obtain ⟨hrun1, hT'⟩ := TranscriptStep.nextScalar_push hT (fun b hb => (C.bsa b hb).1) hv hg
  rw [hkk] at hT'
  have hFW : FrameW (RdW env top (regs .x11)) M
      (Proof.Transcript.pushMem M (regs .x11) k (Model.limbs v).1 (Model.limbs v).2 1#64) := fun y hy => by
    unfold RdW at hy
    exact pushMem_keep hAn hk (by omega)
  obtain ⟨hS', hc', hq', h328', hB', hF'⟩ :=
    loop_keep C h2 (by omega) hFW (by simp only [Proof.Transcript.pushMem, MachineState.code_setMem]) hS h328 hB hF
  exact ⟨xs, v, _, g', Qw, hR, hS', hc'.trans hcap, hq'.trans hQs, hj1, hjn,
    Model.nextScalars_snoc j hrun hrun1, hT', h328', hB', hF'⟩

set_option hygiene false in
/-- One executor run of the loop's push at slot `k` (`hkk`), its goal closed by `push_pu`. -/
local macro "ns_pushL" : tactic => `(tactic| (
  obtain ⟨hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id C
  rw [hkk] at hRr
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hcnt : M.getMem (regs .x11 + 320#64) = BitVec.ofNat 64 (base tj.sponge).nPending := hT.count.1
  rw [hkk] at hcnt
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  have hWM : WindowsH env top M := hF.2.2.1
  have hstM : env.Static M := hF.2.1
  rv_introT hRr
  rv_symTH hp stop [216]
  rw [hcnt]
  exact hpu _ _ (push_pu C h2 hkk hS hcap hQs hj1 hjn hrun hT h328 hB hF hv hg
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcap⟩)))

/-- **The loop's push at slot `k`**: from `MdL`'s facts with `k` scalars waiting, to `Pu`. -/
def PushL (k : Nat) : Prop := ∀ {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link},
  p[i]? = some (tmpl L) → ∀ {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop}
    {A ret top : Word} {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}, Cx env live bs top regs m →
    regs .x2 = top → ∀ {j : Nat} {xs : List E} {tj : Model.TState} {g' : LHeap} {Qw : Word} {v : E}
    {R : Reg → Word} {M : MachineState},
    (∀ R M, Pu env live bs τ A ret top regs m t j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩) → (base tj.sponge).nPending = k →
    (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧ R .x22 = Qw ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64 ∧ R .x26 = (Model.limbs v).1 ∧
      R .x27 = (Model.limbs v).2 ∧ R .x10 = BitVec.ofNat 64 (base tj.sponge).nPending) →
    Saves ret top regs M → M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap j) →
    M.getMem (top + 18446744073709551472#64) = Qw → 1 ≤ j → j < (regs .x12).toNat →
    (Model.TM.nextScalars j).run t = some (xs, tj) →
    TranscriptAtH env M (regs .x11) { tj with streamOffset := tj.streamOffset + 1, sponge := base tj.sponge } bs →
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) → Buf env live τ j g' Qw xs M →
    Frame env live top regs m M → tj.proof.stream[tj.streamOffset]? = some v → tj.sponge.ground = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- The loop's push at slot `0`. -/
theorem pushL0 : PushL 0 := by
  intro env p i L hp live bs τ t Q A ret top rest regs m C h2 j xs tj g' Qw v R M hpu hkk hRr hS hcap hQs hj1 hjn
    hrun hT h328 hB hF hv hg
  ns_pushL

set_option rv_sym.heap true in
/-- The loop's push at slot `1`. -/
theorem pushL1 : PushL 1 := by
  intro env p i L hp live bs τ t Q A ret top rest regs m C h2 j xs tj g' Qw v R M hpu hkk hRr hS hcap hQs hj1 hjn
    hrun hT h328 hB hF hv hg
  ns_pushL

set_option rv_sym.heap true in
/-- The loop's push at slot `2`. -/
theorem pushL2 : PushL 2 := by
  intro env p i L hp live bs τ t Q A ret top rest regs m C h2 j xs tj g' Qw v R M hpu hkk hRr hS hcap hQs hj1 hjn
    hrun hT h328 hB hF hv hg
  ns_pushL

set_option rv_sym.heap true in
/-- The loop's push at slot `3`. -/
theorem pushL3 : PushL 3 := by
  intro env p i L hp live bs τ t Q A ret top rest regs m C h2 j xs tj g' Qw v R M hpu hkk hRr hS hcap hQs hj1 hjn
    hrun hT h328 hB hF hv hg
  ns_pushL

/-- **The bounds check and the push** (labels 96 to 107), from `MdL`: one executor run per slot. -/
theorem body_push {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {A ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState} (C : Cx env live bs top regs m)
    (h2 : regs .x2 = top) {j : Nat}
    (hpu : ∀ R M, Pu env live bs τ A ret top regs m t j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩)
    {v : E} {R : Reg → Word} {M : MachineState} (hM : MdL env live bs τ A ret top regs m t j v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨xs, tj, g', Qw, hRr, hS, hcap, hQs, hj1, hjn, hrun, hT, h328, hB, hF, hv, hg⟩ := hM
  have hlt4 := TranscriptStep.base_lt' (sponge0 hT).inv
  generalize hkk : (base tj.sponge).nPending = k at hlt4
  interval_cases k
  · exact pushL0 hp C h2 hpu hkk hRr hS hcap hQs hj1 hjn hrun hT h328 hB hF hv hg
  · exact pushL1 hp C h2 hpu hkk hRr hS hcap hQs hj1 hjn hrun hT h328 hB hF hv hg
  · exact pushL2 hp C h2 hpu hkk hRr hS hcap hQs hj1 hjn hrun hT h328 hB hF hv hg
  · exact pushL3 hp C h2 hpu hkk hRr hS hcap hQs hj1 hjn hrun hT h328 hB hF hv hg

/-- **The loop's read** (labels 77 to 107): from `Hd`, `Er` where the stream is exhausted, the stop where a ground
challenge waits, else `Pu`. -/
theorem body_a {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD needA : Nat} (hdup : DuplexC env p L.duplex.idx needD)
    (habort : AbortsH env p L.panicFmt.idx needA)
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {A ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hnD : env.stackLimit.toNat + (160 + needD) ≤ top.toNat) (hnA : env.stackLimit.toNat + (160 + needA) ≤ top.toNat)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (her : ∀ R M, Er env live τ A ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 300, ret, top⟩ :: rest, R, M⟩)
    {j : Nat} (hpu : ∀ R M, Pu env live bs τ A ret top regs m t j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hH : Hd env live bs τ A ret top regs m t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ :=
  body_read hp hL habort C h2 hnA hstop her
    (fun _ _ _ hR => body_absorb hp hL hdup C h2 hnD (fun _ _ _ hM => body_push hp C h2 hpu hM) hR) hH
end Rv64mc.ProofF.Transcript.NextScalars
