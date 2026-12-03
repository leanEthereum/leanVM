/-
  Rv64mcFaithful.ProofF.Transcript.GrindCheck.Entry

  `grind_check`'s entry (labels 0 to 30): the prologue's saves; `Ok` at once for no bits; the nonce read from the
  stream (`Err` where it is exhausted), the offset stored past it; `absorb`'s assertion (the panic where a ground
  challenge waits); `duplex` where four scalars wait; to the cut at label 31 (`Mid`).

  ## Main results

  * `entry_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.GrindCheck.Defs

namespace Rv64mc.ProofF.Transcript.GrindCheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.Transcript.NextScalar (base sponge0 ground_word elem stream_none saves_getMem)
open Rv64mc.GenF.Verifier.Transcript.Transcript.GrindCheck (Link tmpl)

set_option maxHeartbeats 920000 in -- one executor run: labels 0 to 30 on six paths, a call
set_option rv_sym.heap true in
/-- **The entry** (labels 0 to 30): `Ok` for no bits, `Err` where the stream is exhausted, the stop where a ground
challenge waits, else to `Mid`. -/
theorem entry_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD needA : Nat} (hdup : DuplexC env p L.duplex.idx needD)
    (habort : AbortsH env p L.panicFmt.idx needA) {t : Model.TState} {bs : List Heap.Llff.Hole}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (F : Fx env top regs m t bs) (hnD : env.stackLimit.toNat + (48 + needD) ≤ top.toNat)
    (hnA : env.stackLimit.toNat + (48 + needA) ≤ top.toNat) (h1 : regs .x1 = ret) (h2 : regs .x2 = top)
    (hst : env.Static m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ grindFail (regs .x11).toNat t →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (Post env t bs) (Wr env) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hmid : ∀ v R M, Mid env ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, hQ8, hQw, hQs, -, -, -⟩ := F
  have hS0 := sponge0 hT
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hak : ∀ k, k ≤ 360 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hoff := hT.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hM1 : ∀ x : Word, (x.toNat < top.toNat - 48 ∨ top.toNat ≤ x.toNat) →
      ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
        (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
        (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).getMem x =
        m.getMem x := fun x hx => saves_getMem (by omega) hx
  have hM2 : ∀ x : Word, (x.toNat < top.toNat - 48 ∨ top.toNat ≤ x.toNat) → x ≠ regs .x10 + 336#64 →
      (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
        (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
        (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
        (regs .x10 + 336#64) (m.getMem (regs .x10 + 336#64) + 1#64)).getMem x = m.getMem x := fun x hx hne => by
    rw [MachineState.getMem_setMem_ne hne, saves_getMem (by omega) hx]
  have hA2 : ∀ k, k < 360 → (regs .x10 + BitVec.ofNat 64 k).toNat < top.toNat - 48 ∨
      top.toNat ≤ (regs .x10 + BitVec.ofNat 64 k).toNat := fun k hk => by
    have := hW.winFacts; unfold WinFacts at this; rw [hak k (by omega)]; omega
  have hne336 : ∀ k, k < 360 → k ≠ 336 → regs .x10 + BitVec.ofNat 64 k ≠ regs .x10 + 336#64 := fun k hk hk' =>
    Proof.Transcript.add_ne_add (n := 360) hAn hk (by decide) hk'
  have hKS : Keeps m (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
      (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
      (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
      (regs .x20)).setMem (regs .x10 + 336#64) (m.getMem (regs .x10 + 336#64) + 1#64)) (regs .x10) 328 :=
    fun b hb => by
      unfold InRange at hb
      refine hM2 b (by omega) (Tactic.ne_of_toNat ?_)
      rw [hak 336 (by decide)]; omega
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  have hR : regs .x1 = ret ∧ regs .x2 = top := ⟨h1, h2⟩
  rv_introT hR
  rv_symTH hp stop [62] with [hL] using [hdup t.sponge, habort]
  all_goals
    have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
  -- no bits: `Ok`, the transcript as it was
  · intro x hx
    simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize] at hx
    exact hM1 x (by omega)
  · have hb0 : (regs .x11).toNat = 0 := by rw [hc]; rfl
    show match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => _ | none => _
    rw [hb0, run_zero]
    refine ⟨rfl, ?_, rfl⟩
    have hq := hT.proof.heap
    exact TranscriptAtH.update hT (s := t.sponge) (o := t.streamOffset)
      (by rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = regs .x10 from BitVec.add_zero _]
          exact hS0.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => by
            unfold InRange at hb; exact hM1 b (by simp only [Layouts.Sponge.byteSize] at hb; omega))
      hT.stream_le ((hM1 _ (hA2 336 (by decide))).trans hoff) (hM1 _ (hA2 328 (by decide)))
      (hM1 _ (hA2 344 (by decide))) (hM1 _ (hA2 352 (by decide)))
      (fun x h1' h3 => hM1 x (by
        simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1' h3; omega))
      fun b hb x h1' h3 => hM1 x (by have := hq b hb; unfold InHeapB at this; omega)
  -- the stream exhausted: `Err`
  · intro x hx
    simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize] at hx
    exact hM1 x (by omega)
  · have hb0 : (regs .x11).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hnone := stream_none hT hc
    show match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => _ | none => _
    rw [run_none hb0 hnone]
    exact ⟨by decide, fun h => by simp [grindFail, hnone] at h⟩
  -- the nonce's loads: in the heap, 8-aligned
  all_goals
    obtain ⟨v, hv, hE, hp8, hpb, hpt, hv0, hv1⟩ := elem hT (by assumption)
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (m.getMem (m.getMem (regs .x10 + 328#64) + 8#64) + m.getMem (regs .x10 + 336#64) <<< 4 +
        8#64).toNat = (m.getMem (m.getMem (regs .x10 + 328#64) + 8#64)).toNat + 16 * t.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
  · rw [inWindow_iff, hE]; omega
  · rw [hE]; omega
  · rw [inWindow_iff, hE8]; omega
  · rw [hE8]; omega
  -- a ground challenge waits: the stop
  · exact fun h => hc_1 (BitVec.eq_of_toNat_eq (by simpa using h))
  · simp [hv]
  · rcases ground_word hS0 with h | h
    · exact absurd h.2 hc
    · exact Option.isSome_iff_ne_none.2 h.1
  -- to the cut, the queue not full
  all_goals
    have hg : t.sponge.ground = none := by
      rcases ground_word hS0 with h | h
      · exact h.1
      · rw [h.2] at hc_3; exact absurd hc_3 (by decide)
    have hF2 : FrameW (Wr env regs m) m (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
        (top + 18446744073709551568#64) (regs .x20)).setMem (regs .x10 + 336#64)
        (m.getMem (regs .x10 + 336#64) + 1#64)) := by
      rv_frameTH
  · have hn4 : t.sponge.nPending ≠ 4 := fun h => hc (by have := hS0.nPending; rw [h] at this; exact this)
    have hb : base t.sponge = t.sponge := by simp [base, hn4]
    refine hmid v _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hF2, ?_, ?_, ?_,
      ?_, ?_, ?_, hv, hg, hc_1⟩, ?_, rfl, ?_, ?_, ?_⟩
    iterate 6 (rv_mem; rfl)
    · rv_staticTH
    · simp only [MachineState.code_setMem]
    · rw [MachineState.getMem_setMem_eq, hoff, Proof.Transcript.ofNat_succ]
    · exact hM2 _ (hA2 328 (by decide)) (hne336 328 (by decide) (by decide))
    · exact hM2 _ (hA2 344 (by decide)) (hne336 344 (by decide) (by decide))
    · exact hM2 _ (hA2 352 (by decide)) (hne336 352 (by decide) (by decide))
    · rw [hb]; exact hS0.nPending
    · exact (saves_getMem (by omega) (.inl (by rw [hE]; omega))).trans hv0
    · exact (saves_getMem (by omega) (.inl (by rw [hE8]; omega))).trans hv1
    · rw [hb]; exact hS0.keep (by simp only [Layouts.Sponge.byteSize]; omega) hKS
  -- four scalars waited: `duplex`, then to the cut
  · have hn4 : t.sponge.nPending = 4 := by
      have h := hS0.nPending
      have hi := hS0.inv.2.2
      rw [show (BitVec.ofNat 64 Layouts.Sponge.n_pending : Word) = 320#64 from rfl, hc] at h
      exact ((Proof.Transcript.ofNat_inj (by omega) (by omega)).1 h).symm
    have hb : base t.sponge = t.sponge.duplex := by simp [base, hn4]
    have hD : ∀ x : Word, ¬ (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < top.toNat - 48) →
        ¬ ((regs .x10).toNat ≤ x.toNat ∧ x.toNat < (regs .x10).toNat + 328) →
        m2.getMem x = (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
          (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
          (top + 18446744073709551568#64) (regs .x20)).setMem (regs .x10 + 336#64)
          (m.getMem (regs .x10 + 336#64) + 1#64)).getMem x := fun x h1 h3 =>
      hret2_14 x (by simp only [StackW, e48, GenF.Layouts.Sponge.byteSize]; omega)
    refine hmid v _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hret2_15, ?_,
      ?_, ?_, ?_, ?_, hv, hg, hc_1⟩, ?_, rfl, ?_, ?_, ?_⟩
    · rw [hD _ (by rw [e8]; omega) (by rw [e8]; omega)]; rv_mem; rfl
    · rw [hD _ (by rw [e16]; omega) (by rw [e16]; omega)]; rv_mem; rfl
    · rw [hD _ (by rw [e24]; omega) (by rw [e24]; omega)]; rv_mem; rfl
    · rw [hD _ (by rw [e32]; omega) (by rw [e32]; omega)]; rv_mem; rfl
    · rw [hD _ (by rw [e40]; omega) (by rw [e40]; omega)]; rv_mem; rfl
    · rw [hD _ (by rw [e48]; omega) (by rw [e48]; omega)]; rv_mem; rfl
    · intro x hx
      rw [hD x (fun h => hx (by simp only [Wr, StackW, h2]; omega)) (fun h => hx (by
        simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize]; omega))]
      exact hF2 x hx
    · rw [hret2_17]; simp only [MachineState.code_setMem]
    · rw [hD _ (by rw [hak 336 (by decide)]; omega) (by rw [hak 336 (by decide)]; omega),
        MachineState.getMem_setMem_eq, hoff, Proof.Transcript.ofNat_succ]
    · rw [hD _ (by rw [hak 328 (by decide)]; omega) (by rw [hak 328 (by decide)]; omega)]
      exact hM2 _ (hA2 328 (by decide)) (hne336 328 (by decide) (by decide))
    · rw [hD _ (by rw [hak 344 (by decide)]; omega) (by rw [hak 344 (by decide)]; omega)]
      exact hM2 _ (hA2 344 (by decide)) (hne336 344 (by decide) (by decide))
    · rw [hD _ (by rw [hak 352 (by decide)]; omega) (by rw [hak 352 (by decide)]; omega)]
      exact hM2 _ (hA2 352 (by decide)) (hne336 352 (by decide) (by decide))
    · rw [hb]; exact hret2_16.nPending
    · exact (saves_getMem (by omega) (.inl (by rw [hE]; omega))).trans hv0
    · exact (saves_getMem (by omega) (.inl (by rw [hE8]; omega))).trans hv1
    · rw [hb]; exact hret2_16

end Rv64mc.ProofF.Transcript.GrindCheck
