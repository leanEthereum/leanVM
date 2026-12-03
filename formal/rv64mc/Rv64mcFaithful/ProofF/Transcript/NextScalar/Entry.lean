/-
  Rv64mcFaithful.ProofF.Transcript.NextScalar.Entry

  `next_scalar`'s entry (labels 0 to 30): the prologue's saves, `next` (the stream's scalar at the offset, the
  offset stored past it, or `Err` where the stream is exhausted), `absorb`'s assertion (the panic where a ground
  challenge waits), and `duplex` where four scalars wait; to the cut at label 31 (`Mid`).

  ## Main results

  * `entry_a`, `entry_b`, `entry_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalar.Defs

namespace Rv64mc.ProofF.Transcript.NextScalar

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt ResultEAt)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalar (Link tmpl)

set_option maxHeartbeats 1000000 in -- one executor run: labels 0 to 19 on four paths
set_option rv_sym.heap true in
/-- **`next`** (labels 0 to 19): `Err` where the stream is exhausted, the stop where a ground challenge waits,
else to `Read`. -/
theorem entry_a {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA : Nat} (habort : AbortsH env p L.panicFmt.idx needA) {t : Model.TState}
    {bs : List Heap.Llff.Hole} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (F : Fx env top regs m t bs)
    (hnA : env.stackLimit.toNat + (48 + needA) ≤ top.toNat) (h1 : regs .x1 = ret) (h2 : regs .x2 = top)
    (hst : env.Static m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ nextScalarFail t → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (Post env t bs) (Wr env) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hread : ∀ v R M, Read env ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, hS8, hSw, hSs, -, hQ8, hQw, hQs, -, -, -⟩ := F
  have hS0 := sponge0 hT
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hak : ∀ k, k ≤ 360 → (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hoff := hT.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hM2 : ∀ x : Word, (x.toNat < top.toNat - 48 ∨ top.toNat ≤ x.toNat) → x ≠ regs .x11 + 336#64 →
      (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
        (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
        (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
        (regs .x11 + 336#64) (m.getMem (regs .x11 + 336#64) + 1#64)).getMem x = m.getMem x := fun x hx hne => by
    rw [MachineState.getMem_setMem_ne hne, saves_getMem (by omega) hx]
  have hA2 : ∀ k, k < 360 → (regs .x11 + BitVec.ofNat 64 k).toNat < top.toNat - 48 ∨
      top.toNat ≤ (regs .x11 + BitVec.ofNat 64 k).toNat := fun k hk => by
    have := hW.winFacts; unfold WinFacts at this; rw [hak k (by omega)]; omega
  have hx10 : ∀ k, k ≤ 24 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk => by
    have := hW.winFacts; unfold WinFacts at this; exact toNat_add_ofNat (by omega)
  have hne336 : ∀ k, k < 360 → k ≠ 336 → regs .x11 + BitVec.ofNat 64 k ≠ regs .x11 + 336#64 := fun k hk hk' =>
    Proof.Transcript.add_ne_add (n := 360) hAn hk (by decide) hk'
  have hKS : Keeps m (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
      (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
      (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
      (regs .x20)).setMem (regs .x11 + 336#64) (m.getMem (regs .x11 + 336#64) + 1#64)) (regs .x11) 328 :=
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
  rv_symTH hp stop [40] with [hL] using [habort]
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
  -- the stream exhausted: `Err`
  · intro x hx
    simp only [Wr, StackW, h2, GenF.Layouts.ResultE.byteSize, GenF.Layouts.Transcript.byteSize] at hx
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hx10 8 (by decide)]; omega)),
      saves_getMem (by omega) (by omega)]
  · have hnone := stream_none hT hc
    show match Model.TM.nextScalar.run t with
      | some (v, t') => _ | none => _
    rw [run_none hnone]
    refine ⟨⟨?_, ?_⟩, ?_, fun h => by simp [nextScalarFail, hnone] at h⟩
    · simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag]
      rw [BitVec.add_zero, MachineState.getMem_setMem_eq]
    · simp only [Layouts.ResultE.Err.f0]
      rw [MachineState.getMem_setMem_ne (Proof.Transcript.ne_add_self (n := 24) (by omega) (by decide)
        (by decide)).symm]
      rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, MachineState.getMem_setMem_eq]; decide
    · unfold ErrWordOk
      simp only [GenF.Layouts.ResultE.Err.f0]
      rw [MachineState.getMem_setMem_ne (Proof.Transcript.ne_add_self (n := 24) (by omega) (by decide)
        (by decide)).symm]
      rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, MachineState.getMem_setMem_eq]; decide
  -- the element's loads: in the heap, 8-aligned
  all_goals
    obtain ⟨v, hv, hE, hp8, hpb, hpt, hv0, hv1⟩ := elem hT (by assumption)
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (m.getMem (m.getMem (regs .x11 + 328#64) + 8#64) + m.getMem (regs .x11 + 336#64) <<< 4 +
        8#64).toNat = (m.getMem (m.getMem (regs .x11 + 328#64) + 8#64)).toNat + 16 * t.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
  · rw [inWindow_iff, hE]; omega
  · rw [hE]; omega
  · rw [inWindow_iff, hE8]; omega
  · rw [hE8]; omega
  -- a ground challenge waits: the stop
  · simp [hv]
  · rcases ground_word hS0 with h | h
    · exact absurd h.2 hc
    · exact Option.isSome_iff_ne_none.2 h.1
  -- to the cut after `next`
  · have hg : t.sponge.ground = none := by
      rcases ground_word hS0 with h | h
      · exact h.1
      · exact absurd (h.2.symm.trans hc) (by decide)
    refine hread v _ _ ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, hv, hg⟩
    · exact (saves_getMem (by omega) (.inl (by rw [hE]; omega))).trans hv0
    · exact (saves_getMem (by omega) (.inl (by rw [hE8]; omega))).trans hv1
    iterate 6 (rv_mem; rfl)
    · rv_frameTH
    · rv_staticTH
    · simp only [MachineState.code_setMem]
    · exact hS0.keep (by simp only [Layouts.Sponge.byteSize]; omega) hKS
    · rw [MachineState.getMem_setMem_eq, hoff, Proof.Transcript.ofNat_succ]
    · exact hM2 _ (hA2 328 (by decide)) (hne336 328 (by decide) (by decide))
    · exact hM2 _ (hA2 344 (by decide)) (hne336 344 (by decide) (by decide))
    · exact hM2 _ (hA2 352 (by decide)) (hne336 352 (by decide) (by decide))

set_option rv_sym.heap true in
/-- **`absorb` up to its push** (labels 20 to 30): `duplex` where four scalars wait; to `Mid`. -/
theorem entry_b {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD : Nat} (hdup : DuplexC env p L.duplex.idx needD) {t : Model.TState}
    {bs : List Heap.Llff.Hole} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (F : Fx env top regs m t bs) (h2 : regs .x2 = top)
    (hnD : env.stackLimit.toNat + (48 + needD) ≤ top.toNat)
    (hmid : ∀ v R M, Mid env ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩)
    {v : E} {R : Reg → Word} {M : MachineState} (hR : Read env ret top regs m t v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, -, -, -, -, -, -⟩ := id F
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hak : ∀ k, k ≤ 360 → (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  unfold Read at hR
  rv_introT hR
  rv_symTH hp stop [62] with [hL] using [hdup t.sponge]
  -- the queue not full
  · have hn4 : t.sponge.nPending ≠ 4 := fun h => hc (by have := hR_22.nPending; rw [h] at this; exact this)
    have hb : base t.sponge = t.sponge := by simp [base, hn4]
    refine hmid v _ _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hR_13, hR_14, hR_15,
      hR_16, hR_17, hR_18, hR_19, hR_20, hR_21, (by rw [hb]; exact hR_22), hR_23, hR_24, hR_25, hR_26, hR_27, hR_28⟩
    rw [hb]; exact hR_22.nPending
  -- four scalars waited: `duplex`
  · have hn4 : t.sponge.nPending = 4 := by
      have h := hR_22.nPending
      have hi := hR_22.inv.2.2
      rw [show (BitVec.ofNat 64 Layouts.Sponge.n_pending : Word) = 320#64 from rfl, hc] at h
      exact ((Proof.Transcript.ofNat_inj (by omega) (by omega)).1 h).symm
    have hb : base t.sponge = t.sponge.duplex := by simp [base, hn4]
    have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have hD : ∀ x : Word, ¬ (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < top.toNat - 48) →
        ¬ ((regs .x11).toNat ≤ x.toNat ∧ x.toNat < (regs .x11).toNat + 328) → m1.getMem x = M.getMem x :=
      fun x h1 h3 => hret1_14 x (by simp only [StackW, e48, GenF.Layouts.Sponge.byteSize]; omega)
    have hs : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → m1.getMem (top + c) = M.getMem (top + c) := fun c hc' => by
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
        rw [BitVec.toNat_add]; have := c.isLt; omega
      exact hD _ (by rw [e]; omega) (by rw [e]; omega)
    have hw : ∀ j, 328 ≤ j → j < 360 →
        m1.getMem (regs .x11 + BitVec.ofNat 64 j) = M.getMem (regs .x11 + BitVec.ofNat 64 j) := fun j h1 h3 =>
      hD _ (by rw [hak j (by omega)]; omega) (by rw [hak j (by omega)]; omega)
    refine hmid v _ _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (hs _ (by decide)).trans hR_13, (hs _ (by decide)).trans hR_14, (hs _ (by decide)).trans hR_15,
      (hs _ (by decide)).trans hR_16, (hs _ (by decide)).trans hR_17, (hs _ (by decide)).trans hR_18,
      fun x hx => ?_, hret1_15, ?_, (by rw [hb]; exact hret1_16), (hw 336 (by decide) (by decide)).trans hR_23,
      (hw 328 (by decide) (by decide)).trans hR_24, (hw 344 (by decide) (by decide)).trans hR_25,
      (hw 352 (by decide) (by decide)).trans hR_26, hR_27, hR_28⟩
    · rw [hb]; exact hret1_16.nPending
    · simp only [Wr, StackW, h2, GenF.Layouts.ResultE.byteSize, GenF.Layouts.Transcript.byteSize] at hx
      rw [hD x (by omega) (by omega)]
      exact hR_19 x (by simp only [Wr, StackW, h2, GenF.Layouts.ResultE.byteSize,
        GenF.Layouts.Transcript.byteSize]; omega)
    · rw [hret1_17]; exact hR_21

/-- **The entry** (labels 0 to 30): `Err` where the stream is exhausted, the stop where a ground challenge waits,
else to `Mid`. -/
theorem entry_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD needA : Nat} (hdup : DuplexC env p L.duplex.idx needD)
    (habort : AbortsH env p L.panicFmt.idx needA) {t : Model.TState} {bs : List Heap.Llff.Hole}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (F : Fx env top regs m t bs) (hnD : env.stackLimit.toNat + (48 + needD) ≤ top.toNat)
    (hnA : env.stackLimit.toNat + (48 + needA) ≤ top.toNat) (h1 : regs .x1 = ret) (h2 : regs .x2 = top)
    (hst : env.Static m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ nextScalarFail t → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (Post env t bs) (Wr env) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hmid : ∀ v R M, Mid env ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ :=
  entry_a hp hL habort F hnA h1 h2 hst hstop hk fun _ _ _ hR => entry_b hp hL hdup F h2 hnD hmid hR

end Rv64mc.ProofF.Transcript.NextScalar
