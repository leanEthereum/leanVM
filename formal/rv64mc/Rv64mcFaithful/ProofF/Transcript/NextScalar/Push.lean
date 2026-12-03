/-
  Rv64mcFaithful.ProofF.Transcript.NextScalar.Push

  `next_scalar`'s tail (labels 31 to 60): `absorb`'s push of the scalar with `DS_OBSERVE` into slot `k` of the
  sponge `base t.sponge` (`k < 4`, one executor run per `k`), `Ok(v)` in the slot, the epilogue; the transcript is the
  Model's (`run_some`, `SpongeAt.push`, `TranscriptAtH.update`), by the words the stores leave (`tail_post`).

  ## Main results

  * `tailMem`, `tail_post`, `push_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalar.Defs

namespace Rv64mc.ProofF.Transcript.NextScalar

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt ResultEAt)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalar (Link tmpl)

/-- **The memory after the tail's stores**: `absorb`'s push into slot `k` (`Proof.Transcript.pushMem`), then
`Ok(c0, c1)` in the result slot at `s`. -/
abbrev tailMem (M : MachineState) (a s : Word) (k : Nat) (c0 c1 : Word) : MachineState :=
  (((Proof.Transcript.pushMem M a k c0 c1 1#64).setMem (s + 8#64) c0).setMem (s + 16#64) c1).setMem s 0#64

/-- **The tail's postcondition**, by the words the stores leave: the frame over the contract's write set, and
`Ok(v)` with the Model's transcript. -/
theorem tail_post {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    {bs : List Heap.Llff.Hole} (F : Fx env top regs m t bs) (h2 : regs .x2 = top) {v : E} {M : MachineState}
    {k : Nat} (hFr : ∀ x, ¬ Wr env regs m x → M.getMem x = m.getMem x)
    (hS : SpongeAt M (regs .x11) (base t.sponge)) (hkk : (base t.sponge).nPending = k)
    (h336 : M.getMem (regs .x11 + 336#64) = BitVec.ofNat 64 (t.streamOffset + 1))
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64))
    (h344 : M.getMem (regs .x11 + 344#64) = m.getMem (regs .x11 + 344#64))
    (h352 : M.getMem (regs .x11 + 352#64) = m.getMem (regs .x11 + 352#64))
    (hv : t.proof.stream[t.streamOffset]? = some v) (hg : t.sponge.ground = none) :
    (∀ x, ¬ Wr env regs m x →
      (tailMem M (regs .x11) (regs .x10) k (Model.limbs v).1 (Model.limbs v).2).getMem x = m.getMem x) ∧
    ∀ r', Post env t bs regs m r' (tailMem M (regs .x11) (regs .x10) k (Model.limbs v).1 (Model.limbs v).2) := by
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, hS8, hSw, hSs, hSA, -, -, hQs, hQSA, hQA, hbsa⟩ := F
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hk4 : k < 4 := hkk ▸ base_lt (sponge0 hT).inv
  have hlt := (List.getElem?_eq_some_iff.1 hv).1
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hak : ∀ j, j ≤ 360 → (regs .x11 + BitVec.ofNat 64 j).toNat = (regs .x11).toNat + j := fun j hj =>
    toNat_add_ofNat (by omega)
  have hsk : ∀ j, j ≤ 24 → (regs .x10 + BitVec.ofNat 64 j).toNat = (regs .x10).toNat + j := fun j hj =>
    toNat_add_ofNat (by omega)
  -- through the result's three stores, off the result slot
  have hslot : ∀ x : Word, (x.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ x.toNat) →
      (tailMem M (regs .x11) (regs .x10) k (Model.limbs v).1 (Model.limbs v).2).getMem x =
        (Proof.Transcript.pushMem M (regs .x11) k (Model.limbs v).1 (Model.limbs v).2 1#64).getMem x :=
    fun x hx => by
      have e8 := hsk 8 (by decide)
      have e16 := hsk 16 (by decide)
      unfold tailMem
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  -- through `absorb`'s four stores, off the slot and the count
  have hpush : ∀ x : Word, (x.toNat < (regs .x11).toNat + 24 * k + 224 ∨
      (regs .x11).toNat + 24 * k + 248 ≤ x.toNat) → x ≠ regs .x11 + 320#64 →
      (Proof.Transcript.pushMem M (regs .x11) k (Model.limbs v).1 (Model.limbs v).2 1#64).getMem x = M.getMem x :=
    fun x hx hx' => by
      simp only [Proof.Transcript.pushMem]
      rw [MachineState.getMem_setMem_ne hx',
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak _ (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak _ (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak _ (by omega)]; omega))]
  have hout : ∀ x, ¬ Wr env regs m x →
      (tailMem M (regs .x11) (regs .x10) k (Model.limbs v).1 (Model.limbs v).2).getMem x = m.getMem x :=
    fun x hx => by
      simp only [Wr, StackW, h2, GenF.Layouts.ResultE.byteSize, GenF.Layouts.Transcript.byteSize] at hx
      rw [hslot x (by omega), hpush x (by omega) (Tactic.ne_of_toNat (by rw [hak 320 (by decide)]; omega))]
      exact hFr x (by simp only [Wr, StackW, h2, GenF.Layouts.ResultE.byteSize,
        GenF.Layouts.Transcript.byteSize]; omega)
  -- a transcript word past the sponge
  have hword : ∀ j, 328 ≤ j → j < 360 →
      (tailMem M (regs .x11) (regs .x10) k (Model.limbs v).1 (Model.limbs v).2).getMem
        (regs .x11 + BitVec.ofNat 64 j) = M.getMem (regs .x11 + BitVec.ofNat 64 j) := fun j hj hj' => by
    rw [hslot _ (by rw [hak j (by omega)]; omega),
      hpush _ (by rw [hak j (by omega)]; omega) (Proof.Transcript.add_ne_add (n := 360) hAn (by omega) (by decide)
        (by omega))]
  refine ⟨hout, fun r' => ?_⟩
  show match Model.TM.nextScalar.run t with
    | some (v, t') => _ | none => _
  rw [run_some hv hg]
  have hpa : (tailMem M (regs .x11) (regs .x10) k (Model.limbs v).1 (Model.limbs v).2).getMem
      (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) =
      m.getMem (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) := (hword 328 le_rfl (by decide)).trans h328
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hpa⟩
  · simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, BitVec.add_zero]
    exact MachineState.getMem_setMem_eq
  · simp only [Layouts.ResultE.Ok.f0, Layouts.E.c0, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (Proof.Transcript.ne_add_self (n := 24) (by omega) (by decide)
      (by decide)).symm, MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add (n := 24) (by omega)
      (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · simp only [Layouts.ResultE.Ok.f0, Layouts.E.c1, Proof.Transcript.add_ofNat_lit]
    rw [MachineState.getMem_setMem_ne (Proof.Transcript.ne_add_self (n := 24) (by omega) (by decide)
      (by decide)).symm]
    exact MachineState.getMem_setMem_eq
  · have hS' := hS.push (by omega) (by omega) v 1#64
    rw [hkk] at hS'
    refine TranscriptAtH.update hT ?_ (by omega) ?_ hpa ?_ ?_ ?_ ?_
    · rw [show regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = regs .x11 from BitVec.add_zero _]
      exact hS'.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => by
        unfold InRange at hb; simp only [Layouts.Sponge.byteSize] at hb; exact hslot b (by omega)
    · exact (hword 336 (by decide) (by decide)).trans h336
    · exact (hword 344 (by decide) (by decide)).trans h344
    · exact (hword 352 (by decide) (by decide)).trans h352
    · intro x h1 h3
      simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1 h3
      exact hout x (by simp only [Wr, StackW, h2, GenF.Layouts.ResultE.byteSize,
        GenF.Layouts.Transcript.byteSize]; omega)
    · intro b hb x h1 h3
      obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
      have hba := hbsa b hb
      exact hout x (by simp only [Wr, StackW, h2, GenF.Layouts.ResultE.byteSize,
        GenF.Layouts.Transcript.byteSize]; omega)

set_option hygiene false in
/-- One executor run of the tail at slot `k` (`hkk`), its two goals closed by `tail_post`. -/
local macro "ns_push" : tactic => `(tactic| (
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, hS8, hSw, hSs, -, -, -, -, -, -, -⟩ := id F
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  unfold Mid at hM
  rw [hkk] at hM
  rv_introT hM
  rv_symTH hp
  all_goals
    have hcnt : M.getMem (regs .x11 + 320#64) = BitVec.ofNat 64 (base t.sponge).nPending := hM_24.nPending
    rw [hkk] at hcnt
    rw [hcnt]
    have htp := tail_post F h2 hM_21 hM_24 hkk hM_25 hM_26 hM_27 hM_28 hM_29 hM_30
  · exact htp.1
  · have hq := htp.2 R
    dsimp only [Post] at hq
    rw [run_some hM_29 hM_30] at hq ⊢
    exact ⟨hq.1, hq.2.1, hM_26⟩))

/-- **The tail at slot `k`**: from the cut at label 31 with `k` scalars waiting, to the contract's return. -/
def PushAt (k : Nat) : Prop := ∀ {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link},
  p[i]? = some (tmpl L) → ∀ {t : Model.TState} {bs : List Heap.Llff.Hole} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}, Fx env top regs m t bs →
    regs .x2 = top →
    (∀ r' m', HoldsTH.post env (Post env t bs) (Wr env) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) → (base t.sponge).nPending = k →
    ∀ {v : E} {R : Reg → Word} {M : MachineState}, Mid env ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩

set_option maxHeartbeats 730000 in -- one executor run: labels 31 to 60, its post by `tail_post`
set_option rv_sym.heap true in
/-- The tail at slot `0`. -/
theorem push0 : PushAt 0 := by intro env p i L hp t bs Q ret top rest regs m F h2 hk hkk v R M hM; ns_push

set_option maxHeartbeats 660000 in -- one executor run: labels 31 to 60, its post by `tail_post`
set_option rv_sym.heap true in
/-- The tail at slot `1`. -/
theorem push1 : PushAt 1 := by intro env p i L hp t bs Q ret top rest regs m F h2 hk hkk v R M hM; ns_push

set_option maxHeartbeats 660000 in -- one executor run: labels 31 to 60, its post by `tail_post`
set_option rv_sym.heap true in
/-- The tail at slot `2`. -/
theorem push2 : PushAt 2 := by intro env p i L hp t bs Q ret top rest regs m F h2 hk hkk v R M hM; ns_push

set_option maxHeartbeats 660000 in -- one executor run: labels 31 to 60, its post by `tail_post`
set_option rv_sym.heap true in
/-- The tail at slot `3`. -/
theorem push3 : PushAt 3 := by intro env p i L hp t bs Q ret top rest regs m F h2 hk hkk v R M hM; ns_push

/-- **The push and the return** (labels 31 to 60), from the cut: one executor run per slot. -/
theorem push_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {t : Model.TState} {bs : List Heap.Llff.Hole}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (F : Fx env top regs m t bs) (h2 : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env (Post env t bs) (Wr env) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {v : E} {R : Reg → Word} {M : MachineState} (hM : Mid env ret top regs m t v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  have hlt4 := base_lt (sponge0 F.tr).inv
  generalize hkk : (base t.sponge).nPending = k at hlt4
  interval_cases k
  · exact push0 hp F h2 hk hkk hM
  · exact push1 hp F h2 hk hkk hM
  · exact push2 hp F h2 hk hkk hM
  · exact push3 hp F h2 hk hkk hM

end Rv64mc.ProofF.Transcript.NextScalar
