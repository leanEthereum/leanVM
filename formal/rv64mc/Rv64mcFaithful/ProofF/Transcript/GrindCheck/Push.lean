/-
  Rv64mcFaithful.ProofF.Transcript.GrindCheck.Push

  `grind_check`'s `absorb_nonce` (labels 31 to 45): the nonce pushed with `DS_POW_NONCE` into slot `n` of the sponge
  `base t.sponge` (`n < 4`, one executor run per `n`), then `duplex`; to the cut at label 46 (`Tail`).

  ## Main results

  * `push_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.GrindCheck.Defs

namespace Rv64mc.ProofF.Transcript.GrindCheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.Transcript.NextScalar (base base_lt sponge0)
open Rv64mc.GenF.Verifier.Transcript.Transcript.GrindCheck (Link tmpl)

set_option maxHeartbeats 500000 in -- four executor runs: labels 31 to 45, a call each
set_option rv_sym.heap true in
/-- **`absorb_nonce`** (labels 31 to 45), from the cut at label 31 to the one after its permutation. -/
theorem push_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD : Nat} (hdup : DuplexC env p L.duplex.idx needD) {t : Model.TState}
    {bs : List Heap.Llff.Hole} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (F : Fx env top regs m t bs) (h2 : regs .x2 = top)
    (hnD : env.stackLimit.toNat + (48 + needD) ≤ top.toNat) {v : E}
    (htail : ∀ R M, Tail env ret top regs m t v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hM : Mid env ret top regs m t v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, -, -⟩ := id F
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  have hlt4 := base_lt (sponge0 hT).inv
  unfold Mid Kept at hM
  generalize hkk : (base t.sponge).nPending = k at hM hlt4
  interval_cases k
  all_goals
    rv_introT hM
    rv_symTH hp stop [92] with [hL] using [hdup ((base t.sponge).push (v, 4#64))]
  all_goals
    have hAn := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hAn
    have hak : ∀ j, j ≤ 360 → (regs .x10 + BitVec.ofNat 64 j).toNat = (regs .x10).toNat + j := fun j hj =>
      toNat_add_ofNat (by omega)
    have hcnt : M.getMem (regs .x10 + 320#64) = BitVec.ofNat 64 (base t.sponge).nPending := hM_31.nPending
    rw [hkk] at hcnt
  -- `duplex`'s precondition: the nonce pushed
  all_goals try
    rw [hcnt]
    have hP := hM_31.push (by omega) (by omega) v 4#64
    rw [hkk] at hP
    exact hP
  -- after `duplex`: to the cut
  all_goals
    have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    have hR1 : ∀ x : Word, ¬ (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < top.toNat - 48) →
        ¬ ((regs .x10).toNat ≤ x.toNat ∧ x.toNat < (regs .x10).toNat + 328) → m1.getMem x = M.getMem x :=
      fun x h1 h3 => by
        rw [hret1_14 x (by simp only [StackW, e48, GenF.Layouts.Sponge.byteSize]; omega)]
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp (disch := omega) only [hak]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp (disch := omega) only [hak]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp (disch := omega) only [hak]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp (disch := omega) only [hak]; omega))]
    have hs : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → m1.getMem (top + c) = M.getMem (top + c) := fun c hc => by
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
        rw [BitVec.toNat_add]; have := c.isLt; omega
      exact hR1 _ (by rw [e]; omega) (by rw [e]; omega)
    have hw : ∀ j, 328 ≤ j → j < 360 →
        m1.getMem (regs .x10 + BitVec.ofNat 64 j) = M.getMem (regs .x10 + BitVec.ofNat 64 j) := fun j h1 h3 =>
      hR1 _ (by rw [hak j (by omega)]; omega) (by rw [hak j (by omega)]; omega)
    refine htail _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (hs _ (by decide)).trans hM_11, (hs _ (by decide)).trans hM_12, (hs _ (by decide)).trans hM_13,
      (hs _ (by decide)).trans hM_14, (hs _ (by decide)).trans hM_15, (hs _ (by decide)).trans hM_16,
      fun x hx => ?_, hret1_15, ?_, (hw 336 (by decide) (by decide)).trans hM_20,
      (hw 328 (by decide) (by decide)).trans hM_21, (hw 344 (by decide) (by decide)).trans hM_22,
      (hw 352 (by decide) (by decide)).trans hM_23, hM_24, hM_25, hM_26⟩, hret1_16⟩
    · simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize] at hx
      rw [hR1 x (by omega) (by omega)]
      exact hM_17 x (by simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize]; omega)
    · rw [hret1_17]; simp only [MachineState.code_setMem]; exact hM_19

end Rv64mc.ProofF.Transcript.GrindCheck
