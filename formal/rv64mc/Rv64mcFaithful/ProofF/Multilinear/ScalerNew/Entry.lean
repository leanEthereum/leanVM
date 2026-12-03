/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Entry

  **`Scaler::new`'s entry** (labels 0 to 17, and the plain path 272 to 290): the prologue; below `256` uses
  `Plain(r)` is written at the slot and the function returns with the heap as it was (`HeapPost` at the entry's live
  set, `bufs = []`); from `256` uses on, label 18 with the prologue's memory (`pro`).

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 0 to 17**: the plain path to the return, or label 18. -/
theorem entry (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {re : LeanVM.Parameters.E}
    (h1 : regs .x1 = ret) (h2r : regs .x2 = top) (hpre : ScalerNewPre re live [] τ regs m0) {g : LHeap}
    (hA : AllocAt env.alloc m0 g live) (hSt : env.Static m0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (scalerP regs m)
      (ScalerNewPost re live [] τ regs m r' m') m') (HeapW env live [] ScalerNewOut) ret top regs m0 r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (h18 : ∀ R M, 256 ≤ (regs .x13).toNat → R .x2 = top + 0xffffffffffffff30#64 →
      R .x19 = (Model.limbs re).1 →
      R .x18 = (Model.limbs re).2 → R .x10 = regs .x10 → M = pro m0 top regs →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨-, h11, h12, hal, hlo, hhi⟩ := hpre
  rw [h2r] at hlo
  simp only [GenF.Layouts.Scaler.byteSize] at hhi
  generalize hS0 : regs .x10 = S at hal hlo hhi
  have hR := And.intro h2r (And.intro h11 (And.intro h12 hS0))
  rv_introT hR
  have eS : ∀ c : Word, c.toNat < 24 → (S + c).toNat = S.toNat + c.toNat := fun c hc => by
    rw [BitVec.toNat_add]; omega
  have hOut : ∀ c : Word, c.toNat < 24 → ScalerNewOut regs m0 (S + c) := fun c hc => by
    unfold ScalerNewOut; rw [hS0, eS c hc]; simp only [GenF.Layouts.Scaler.byteSize]; omega
  have hOut0 : ScalerNewOut regs m0 S := by
    unfold ScalerNewOut; rw [hS0]; simp only [GenF.Layouts.Scaler.byteSize]; omega
  rv_symTH hp stop [36] with [hL]
  · show FrameW _ m0 _
    rv_frameTH
    all_goals unfold HeapW MayWriteH ScalerNewOut
    all_goals rw [h2r, hS0]
    all_goals simp only [GenF.Layouts.Scaler.byteSize]
    all_goals first
      | (right; left; omega)
      | (right; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · refine ⟨g, live, allocAt_keep (W := fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨
      ScalerNewOut regs m0 a) hA ?_ fun a h => ?_, PostRel.refl _ _ _ _, [], by simp, by simp, ?_⟩
    · rv_frameTH
    · rcases h with h | h
      · omega
      · unfold ScalerNewOut at h; rw [hS0] at h; omega
    · have hn : ¬ 256 ≤ (regs .x13).toNat := by rw [BitVec.le_def] at hc; simp at hc; omega
      unfold Model.Scaler.new
      simp only [hn, ↓reduceIte]
      rw [hS0]
      have n16 : S ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
      have n8 : S ≠ S + 8#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
      have n816 : S + 8#64 ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide), eS _ (by decide)]; simp)
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [show S + BitVec.ofNat 64 GenF.Layouts.Scaler.tagOffset = S by simp, MachineState.getMem_setMem_ne n16,
          MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
      · rw [show S + BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.f0 + BitVec.ofNat 64 GenF.Layouts.E.c0 = S + 8#64
          by simp, MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]
      · rw [show S + BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.f0 + BitVec.ofNat 64 GenF.Layouts.E.c1 = S + 16#64
          by rw [BitVec.add_assoc]; rfl, MachineState.getMem_setMem_eq]
  · exact h18 _ _ (by rw [BitVec.lt_def] at hc; simp at hc; omega) rfl rfl rfl (by rw [Tactic.rf_get_x10, hS0])
      rfl

end Rv64mc.ProofF.Multilinear.ScalerNew
