/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Fin

  **The table path's return** (labels 265 to 271, then the epilogue 276 to 290): the `Vec<E>` header `(1408, P, 1408)`
  at the slot, the saved registers back. The post: the allocator with the block `(P, 16 * 1408)` added to the live
  set (`PostRel` at drift `scalerP`), and `ScalerAtH` of `Table(scaledNew r)` (`TabAt.list`, `scaledNew_eq`).

  ## Main results

  * `fin265`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 265 to the return.** -/
theorem fin265 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {re : LeanVM.Parameters.E}
    (h1 : regs .x1 = ret) (h2r : regs .x2 = top) (hpre : ScalerNewPre re live [] τ regs m0)
    (hu : 256 ≤ (regs .x13).toNat)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (scalerP regs m)
      (ScalerNewPost re live [] τ regs m r' m') m') (HeapW env live [] ScalerNewOut) ret top regs m0 r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I265 env top live τ regs m0 P (Model.limbs re) R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  obtain ⟨hB, hS, hT⟩ := hI
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨h2, hkeep, l00, l18, l10, l08, hF, hSt, hcode, hH⟩ := hS
  have hWM : WindowsH env top M := hW.after hcode
  obtain ⟨-, -, -, hal, hlo, hhi⟩ := hpre
  rw [h2r] at hlo
  unfold pro at hkeep
  generalize hS0 : regs .x10 = S at l00 hal hlo hhi
  rv_introT h2
  have hP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have eS : ∀ c : Word, c.toNat < 24 → (S + c).toNat = S.toNat + c.toNat := fun c hc => by
    rw [BitVec.toNat_add]; omega
  have hO : FrameW (ScalerNewOut regs m0) M (((M.setMem (S + 8#64) (BitVec.ofNat 64 P)).setMem S 1408#64).setMem
      (S + 16#64) 1408#64) := by
    rv_frameTH
  rv_symTH hp
  all_goals simp only [l00, l18]
  · -- the frame
    exact FrameW.trans hF hO fun a h => HeapW.out h
  · obtain ⟨g, hA, hhi⟩ := hH
    have hOut : ∀ a, ScalerNewOut regs m0 a → top.toNat ≤ a.toNat := fun a h => by
      unfold ScalerNewOut at h; rw [hS0] at h; omega
    have hsz : scalerP regs m0 = 22528 := by unfold scalerP; simp only [hu, ↓reduceIte]; rfl
    have hstop := hA.1.2.2.1.stop_le_hi (List.mem_cons_self (a := (⟨P, 22528⟩ : Hole)) (l := live))
    refine ⟨g, ⟨P, 22528⟩ :: live, allocAt_keep hA hO fun a h => ?_, ⟨fun b hb _ => List.mem_cons_of_mem _ hb,
      fun b hb hbl => ?_⟩, [⟨P, 22528⟩], rfl, fun b hb => .inl ?_, ?_⟩
    · have := hOut a h; omega
    · rcases List.mem_cons.1 hb with rfl | hb'
      · simp only [Hole.stop] at hstop ⊢; rw [hsz]; omega
      · exact absurd hb' hbl
    · rw [List.mem_singleton.1 hb]; exact hB.2.2.2
    · have hT' := hT.frame hO fun a h => .inr (by have := hOut a h; omega)
      unfold Model.Scaler.new
      simp only [hu, ↓reduceIte]
      rw [Model.scaledNewE, scaledNew_eq]
      refine ⟨1408, BitVec.ofNat 64 P, [⟨P, 22528⟩], List.replicate 1408 [], ?_, ?_, ?_, by rw [part_length],
        by decide, by rw [hP]; simp only [GenF.Layouts.E.byteSize]; omega, .inr ⟨by decide, _, rfl, hP.symm, rfl⟩,
        by rw [part_length, List.length_replicate], fun k hk _ => ⟨TabAt.list hT' (by omega) k hk,
          List.getElem_replicate ..⟩, ?_⟩
      iterate 3 rw [hS0]; rotate_left
      rotate_left
      · have e : S + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = S := by
          simp
        have n1 : S ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
        rw [e, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq]
      · have e : S + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr =
            S + 8#64 := by simp
        have n1 : S + 8#64 ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide), eS _ (by decide)]; simp)
        have n2 : S + 8#64 ≠ S := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
        rw [e, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_eq]
      · have e : S + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0 + BitVec.ofNat 64 GenF.Layouts.Vec.len =
            S + 16#64 := by simp
        rw [e, MachineState.getMem_setMem_eq, part_length]
      · rw [List.flatten_replicate_nil, List.append_nil]

end Rv64mc.ProofF.Multilinear.ScalerNew
