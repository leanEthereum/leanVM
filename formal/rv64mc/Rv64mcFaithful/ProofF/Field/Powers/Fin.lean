/-
  Rv64mcFaithful.ProofF.Field.Powers.Fin

  **The return** (labels 130 to 151): the `Vec`'s header copied from `sp + 0x20` to the slot (`VecAtH.move`), the
  saved registers back. The post: the allocator with `bufs` added to the live set (`PostRel` at drift
  `powersP count`), and `EVecAtH` of `Model.powersM` at the slot owning `bufs` (`FreshBufs`).

  ## Main results

  * `fin130`
-/

import Rv64mcFaithful.ProofF.Field.Powers.Cut

namespace Rv64mc.ProofF.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eOne eMul)
open Rv64mc.ProofF.Shared.Contracts (ClmulC powersP PowersPre PowersPost)
open Rv64mc.GenF.Verifier.Field.Powers (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 130 to the return.** -/
theorem fin130 (F : Fx env p i L needC top m0) {regs : Reg → Word} {τ : Nat}
    (h1 : regs .x1 = ret) (h2r : regs .x2 = top) (hpre : PowersPre live [] τ regs m0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (powersP (regs .x13).toNat)
      (PowersPost live [] τ regs m r' m') m') (HeapW env live [] (SlotOut GenF.Layouts.Vec.byteSize)) ret top regs m0
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (bufs : List Hole) (R : Reg → Word) (M : MachineState) (hI : I130 env top live τ regs m0 bufs R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨h2, hkeep, l68, hF, hSt, hcode, hV, ⟨g, hA, hhi⟩, hbufs⟩ := hI
  have hWM : WindowsH env top M := hW.after hcode
  obtain ⟨-, hal, hwin, hslot⟩ := hpre
  rw [h2r] at hslot
  unfold pro at hkeep
  generalize hS0 : regs .x10 = S at l68 hal hwin hslot
  simp only [GenF.Layouts.Vec.byteSize] at hslot
  have hSs : top.toNat ≤ S.toNat ∧ S.toNat + 24 ≤ 0xc0000000 ∨
      env.alloc.bottom ≤ S.toNat ∧ S.toNat + 24 ≤ env.alloc.top := by
    rcases hslot with h | ⟨b, hb, -, hb1, hb2⟩
    · exact .inl h
    · have := hA.1.2.2.1.mem (List.mem_append_right _ (List.mem_append_right bufs hb))
      rw [hA.1.1, hA.1.2.1] at this
      simp only [Hole.stop] at this hb2
      exact .inr ⟨by omega, by omega⟩
  rv_introT h2
  rv_symTH hp stop [268]
  refine total_upd .x13 (v := S) (by rv_mem; exact l68) ?_
  rv_symTH hp
  all_goals
    have eS : ∀ c : Word, c.toNat < 24 → (S + c).toNat = S.toNat + c.toNat := fun c hc => by
      rw [BitVec.toNat_add]; omega
    have hO : FrameW (SlotOut GenF.Layouts.Vec.byteSize regs m0) M
        (((M.setMem S (M.getMem (top + 0xffffffffffffff80#64))).setMem (S + 8#64)
          (M.getMem (top + 0xffffffffffffff88#64))).setMem (S + 16#64) (M.getMem (top + 0xffffffffffffff90#64))) :=
      (((FrameW.refl _ M).setMem ⟨by rw [hS0], by rw [hS0]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩).setMem
        ⟨by rw [hS0, eS _ (by decide)]; simp,
          by rw [hS0, eS _ (by decide)]; simp [GenF.Layouts.Vec.byteSize]⟩).setMem
        ⟨by rw [hS0, eS _ (by decide)]; simp, by rw [hS0, eS _ (by decide)]; simp [GenF.Layouts.Vec.byteSize]⟩
    have hbin : ∀ b ∈ bufs ++ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top :=
      fun b hb => by
      have := hA.1.2.2.1.mem (List.mem_append_right _ hb)
      rw [hA.1.1, hA.1.2.1] at this
      simp only [Hole.stop] at this
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    have hX : ∀ a, SlotOut GenF.Layouts.Vec.byteSize regs m0 a →
        top.toNat ≤ a.toNat ∨ ∃ b ∈ live, b.Mem a.toNat := fun a h => by
      unfold SlotOut at h
      rw [hS0] at h
      simp only [GenF.Layouts.Vec.byteSize] at h
      rcases hslot with h' | ⟨b, hb, -, hb1, hb2⟩
      · exact .inl (by omega)
      · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop] at hb2 ⊢; omega⟩
  · show FrameW _ m0 _
    refine FrameW.trans (hF.mono fun a h => ?_) hO fun a h => HeapW.out h
    rcases h with h | h | h | h
    exacts [.inl h, h.elim, .inr (.inr (.inl h)), .inr (.inr (.inr h))]
  · refine ⟨g, bufs ++ live, allocAt_keep' hA hO fun a h => ?_,
      ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hbl => ?_⟩, bufs, ⟨by rw [List.diff_nil],
      fun b hb => .inl (hbufs b hb).1⟩, ?_⟩
    · rcases hX a h with h' | ⟨b, hb, hm⟩
      · exact ⟨by omega, fun g' hg hm => by have := hole_free hA.1 hg hm; omega⟩
      · have := hbin b (List.mem_append_right _ hb)
        simp only [Hole.Mem, Hole.stop] at hm
        exact ⟨by omega, fun g' hg hm' => (hole_free hA.1 hg hm').2.2 b (List.mem_append_right _ hb)
          (by simp only [Hole.Mem, Hole.stop]; omega)⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact (hbufs b hb).2.1
      · exact absurd hb hbl
    · have nS : ∀ c : Word, ∀ k : Nat, c.toNat + k = 2 ^ 64 → k ≤ 160 →
          ¬ SlotOut GenF.Layouts.Vec.byteSize regs m0 (top + c) := fun c k hc hk h => by
        have ec : (top + c).toNat = top.toNat - k := by rw [BitVec.toNat_add]; omega
        rcases hX _ h with h' | ⟨b, hb, hm⟩
        · omega
        · have := hbin b (List.mem_append_right _ hb)
          simp only [Hole.Mem, Hole.stop] at hm
          omega
      have e0 : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = top + 0xffffffffffffff80#64 := by
        simp [GenF.Layouts.Vec.cap]
      have e8 : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = top + 0xffffffffffffff88#64 := by
        rw [BitVec.add_assoc]; rfl
      have e16 : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 0xffffffffffffff90#64 := by
        rw [BitVec.add_assoc]; rfl
      have hV' := EVecAtH.keep hV hO ⟨by rw [e0]; exact nS _ 128 rfl (by omega),
        by rw [e8]; exact nS _ 120 rfl (by omega), by rw [e16]; exact nS _ 112 rfl (by omega)⟩
        fun b hb x hx1 hx2 h => by
          rcases hX x h with h' | ⟨b', hb', hm⟩
          · have := hbin b (List.mem_append_left _ hb); omega
          · have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_append_left _ hb))
              (List.mem_append_right _ (List.mem_append_right _ hb')) (x := x.toNat)
              (by simp only [Hole.Mem, Hole.stop]; omega) hm
            exact (hbufs b hb).1 (this ▸ hb')
      have n08 : S ≠ S + 8#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
      have n016 : S ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
      have n816 : S + 8#64 ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide), eS _ (by decide)]; simp)
      rw [hS0]
      unfold EVecAtH PVecAtH at hV' ⊢
      refine VecAtH.move hV' ?_ ?_ ?_
      · rw [e0, show S + BitVec.ofNat 64 GenF.Layouts.Vec.cap = S by simp [GenF.Layouts.Vec.cap],
          MachineState.getMem_setMem_ne n016, MachineState.getMem_setMem_ne n08, MachineState.getMem_setMem_eq,
          hO _ (nS _ 128 rfl (by omega))]
      · rw [e8, show S + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = S + 8#64 from rfl,
          MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq, hO _ (nS _ 120 rfl (by omega))]
      · rw [e16, show S + BitVec.ofNat 64 GenF.Layouts.Vec.len = S + 16#64 from rfl,
          MachineState.getMem_setMem_eq, hO _ (nS _ 112 rfl (by omega))]

end Rv64mc.ProofF.Field.Powers
