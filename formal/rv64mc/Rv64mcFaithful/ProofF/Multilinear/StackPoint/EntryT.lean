/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint.EntryT

  **The allocation** (labels 27 to 54, and 93, 94): the inlined `GlobalAlloc::alloc` of `16 d` bytes
  (`allocate_first_fit` through its site contract `AffSpecT.site`, `halt` on `Err`, `used` raised), the loop's
  registers, to label 55 with nothing written (`I55` at `0`). The run stops only where the allocation fails, so without
  room for `stackPointP n d` (`galloc_none_not_room`).

  ## Main results

  * `entryT`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Cut

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.ProofF.Shared.Contracts (stackPointP)
open Rv64mc.ProofF.Multilinear.EqAbove (sel shift_amt)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The allocation** (labels 27 to 54, 93, 94). -/
theorem entryT (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {stackLog : Nat} (h2r : regs .x2 = top) {g : LHeap} (hA : AllocAt env.alloc m0 g live)
    (hτ : g.list.hi ≤ τ) (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (stackPointP pt.length (stackLog - pl.variableCount)) regs m0 r'
      m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h55 : ∀ P R M, I55 env L top live τ pl stackLog regs m0 P 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (hd0 : 0 < stackLog - pl.variableCount) (hd : stackLog - pl.variableCount < 2 ^ 59)
    (h2 : R .x2 = top + 0xffffffffffffff90#64) (h19 : R .x19 = BitVec.ofNat 64 pl.variableCount)
    (h21 : R .x21 = pl.index) (h9 : R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (h18 : R .x18 = BitVec.ofNat 64 (stackLog - pl.variableCount))
    (h14 : R .x14 = BitVec.ofNat 64 (stackLog - pl.variableCount) <<< 4) (h10 : R .x10 = regs .x10)
    (h12 : R .x12 = regs .x12) (h13 : R .x13 = regs .x13) (hsv : Sv regs R) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, pro m0 top regs⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hA8 := F.hA
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.1
  obtain ⟨i1, -, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := live) hτ eA
  have hH := F.hH
  have hM1 : AllocAt env.alloc (pro m0 top regs) g live :=
    allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
      (by unfold pro; rv_frameTH) fun a h => ⟨by omega, by omega⟩
  have hA' := AllocAtS.intro hM1
  have hdn : (BitVec.ofNat 64 (stackLog - pl.variableCount)).toNat = stackLog - pl.variableCount := by
    rw [BitVec.toNat_ofNat]; omega
  have hsz : (BitVec.ofNat 64 (stackLog - pl.variableCount) <<< 4).toNat = 16 * (stackLog - pl.variableCount) := by
    rw [Shared.shl4 (by rw [hdn]; omega), hdn]
  have hWp : WindowsH env top (pro m0 top regs) := hW.after (by simp [pro])
  have hStp : env.Static (pro m0 top regs) := by
    unfold pro
    rv_staticTH
  have e90 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have e98 : (top + 0xffffffffffffff98#64).toNat = (top + 0xffffffffffffff90#64).toNat + 8 := by
    rw [toNat_neg (k := 104) rfl (by omega), e90]; omega
  have ea0 : (top + 0xffffffffffffffa0#64).toNat = (top + 0xffffffffffffff90#64).toNat + 16 := by
    rw [toNat_neg (k := 96) rfl (by omega), e90]; omega
  have hP := stackPointP_ge pt.length (stackLog - pl.variableCount)
  rw [allocP_pos hd0] at hP
  have hla := le_alignSize (16 * (stackLog - pl.variableCount))
  have hR := And.intro h2 (And.intro h19 (And.intro h21 (And.intro h9 (And.intro h18
    (And.intro h14 (And.intro h10 (And.intro h12 h13)))))))
  rv_introT hR
  rv_symTH hp stop [110, 126] with [hL] using [ha, hH]
  · intro hr
    have hn := AffErr.of_eq hret1_16 e98 hc
    rw [hsz] at hn
    exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn (by unfold Room at hr ⊢; omega)
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e98 hc_1
    rw [hsz] at hN
    have hq := hN.ptr (top + 0xffffffffffffff90#64) rfl
    have hD := hN.done (top + 0xffffffffffffffa0#64) ea0
    have hq64 : q + 16 < 2 ^ 64 := by have := hD.hi; omega
    have hP18 : m1.getMem (top + 0xffffffffffffff90#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
    have hF1 : FrameW (StepW env live top) m0
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffffa0#64))) := by
      have f1 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (pro m0 top regs) := by
        unfold pro; rv_frameTH
      have g1 : FrameW (fun a => StepW env live (top + 0xffffffffffffff90#64) a ∨ a = top + 0xffffffffffffff90#64 ∨
          a = top + 0xffffffffffffff90#64 + 8 ∨ a = top + 0xffffffffffffff90#64 + 16) (pro m0 top regs) m1 := hret1_14
      have f1' : FrameW (StepW env live top) m0 (pro m0 top regs) := f1.mono fun a h => StepW.stack h.1 h.2
      have f2 : FrameW (StepW env live top) m0 m1 := by
        refine FrameW.trans f1' g1 fun a ha => ?_
        rcases ha with h | h | h | h
        · rcases h with h | h | h | h
          · exact StepW.stack h.1 (by omega)
          · exact h.elim
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · subst h; exact StepW.stack (by rw [e90]; omega) (by rw [e90]; omega)
        all_goals
          subst h
          exact StepW.stack (by rw [BitVec.toNat_add, e90]; simp; omega) (by rw [BitVec.toNat_add, e90]; simp; omega)
      exact f2.setMem (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (StepW.static (by rw [eA]) (by rw [eA]; omega))
    have hkeep : ∀ a, top + 0xffffffffffffffb0#64 ≤ a → a.toNat < top.toNat →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffffa0#64))).getMem a = (pro m0 top regs).getMem a := fun a ha _ => by
      rw [BitVec.le_def, toNat_neg (k := 80) rfl (by omega)] at ha
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega)), hret1_14 a fun h => ?_]
      rcases h with h | h | h | h
      · rcases h with h | h | h | h
        · omega
        · exact h
        · omega
        · omega
      · subst h; rw [e90] at ha; omega
      all_goals
        subst h
        rw [BitVec.toNat_add, e90] at ha; simp at ha; omega
    refine h55 q _ _ ⟨hd0, hd, ⟨hD.lo, hD.hi, hD.al8, hD.fresh⟩, ⟨g', hD.mem, hD.top⟩,
      ⟨rfl, rfl, rfl, rfl, hsv, hkeep, hF1.mono fun a h => by unfold HeapW; rw [h2r]; exact h,
        by rv_staticTH, by rw [MachineState.code_setMem, hret1_17]; simp [pro]⟩,
      by simp only [Tactic.rf]; rw [hP18], rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; rw [shift_amt], rfl,
      ?_, fun j hj => absurd hj (by simp [sel])⟩
    simp only [Tactic.rf]
    rw [hP18]
    exact BitVec.eq_of_toNat_eq (by simp)
  · exact absurd (by rw [← hdn, hc]; rfl) (Nat.pos_iff_ne_zero.mp hd0)

end Rv64mc.ProofF.Multilinear.StackPoint
