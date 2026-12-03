/-
  Rv64mcFaithful.ProofF.Multilinear.EqAbove.EntryT

  **The allocation** (labels 26 to 50, and 100, 101): the inlined `GlobalAlloc::alloc` of `16 d` bytes
  (`allocate_first_fit` through its site contract `AffSpecT.site`, `halt` on `Err`, `used` raised), the loop's
  registers, to label 51 with nothing written (`I51` at `0`). The run stops only where the allocation fails, so without
  room for `eqAboveP d` (`galloc_none_not_room`).

  ## Main results

  * `entryT`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut

namespace Rv64mc.ProofF.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)
open Rv64mc.ProofF.Shared.Contracts (eqAboveP)
open Rv64mc.GenF.Verifier.Multilinear.Placement.EqAbove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The allocation** (labels 26 to 50, 100, 101). -/
theorem entryT (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} (h2r : regs .x2 = top) {g : LHeap} (hA : AllocAt env.alloc m0 g live) (hτ : g.list.hi ≤ τ)
    (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (eqAboveP (pt.length - pl.variableCount)) regs m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h51 : ∀ P R M, I51 env L top live τ pl pt regs m0 P 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (hd0 : 0 < pt.length - pl.variableCount) (hd : pt.length - pl.variableCount < 2 ^ 59)
    (h2 : R .x2 = top + 0xffffffffffffffa0#64) (h9 : R .x9 = BitVec.ofNat 64 pl.variableCount)
    (h21 : R .x21 = pl.index) (h19 : R .x19 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (h8 : R .x8 = BitVec.ofNat 64 (pt.length - pl.variableCount))
    (h13 : R .x13 = BitVec.ofNat 64 (pt.length - pl.variableCount) <<< 4) (h11 : R .x11 = regs .x11)
    (h12 : R .x12 = regs .x12) (hsv : Sv regs R) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, pro m0 top regs⟩ := by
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
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := live) hτ eA
  have hH := F.hH
  have hM1 : AllocAt env.alloc (pro m0 top regs) g live :=
    allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
      (by unfold pro; rv_frameTH) fun a h => ⟨by omega, by omega⟩
  have hA' := AllocAtS.intro hM1
  have hdn : (BitVec.ofNat 64 (pt.length - pl.variableCount)).toNat = pt.length - pl.variableCount := by
    rw [BitVec.toNat_ofNat]; omega
  have hsz : (BitVec.ofNat 64 (pt.length - pl.variableCount) <<< 4).toNat = 16 * (pt.length - pl.variableCount) := by
    rw [Field.Powers.shl4 (by rw [hdn]; exact hd), hdn]
  have hWp : WindowsH env top (pro m0 top regs) := hW.after (by simp [pro])
  have hStp : env.Static (pro m0 top regs) := by
    unfold pro
    rv_staticTH
  have e80 : (top + 0xffffffffffffffa0#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e88 : (top + 0xffffffffffffffa8#64).toNat = (top + 0xffffffffffffffa0#64).toNat + 8 := by
    rw [toNat_neg (k := 88) rfl (by omega), e80]; omega
  have e90 : (top + 0xffffffffffffffb0#64).toNat = (top + 0xffffffffffffffa0#64).toNat + 16 := by
    rw [toNat_neg (k := 80) rfl (by omega), e80]; omega
  have hP := eqAboveP_pos hd0
  have hla := le_alignSize (16 * (pt.length - pl.variableCount))
  have hR := And.intro h2 (And.intro h9 (And.intro h21 (And.intro h19 (And.intro h8
    (And.intro h13 (And.intro h11 h12))))))
  rv_introT hR
  rv_symTH hp stop [102, 118] with [hL] using [ha, hH]
  · rw [hsz]; simp; omega
  · rw [hP]
    have hn := AffErr.of_eq hret1_16 e88 hc
    rw [hsz] at hn
    exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e88 hc_1
    rw [hsz] at hN
    have hq := hN.ptr (top + 0xffffffffffffffa0#64) rfl
    have hD := hN.done (top + 0xffffffffffffffb0#64) e90
    have hq64 : q + 16 < 2 ^ 64 := by have := hD.hi; omega
    have hP18 : m1.getMem (top + 0xffffffffffffffa0#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
    have hF1 : FrameW (StepW env live top) m0
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffffb0#64))) := by
      have f1 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (pro m0 top regs) := by
        unfold pro; rv_frameTH
      have g1 : FrameW (fun a => StepW env live (top + 0xffffffffffffffa0#64) a ∨ a = top + 0xffffffffffffffa0#64 ∨
          a = top + 0xffffffffffffffa0#64 + 8 ∨ a = top + 0xffffffffffffffa0#64 + 16) (pro m0 top regs) m1 := hret1_14
      have f1' : FrameW (StepW env live top) m0 (pro m0 top regs) := f1.mono fun a h => StepW.stack h.1 h.2
      have f2 : FrameW (StepW env live top) m0 m1 := by
        refine FrameW.trans f1' g1 fun a ha => ?_
        rcases ha with h | h | h | h
        · rcases h with h | h | h | h
          · exact StepW.stack h.1 (by omega)
          · exact h.elim
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · subst h; exact StepW.stack (by rw [e80]; omega) (by rw [e80]; omega)
        all_goals
          subst h
          exact StepW.stack (by rw [BitVec.toNat_add, e80]; simp; omega) (by rw [BitVec.toNat_add, e80]; simp; omega)
      exact f2.setMem (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (StepW.static (by rw [eA]) (by rw [eA]; omega))
    have hkeep : ∀ a, top + 0xffffffffffffffb8#64 ≤ a →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffffb0#64))).getMem a = (pro m0 top regs).getMem a := fun a ha => by
      rw [BitVec.le_def, toNat_neg (k := 72) rfl (by omega)] at ha
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega)), hret1_14 a fun h => ?_]
      rcases h with h | h | h | h
      · rcases h with h | h | h | h
        · omega
        · exact h
        · omega
        · omega
      · subst h; rw [e80] at ha; omega
      all_goals
        subst h
        rw [BitVec.toNat_add, e80] at ha; simp at ha; omega
    refine h51 q _ _ ⟨hd0, hd, ⟨hD.lo, hD.hi, hD.al8, hD.fresh⟩, ⟨g', hD.mem, hD.top⟩,
      ⟨rfl, rfl, rfl, rfl, hsv, hkeep, hF1.mono fun a h => by unfold HeapW; rw [h2r]; exact h,
        by rv_staticTH, by rw [MachineState.code_setMem, hret1_17]; simp [pro]⟩,
      rfl, rfl, by simp only [Tactic.rf]; rw [hP18], rfl, rfl, by simp only [Tactic.rf]; rw [shift_amt], rfl,
      ?_, fun j hj => absurd hj (by simp [sel])⟩
    simp only [Tactic.rf]
    rw [hP18]
    exact BitVec.eq_of_toNat_eq (by simp)
  · exact absurd (by rw [← hdn, hc]; rfl) (Nat.pos_iff_ne_zero.mp hd0)

end Rv64mc.ProofF.Multilinear.EqAbove
