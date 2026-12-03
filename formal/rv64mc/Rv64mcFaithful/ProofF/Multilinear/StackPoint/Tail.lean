/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint.Tail

  **The return** (labels 71 to 92): with the block (`tailB`, `d > 0`: the selector's block freed through
  `DeallocSpecTC.site`, `used` lowered by its size) or without (`tailZ`, `d = 0`), then the saved registers back. The
  post: the concatenation at the slot owning the fresh blocks, the placement and the point unchanged.

  ## Main results

  * `tailB`, `tailZ`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Cut

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (stackPointP StackPointPre StackPointPost ESliceH)
open Rv64mc.ProofF.Multilinear.EqAbove (eslice_frame placement_frame readOk16)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 71 to the return, `d = 0`.** -/
theorem tailZ (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {stackLog : Nat} (h1 : regs .x1 = ret)
    (hpre : StackPointPre env pl pt stackLog live [] τ regs m0) (h0 : stackLog - pl.variableCount = 0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ
      (stackPointP pt.length (stackLog - pl.variableCount))
      (StackPointPost env pl pt stackLog live [] τ regs m r' m') m')
      (HeapW env live [] (SlotOut GenF.Layouts.Vec.byteSize)) ret top regs m0 r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I71 env L top live pl pt stackLog regs m0 live τ 8#64 R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨hS, h8, h20, g, lv2, bufs, hA, hperm, hbufs, hvec⟩ := hI
  obtain ⟨h2, h19, h21, h9, hsv, hkeep, hF, hSt, hcode⟩ := id hS
  rw [h0] at h20
  have hR := And.intro h2 h20
  have hs := pro_saved (by omega) hkeep
  clear hkeep
  rv_introT hR
  rv_symTH hp stop [] with [hL]
  · exact hF
  · obtain ⟨hpl, hsl⟩ := post_keep hpre hF
    refine ⟨g, lv2, hA, ⟨fun b hb _ => hperm.mem_iff.2 (List.mem_append_right _ hb), fun b hb hbl => ?_⟩,
      ⟨bufs, ⟨by rw [List.diff_nil]; exact hperm, fun b hb => .inl (hbufs b hb).1⟩, hvec⟩, hpl, hsl⟩
    rcases List.mem_append.1 (hperm.mem_iff.1 hb) with h | h
    · have := (hbufs b h).2
      unfold stackPointP
      simp only [GenF.Layouts.E.byteSize]
      omega
    · exact absurd h hbl

/-- **A word above the frame or in a block left in use** is not written by the free nor by the store to `used`. -/
theorem tail_notW {env : EnvH} {rest : List Hole} {sp A x top : Word} (hst : env.alloc.heap + env.alloc.statSize ≤
    env.stackLimit.toNat) (hdis : env.alloc.heap + env.alloc.statSize ≤ env.alloc.bottom ∨
      env.alloc.top ≤ env.alloc.heap) (hat : env.alloc.top ≤ env.stackLimit.toNat)
    (hsl : env.stackLimit.toNat ≤ top.toNat)
    (hsp : sp.toNat ≤ top.toNat) (hA : A.toNat = env.alloc.heap) (hs0 : 0 < env.alloc.statSize)
    (hx : top.toNat ≤ x.toNat ∨
      ∃ b ∈ rest, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.Mem x.toNat) :
    ¬ (StepW env rest sp x ∨ x = A) := by
  rintro (h | rfl)
  · rcases h with h | h | h | ⟨h1, h2, hp⟩
    · rcases hx with hx | ⟨b, -, hb1, hb2, hm⟩
      · omega
      · simp only [Hole.Mem, Hole.stop] at hm; omega
    · exact h
    · rcases hx with hx | ⟨b, -, hb1, hb2, hm⟩
      · omega
      · simp only [Hole.Mem, Hole.stop] at hm; omega
    · rcases hx with hx | ⟨b, hb, -, -, hm⟩
      · omega
      · exact hp ⟨b, hb, by simp, hm⟩
  · rcases hx with hx | ⟨b, -, hb1, hb2, hm⟩
    · omega
    · simp only [Hole.Mem, Hole.stop] at hm; omega

set_option rv_sym.heap true in
/-- **Labels 71 to the return, `d > 0`**: the free and the restore. -/
theorem tailB (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {stackLog : Nat} (h1 : regs .x1 = ret) (h2r : regs .x2 = top)
    (hpre : StackPointPre env pl pt stackLog live [] τ regs m0) (hd0 : 0 < stackLog - pl.variableCount)
    (hd : stackLog - pl.variableCount < 2 ^ 59)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ
      (stackPointP pt.length (stackLog - pl.variableCount))
      (StackPointPost env pl pt stackLog live [] τ regs m r' m') m')
      (HeapW env live [] (SlotOut GenF.Layouts.Vec.byteSize)) ret top regs m0 r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (P : Nat)
    (R : Reg → Word) (M : MachineState) (hI : I71 env L top live pl pt stackLog regs m0
      (⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩ :: live)
      (τ + alignSize (16 * (stackLog - pl.variableCount))) (BitVec.ofNat 64 P) R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hA8 := F.hA
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  obtain ⟨i1, -, -, -, -, -, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  obtain ⟨hS, h8, h20, g, lv2, bufs, hA, hperm, hbufs, hvec⟩ := hI
  obtain ⟨h2, h19, h21, h9, hsv, hkeep, hF, hSt, hcode⟩ := id hS
  have hb : (⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩ : Hole) ∈ lv2 :=
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨hb1, hb2, -⟩ := allocAt_block hA hb
  simp only at hb1 hb2
  have hs0 : 0 < env.alloc.statSize := by rw [hae]; decide
  have hla := le_alignSize (16 * (stackLog - pl.variableCount))
  have eP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have hdn : (BitVec.ofNat 64 (stackLog - pl.variableCount)).toNat = stackLog - pl.variableCount := by
    rw [BitVec.toNat_ofNat]; omega
  have hsz : (BitVec.ofNat 64 (stackLog - pl.variableCount) <<< 4).toNat = 16 * (stackLog - pl.variableCount) := by
    rw [Shared.shl4 (by rw [hdn]; omega), hdn]
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := F.hD.site hae (b := ⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩) (lv := lv2) hb rfl hd' eA
  have hA' := AllocAtS.intro hA
  have ht : 112 ≤ top.toNat := by omega
  have e90 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have hBn : (⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩ : Hole) ∉ bufs :=
    fun h => (hbufs _ h).1 (List.mem_cons_self ..)
  have hpe : (lv2.erase ⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩).Perm (bufs ++ live) := by
    have := hperm.erase ⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩
    rwa [List.erase_append_right _ hBn, List.erase_cons_head] at this
  have hlow : ∀ a, StepW env (lv2.erase ⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩)
      (top + 0xffffffffffffff90#64) a → a.toNat < top.toNat - 80 ∨ top.toNat ≤ a.toNat := fun a h => by
    rcases h with h | h | h | h
    · rw [e90] at h; omega
    · exact h.elim
    · omega
    · omega
  have hR := And.intro h2 (And.intro h9 (And.intro h8 h20))
  rv_introT hR
  rv_symTH hp stop [] with [hL] using [hgD]
  iterate 3
    · exfalso
      have := congrArg BitVec.toNat hc
      rw [hdn] at this
      simp at this
      omega
  · show alignSize (BitVec.ofNat 64 (stackLog - pl.variableCount) <<< 4).toNat = _
    rw [hsz]
  all_goals
    have hs := pro_saved (by omega) (keep_frame hkeep hret1_14 (by omega) hlow)
  · exact hs.1.trans h1
  · exact ⟨rfl, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2, hsv.1, hsv.2.1, hsv.2.2⟩
  all_goals
    have hF2 := (FrameW.trans hF hret1_14 fun a h => StepW.heapW h
      (fun b hb _ => hpe.mem_iff.2 (List.mem_append_right _ hb)) (by rw [e90, h2r]; omega)).setMem
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (v := m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) - r1 .x11)
      (HeapW.static (by omega) (by omega))
  · exact hF2
  · have hA2 := hret1_18.get
    have hFv : FrameW (fun a => StepW env (lv2.erase ⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩)
        (top + 0xffffffffffffff90#64) a ∨ a = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) M
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) - r1 .x11)) :=
      (FrameW.mono hret1_14 fun a h => .inl h).setMem (.inr rfl)
    have hnw := fun x hx => tail_notW (rest := lv2.erase ⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩)
      (sp := top + 0xffffffffffffff90#64) (x := x) (top := top) f1 f2 f3 (by omega) (by rw [e90]; omega) eA hs0 hx
    obtain ⟨-, ⟨-, hwin, hsl⟩, -⟩ := id hpre
    rw [inWindow_iff] at hwin
    simp only [GenF.Layouts.Vec.byteSize] at hwin hsl
    have hhd : ∀ o : Nat, o < 24 →
        ¬ ((fun a => StepW env (lv2.erase ⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩)
          (top + 0xffffffffffffff90#64) a ∨ a = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
          (regs .x10 + BitVec.ofNat 64 o)) :=
      fun o ho => by
        have eo : (regs .x10 + BitVec.ofNat 64 o).toNat = (regs .x10).toNat + o := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine hnw _ ?_
        rw [eo]
        rcases hsl with ⟨hs1, -⟩ | ⟨b, hb, -, hb1, hb2⟩
        · rw [h2r] at hs1; exact .inl (by omega)
        · obtain ⟨bb1, bb2, -⟩ := allocAt_block hA2 (hpe.mem_iff.2 (List.mem_append_right _ hb))
          exact .inr ⟨b, hpe.mem_iff.2 (List.mem_append_right _ hb), bb1, bb2,
            by simp only [Hole.Mem, Hole.stop] at hb2 ⊢; omega⟩
    have hvec2 := EVecAtH.keep hvec hFv ⟨hhd _ (by decide), hhd _ (by decide), hhd _ (by decide)⟩
      fun b hb x h1 h2 => hnw x (.inr ⟨b, hpe.mem_iff.2 (List.mem_append_left _ hb),
        (allocAt_block hA2 (hpe.mem_iff.2 (List.mem_append_left _ hb))).1,
        (allocAt_block hA2 (hpe.mem_iff.2 (List.mem_append_left _ hb))).2.1, ⟨h1, h2⟩⟩)
    obtain ⟨hpl, hsl2⟩ := post_keep hpre hF2
    refine ⟨_, _, hA2, ⟨fun b hb _ => hpe.mem_iff.2 (List.mem_append_right _ hb), fun b hb hbl => ?_⟩,
      ⟨bufs, ⟨by rw [List.diff_nil]; exact hpe,
        fun b hb => .inl fun h => (hbufs b hb).1 (List.mem_cons_of_mem _ h)⟩,
        hvec2⟩, hpl, hsl2⟩
    rcases List.mem_append.1 (hpe.mem_iff.1 hb) with h | h
    · have := (hbufs b h).2
      unfold stackPointP
      simp only [GenF.Layouts.E.byteSize]
      rw [allocP_pos hd0]
      omega
    · exact absurd h hbl

end Rv64mc.ProofF.Multilinear.StackPoint
