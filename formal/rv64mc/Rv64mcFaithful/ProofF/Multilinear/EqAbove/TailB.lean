/-
  Rv64mcFaithful.ProofF.Multilinear.EqAbove.TailB

  **The return with the block** (labels 59 to 93, `d > 0`): the check `variables <= point.len()` passes, `eq_eval` of
  the selector point in the block and the point's suffix (`EqEvalC`, which cannot stop: the lengths agree), the block
  freed (`DeallocSpecTC.site`, `used` lowered by its size), the saved registers back. The post: the allocator with
  the live set of the entry, `eq_eval`'s value, which is `Model.PlacementRust.eqAbove`'s, and the placement and the
  point unchanged.

  ## Main results

  * `tailB`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut

namespace Rv64mc.ProofF.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (eqAboveP EqAbovePre EqAbovePost EqEvalC ESliceH)
open Rv64mc.GenF.Verifier.Multilinear.Placement.EqAbove (Link tmpl)
open Rv64mc.ProofF.Field.Powers (Bk Hp BufAt)
open Rv64mc.ProofF.Auto (AllocAtS)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 59 to 66, `d > 0`**: `eq_eval`. -/
theorem tailB1 (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} (h2r : regs .x2 = top) (hpre : EqAbovePre env pl pt live τ regs m0) (P : Nat)
    (h67 : ∀ R M, I67 env L top live τ pl pt regs m0 P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I59b env L top live τ pl pt regs m0 P R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hS := F.hS
  obtain ⟨hpl, ha8, hrd, hkp, hsl, hkpt, hvl⟩ := hpre
  obtain ⟨hd0, hd, hB, hH, hSt0, h8, h20, h18, h11, h12, hbuf⟩ := hI
  obtain ⟨h2, h9, h21, h19, hsv, hkeep, hF, hSt, hcode⟩ := id hSt0
  have hlt := hsl.2.1.1
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hlt
  have hlen := hsl.1
  have ht : 96 ≤ top.toNat := by omega
  have hsp : (top + 0xffffffffffffffa0#64).toNat ≤ (regs .x2).toNat := by rw [toNat_neg (k := 96) rfl ht, h2r]; omega
  have hY := eslice_drop (sp' := top + 0xffffffffffffffa0#64) (hlen ▸ eslice_frame hsl hF (kept_not hkpt) le_rfl)
    hvl hsp
  have hA16 : alignSize (16 * (pt.length - pl.variableCount)) = 16 * (pt.length - pl.variableCount) :=
    alignSize_eq (Dvd.intro (2 * (pt.length - pl.variableCount)) (by omega)) (by unfold minSize; omega)
  obtain ⟨hB0, hB1, hB2, hB3⟩ := id hB
  rw [hA16] at hB1
  have hX : ESliceH env (top + 0xffffffffffffffa0#64) (BitVec.ofNat 64 P)
      (BitVec.ofNat 64 (pt.length - pl.variableCount))
      (Model.selectorPointRust (pl.index >>> (pl.variableCount % 64)) (pt.length - pl.variableCount)) M :=
    eslice_sel hbuf hB2 (by omega) (by omega) (by omega)
  have hE := F.hE (Model.selectorPointRust (pl.index >>> (pl.variableCount % 64)) (pt.length - pl.variableCount))
    (pt.drop pl.variableCount)
  have hR := And.intro h2 (And.intro h9 (And.intro h21 (And.intro h19 (And.intro h8 (And.intro h20
    (And.intro h18 (And.intro h11 h12)))))))
  rv_introT hR
  rv_symTH hp stop [134] with [hL] using [hS, hE]
  · -- `variables > point.len()`: never
    rw [hlen, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega
  · exact hX.2.1.2
  · exact hX.2.2
  · exact hY.2.1.2
  · exact hY.2.2
  · intro _ _ _ _ h; exact absurd h.2 (eqEval_ne_none _ _ _)
  have hK := fun R' => St.keep (R' := R') (τ := τ) hSt0 hB hH (by omega) h2r hret2_14 (fun a h => by
    rcases h with h | h
    · rw [toNat_neg (k := 96) rfl ht] at h
      exact .inl h
    · exact h.elim) hret2_17 hret2_15
  refine h67 _ _ ⟨hd0, hd, hB, (hK R h2 h9 h21 h19 hsv).2, (hK _ ?_ ?_ ?_ ?_ ?_).1, ?_, ?_, ?_, hret2_16⟩
  all_goals first | rfl | exact hsv

set_option rv_sym.heap true in
/-- **Labels 67 to the return, `d > 0`**: the free and the restore. -/
theorem tailB2 (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} (h1 : regs .x1 = ret) (h2r : regs .x2 = top) (hpre : EqAbovePre env pl pt live τ regs m0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ 0
      (fun live' => live' = live ∧ EqAbovePost env pl pt live τ regs m r' m') m')
      (HeapW env live [] (fun _ _ _ => False)) ret top regs m0 r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (P : Nat) (R : Reg → Word) (M : MachineState) (hI : I67 env L top live τ pl pt regs m0 P R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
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
  obtain ⟨i1, i2, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  obtain ⟨hpl, ha8, hrd, hkp, hsl, hkpt, hvl⟩ := hpre
  obtain ⟨hd0, hd, hB, ⟨g, hA, hhi⟩, hSt0, h8, h20, h18, v, hv, h10, h11⟩ := hI
  obtain ⟨h2, h9, h21, h19, hsv, hkeep, hF, hSt, hcode⟩ := id hSt0
  have ht : 96 ≤ top.toNat := by omega
  have hA16 : alignSize (16 * (pt.length - pl.variableCount)) = 16 * (pt.length - pl.variableCount) :=
    alignSize_eq (Dvd.intro (2 * (pt.length - pl.variableCount)) (by omega)) (by unfold minSize; omega)
  obtain ⟨hB0, hB1, hB2, hB3⟩ := id hB
  rw [hA16] at hB1
  have eP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have hdn : (BitVec.ofNat 64 (pt.length - pl.variableCount)).toNat = pt.length - pl.variableCount := by
    rw [BitVec.toNat_ofNat]; omega
  have hsz : (BitVec.ofNat 64 (pt.length - pl.variableCount) <<< 4).toNat = 16 * (pt.length - pl.variableCount) := by
    rw [Field.Powers.shl4 (by rw [hdn]; exact hd), hdn]
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := ⟨P, alignSize (16 * (pt.length - pl.variableCount))⟩)
    (lv := _ :: live) (List.mem_cons_self ..) (List.erase_cons_head ..) hd' eA
  have hA' := AllocAtS.intro hA
  have hsp : (top + 0xffffffffffffffa0#64).toNat ≤ (regs .x2).toNat := by
    rw [toNat_neg (k := 96) rfl ht, h2r]; omega
  have hlow : ∀ a, StepW env live (top + 0xffffffffffffffa0#64) a → a.toNat < top.toNat - 72 := fun a h => by
    rcases h with h | h | h | h
    · rw [toNat_neg (k := 96) rfl ht] at h; omega
    · exact h.elim
    · omega
    · omega
  have hR := And.intro h2 (And.intro h9 (And.intro h21 (And.intro h19 (And.intro h8 (And.intro h20 h18)))))
  rv_introT hR
  rv_symTH hp stop [] with [hL] using [hgD]
  · -- `d = 0` here: never
    exfalso
    have := congrArg BitVec.toNat hc
    rw [hdn] at this
    simp at this
    omega
  · -- `d = 0` here: never
    exfalso
    have := congrArg BitVec.toNat hc
    rw [hdn] at this
    simp at this
    omega
  · -- `d = 0` here: never
    exfalso
    have := congrArg BitVec.toNat hc
    rw [hdn] at this
    simp at this
    omega
  · rw [hsz]
  all_goals
    have hs := pro_saved (by omega) (keep_frame hkeep hret1_14 (by omega) hlow)
  · exact hs.1.trans h1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2.1
  · exact hs.2.2.2.2.1
  · exact hs.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.2.2
  all_goals
    have hF2 := (FrameW.trans hF hret1_14 fun a h => StepW.heapW h (fun b hb _ => hb) hsp).setMem
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (v := m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) - r1 .x11)
      (HeapW.static (by omega) (by omega))
  · exact hF2
  · exact ⟨_, live, hret1_18.get, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, rfl, ⟨v, hv, h10, h11⟩,
      placement_keep hpl hrd ha8 hkp hF2, eslice_frame hsl hF2 (kept_not hkpt) le_rfl⟩

end Rv64mc.ProofF.Multilinear.EqAbove
