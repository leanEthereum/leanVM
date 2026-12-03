/-
  Rv64mcFaithful.ProofF.Multilinear.EqAbove.TailZ

  **The return without a block** (labels 59 to 67, 83 to 93, `d = 0`): the check `variables <= point.len()` passes
  (`slice_index_fail` is never reached), `eq_eval` of the empty selector point (the dangling pointer `8`) and the empty
  suffix (`EqEvalC`, which cannot stop: the lengths agree), the saved registers back. The post: the allocator as at the
  entry, `eq_eval`'s value, which is `Model.PlacementRust.eqAbove`'s, and the placement and the point unchanged.

  ## Main results

  * `tailZ`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut

namespace Rv64mc.ProofF.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (eqAboveP EqAbovePre EqAbovePost EqEvalC ESliceH)
open Rv64mc.GenF.Verifier.Multilinear.Placement.EqAbove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 59 to the return, `d = 0`.** -/
theorem tailZ (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} (h1 : regs .x1 = ret) (h2r : regs .x2 = top) (hpre : EqAbovePre env pl pt live τ regs m0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ 0
      (fun live' => live' = live ∧ EqAbovePost env pl pt live τ regs m r' m') m')
      (HeapW env live [] (fun _ _ _ => False)) ret top regs m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I59z env L top live τ pl pt regs m0 R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hS := F.hS
  obtain ⟨hpl, ha8, hrd, hkp, hsl, hkpt, hvl⟩ := hpre
  obtain ⟨h0, ⟨g, hA, hτ⟩, ⟨h2, h9, h21, h19, hsv, hkeep, hF, hSt, hcode⟩, h8, h20, h18, h11, h12⟩ := hI
  have hlt := hsl.2.1.1
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hlt
  have hlen := hsl.1
  have ht : 96 ≤ top.toNat := by omega
  have hsp : (top + 0xffffffffffffffa0#64).toNat ≤ (regs .x2).toNat := by rw [toNat_neg (k := 96) rfl ht, h2r]; omega
  have hY := eslice_drop (sp' := top + 0xffffffffffffffa0#64) (hlen ▸ eslice_frame hsl hF (kept_not hkpt) le_rfl)
    hvl hsp
  have hE := F.hE (Model.selectorPointRust (pl.index >>> (pl.variableCount % 64)) (pt.length - pl.variableCount))
    (pt.drop pl.variableCount)
  have hR := And.intro h2 (And.intro h9 (And.intro h21 (And.intro h19 (And.intro h8 (And.intro h20
    (And.intro h18 (And.intro h11 h12)))))))
  rv_introT hR
  rv_symTH hp stop [] with [hL] using [hS, hE]
  · -- `variables > point.len()`: never
    rw [hlen, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega
  · simp [h0, Model.selectorPointRust]
  · simp [h0, Model.selectorPointRust]
  · simp [h0, Model.selectorPointRust]
  · exact .inl (by simp [h0, Model.selectorPointRust])
  · simp [h0]
  · exact hY.2.1.2
  · exact hY.2.2
  · intro _ _ _ _ h; exact absurd h.2 (eqEval_ne_none _ _ _)
  all_goals have hF2 := frame_stack hF hret2_14 ht h2r
  all_goals have hs := pro_saved (by omega) (keep_below ht hkeep hret2_14)
  · exact hs.1.trans h1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2.1
  · exact hs.2.2.2.2.1
  · exact hs.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.2.2
  · exact hF2
  · refine ⟨g, live, allocAt_keep hA hret2_14 fun a h => ?_, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, rfl,
      hret2_16, placement_keep hpl hrd ha8 hkp hF2, eslice_frame hsl hF2 (kept_not hkpt) le_rfl⟩
    rcases h with h | h
    · omega
    · exact h.elim

end Rv64mc.ProofF.Multilinear.EqAbove
