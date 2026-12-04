/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint.Concat

  **The slices stored and `concat` called** (labels 63 to 70), with the block (`concatB`: the selector point in it,
  the block in use) or without (`concatZ`: the empty selector point at the dangling `8`), both through `callC`.

  ## Main results

  * `concatB`, `concatZ`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Call

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (stackPointP StackPointPre)
open Rv64mc.ProofF.Multilinear.EqAbove (eslice_sel)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 63 to 70 without a block**: the call of `concat` on the point and the empty selector point. -/
theorem concatZ (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {stackLog : Nat} (h2r : regs .x2 = top)
    (hpre : StackPointPre env pl pt stackLog live [] τ regs m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (stackPointP pt.length (stackLog - pl.variableCount)) regs m0 r'
      m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ R' M', I71 env L top live pl pt stackLog regs m0 live τ 8#64 R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I63z env L top live τ pl stackLog regs m0 R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hw : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 88 ≤ k → k ≤ 112 → inWindow (top + c) 8 = true :=
    fun c k hc h1 h2 => by
      have e := toNat_neg (t := top) hc (by omega)
      exact inWindow_iff.2 (.inr ⟨by rw [e]; omega, by rw [e]; omega⟩)
  have hw0 : inWindow (top + 0xffffffffffffff90#64) 8 = true := hw _ 112 rfl (by omega) (by omega)
  have hw8 : inWindow (top + 0xffffffffffffff98#64) 8 = true := hw _ 104 rfl (by omega) (by omega)
  have hw16 : inWindow (top + 0xffffffffffffffa0#64) 8 = true := hw _ 96 rfl (by omega) (by omega)
  have hw24 : inWindow (top + 0xffffffffffffffa8#64) 8 = true := hw _ 88 rfl (by omega) (by omega)
  obtain ⟨h0, ⟨g, hA, hτ⟩, hS, h8, h18, h20, h10, h12, h13⟩ := hI
  obtain ⟨h2, h19, h21, h9, hsv, hkeep, hF, hSt, hcode⟩ := id hS
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h12 h13)))
  rv_introT hR
  rv_symTH hp stop [141] with [hL]
  refine callC F h2r hpre hstop (lv1 := live) (τ1 := τ) (q := 8#64) ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_
    (fun _ h => h) ⟨g, hA, hτ⟩ ?_ ?_ (.inl h0) (.inl h0) hk
  rotate_left
  · rfl
  · exact h10
  · rfl
  · rfl
  · rfl
  · rw [h0]; exact h20
  · rw [h0]
  · rw [h0]; omega
  · rw [h0]; simp [allocP]
  · rw [h0]
    simp only [Model.selectorPointRust, List.range_zero, List.map_nil]
    exact ⟨rfl, ⟨by simp, fun k hk => absurd hk (by simp)⟩, .inl rfl⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_, hkeep, hF, hSt, hcode⟩
    · exact h19
    · exact h21
    · exact h9
    · exact hsv

set_option rv_sym.heap true in
/-- **Labels 63 to 70 with the block**: the call of `concat` on the point and the selector point in the block. -/
theorem concatB (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {stackLog : Nat} (h2r : regs .x2 = top)
    (hpre : StackPointPre env pl pt stackLog live [] τ regs m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (stackPointP pt.length (stackLog - pl.variableCount)) regs m0 r'
      m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) (P : Nat)
    (hk : ∀ R' M', I71 env L top live pl pt stackLog regs m0
      (⟨P, alignSize (16 * (stackLog - pl.variableCount))⟩ :: live)
      (τ + alignSize (16 * (stackLog - pl.variableCount))) (BitVec.ofNat 64 P) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I63b env L top live τ pl stackLog regs m0 P R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hw : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 88 ≤ k → k ≤ 112 → inWindow (top + c) 8 = true :=
    fun c k hc h1 h2 => by
      have e := toNat_neg (t := top) hc (by omega)
      exact inWindow_iff.2 (.inr ⟨by rw [e]; omega, by rw [e]; omega⟩)
  have hw0 : inWindow (top + 0xffffffffffffff90#64) 8 = true := hw _ 112 rfl (by omega) (by omega)
  have hw8 : inWindow (top + 0xffffffffffffff98#64) 8 = true := hw _ 104 rfl (by omega) (by omega)
  have hw16 : inWindow (top + 0xffffffffffffffa0#64) 8 = true := hw _ 96 rfl (by omega) (by omega)
  have hw24 : inWindow (top + 0xffffffffffffffa8#64) 8 = true := hw _ 88 rfl (by omega) (by omega)
  obtain ⟨hd0, hd, hB, hH, hS, h8, h18, h20, h10, h12, h13, hbuf⟩ := hI
  obtain ⟨h2, h19, h21, h9, hsv, hkeep, hF, hSt, hcode⟩ := id hS
  obtain ⟨hB0, hB1, hB2, hB3⟩ := id hB
  have hA16 := alignSize_mul16 hd0
  have eP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h12 h13)))
  rv_introT hR
  rv_symTH hp stop [141] with [hL]
  refine callC F h2r hpre hstop (q := BitVec.ofNat 64 P) ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl (by omega)
    (fun b h => List.mem_cons_of_mem _ h) hH (by rw [allocP_pos hd0]) ?_ (.inr (by rw [eP]; omega)) (.inr ⟨?_, ?_⟩)
    hk
  · refine ⟨rfl, ?_, ?_, ?_, ?_, hkeep, hF, hSt, hcode⟩
    · exact h19
    · exact h21
    · exact h9
    · exact hsv
  · rfl
  · exact h10
  · rfl
  · rfl
  · rfl
  · exact h20
  · exact eslice_sel hbuf hB2 (by omega) (by omega) (by omega)
  · obtain ⟨-, ⟨-, -, hs⟩, -⟩ := hpre
    unfold Rv64mc.Spec.Transcript.Apart
    rw [eP]
    rcases hs with ⟨hs1, -⟩ | ⟨b, hb, -, hb1, hb2⟩
    · rw [h2r] at hs1; exact .inl (by omega)
    · simp only [Hole.stop, GenF.Layouts.Vec.byteSize] at hb2
      have := apart_blk hB hH hb (n := 24) (k := 16 * (stackLog - pl.variableCount)) (by omega) hb1 hb2
        (by omega) (by omega)
      omega
  · exact .inr (.inr ⟨_, List.mem_cons_self .., by dsimp only; rw [eP], by dsimp only; rw [eP]; omega⟩)

end Rv64mc.ProofF.Multilinear.StackPoint
