/-
  Rv64mcFaithful.ProofF.Bus.Selectors.Exit

  **`from_iter` with closure 3: the loop's exit** (wave B2), labels 50 to 66: every selector written, the header
  stored, the saves restored, and `SelectorsPost` on return.

  ## Main results

  * `exitT`
-/

import Rv64mcFaithful.ProofF.Bus.Selectors.Basic

namespace Rv64mc.ProofF.Bus.Selectors

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter (Link tmpl)

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The loop's exit** (label 50): the header stored and `SelectorsPost` on return. -/
theorem exitT {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {pls : List Model.PlacementRust} {pt : List E} {Qw E22 : Word} {q : Nat}
    (F : Fx env p i L need Q ret top rest regs m live τ pls pt Qw E22 q) (R : Reg → Word) (M' : MachineState)
    (hR : R .x2 = top + 18446744073709551520#64 ∧ R .x9 = BitVec.ofNat 64 pls.length ∧ R .x18 = regs .x10 ∧
      R .x19 = Qw ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
      R .x27 = regs .x27)
    {g' : LHeap} (hA' : AllocAt env.alloc M' g' (⟨q, alignSize (16 * pls.length)⟩ :: live))
    (hFr' : ∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M'.getMem y = m.getMem y)
    (hSv' : ∀ y : Word, top.toNat - 64 ≤ y.toNat → y.toNat < top.toNat →
      M'.getMem y = (mem0 m top ret regs).getMem y)
    (hSt' : env.Static M') (hW'' : WindowsH env top M') (hcd' : M'.code = m.code)
    {vs : List E} (hvl : vs.length = pls.length)
    (hel : ∀ t (h : t < vs.length) (h' : t < pls.length),
      pls[t].eqAbove pt = some vs[t] ∧ EAtH M' (Qw + BitVec.ofNat 64 (16 * t)) (Model.limbs vs[t])) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M'⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hk := F.hk
  have hpre_2 := F.x2
  have hstk := F.stk
  have hal := F.al
  have hq := F.hq
  have hn28 := F.n28
  have hqt := F.qt
  obtain ⟨-, hpre_6, hpre_7, hpre_8, -, -, -, -, -, -, -, -, -⟩ := F.pre
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW''.winFacts
  have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_6
  obtain ⟨nE, -, hnE⟩ := F.hEA
  have hlim96 : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hlim : 64 ≤ top.toNat := by omega
  have hn0 : 0 < pls.length := List.length_pos_of_ne_nil F.hn
  have hsub : ∀ y, HeapW env live [] (fun _ _ _ => False) regs m y → HeapW env live [] SelectorsOut regs m y :=
    fun y h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact h.elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hal16 := le_alignSize (16 * pls.length)
  rv_introT hR
  rv_symTH hp with [hL]
  all_goals
    generalize hMf : ((M'.setMem (regs .x10) (BitVec.ofNat 64 pls.length)).setMem (regs .x10 + 8#64)
      Qw).setMem (regs .x10 + 16#64) (BitVec.ofNat 64 pls.length) = Mf
  all_goals
    have hMfk : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
        Mf.getMem y = M'.getMem y := fun y hy => by rw [← hMf]; exact vecHdr_keep (M := M') (by omega) hy
    have hMs : ∀ y : Word, top.toNat - 64 ≤ y.toNat → y.toNat < top.toNat →
        Mf.getMem y = (mem0 m top ret regs).getMem y := fun y h1 h2 => by
      rw [hMfk y (by omega), hSv' y h1 h2]
  -- the saves restored
  · rw [Tactic.rf_get_x1]
    exact (mem0_read hlim).1
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · rw [Tactic.rf_get_x8]; exact (mem0_read hlim).2.1
    · rw [Tactic.rf_get_x9]; exact (mem0_read hlim).2.2.1
    · rw [Tactic.rf_get_x18]; exact (mem0_read hlim).2.2.2.1
    · rw [Tactic.rf_get_x19]; exact (mem0_read hlim).2.2.2.2.1
    · rw [Tactic.rf_get_x20]; exact (mem0_read hlim).2.2.2.2.2.1
    · rw [Tactic.rf_get_x21]; exact (mem0_read hlim).2.2.2.2.2.2.1
    · rw [Tactic.rf_get_x22]; exact (mem0_read hlim).2.2.2.2.2.2.2
  -- the frame
  · intro y hy
    rw [hMfk y fun h => hy (HeapW.out h), hFr' y fun h => hy (hsub y h)]
  -- the post
  · refine ⟨g', ⟨q, alignSize (16 * pls.length)⟩ :: live,
      allocAt_keep (W := fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) hA'
        (fun y hy => hMfk y hy)
        fun a (ha : (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) => ⟨by omega, by omega⟩,
      by rw [F.hD]; exact F.rel, vs, mapM_of_get hvl fun t h h' => (hel t h h').1,
      [⟨q, alignSize (16 * pls.length)⟩], rfl, by simpa using F.fresh, ?_, ?_⟩
    · rw [← hMf]
      have hl : (vs.map Model.limbs).length = pls.length := by simp [hvl]
      rw [← hl]
      exact vecAt_vecHdr (by omega) (by rw [hl]; omega) (by rw [hl, hq]; omega)
        (.inr ⟨by rw [hl]; omega, _, rfl, hq.symm, rfl⟩) (.inr (.inl (by rw [hl, hq]; omega)))
        fun t ht => by
          simp only [List.getElem_map]
          exact (hel t (by simpa using ht) (by simp at ht; omega)).2
    · rw [← hMf]
      show MachineState.getMem _ (regs .x10 + 0#64) = _
      simp only [BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_lt (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_lt (by omega)]; omega)),
        MachineState.getMem_setMem_eq]

end Rv64mc.ProofF.Bus.Selectors

/-- info: 'Rv64mc.ProofF.Bus.Selectors.exitT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Selectors.exitT
