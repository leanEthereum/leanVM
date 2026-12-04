/-
  Rv64mcFaithful.ProofF.Bus.Selectors.After

  **`from_iter` with closure 3: after `eq_above` returns** (wave B2), labels 45 to 49: the selector's two limbs
  stored in the result's block, then the back edge to the loop's head (`Inv` one placement further) or the exit
  (`exitT`).

  ## Main definitions

  * `Mid`: the state at label 45, `eq_above`'s value `v` in `a0`, `a1`

  ## Main results

  * `after`
-/

import Rv64mcFaithful.ProofF.Bus.Selectors.Exit

namespace Rv64mc.ProofF.Bus.Selectors

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter (Link tmpl)

/-- **Label 45**, `eq_above` returned on placement `j = n - 1 - k` with the Model's value `v`: `Inv`'s registers and
memory, `v`'s limbs in `a0`, `a1`. -/
def Mid (env : EnvH) (live : List Hole) (blk : Hole) (τ' : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (pls : List Model.PlacementRust) (pt : List E) (Q S E22 : Word) (k : Nat) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = S + BitVec.ofNat 64 (16 * (pls.length - 1 - k)) ∧
    R .x9 = BitVec.ofNat 64 pls.length ∧ R .x10 = (Model.limbs v).1 ∧ R .x11 = (Model.limbs v).2 ∧
    R .x18 = regs .x10 ∧ R .x19 = Q ∧ R .x20 = m.getMem (regs .x11 + 16#64) ∧
    R .x21 = Q + BitVec.ofNat 64 (8 + 16 * (pls.length - 1 - k)) ∧ R .x22 = E22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) ∧
  (∃ h : k < pls.length, pls[pls.length - 1 - k].eqAbove pt = some v) ∧
  (∃ g, AllocAt env.alloc M g (blk :: live) ∧ g.list.hi ≤ τ') ∧
  (∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 64 ≤ y.toNat → y.toNat < top.toNat → M.getMem y = (mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code ∧
  ∃ vs : List E, vs.length = pls.length - 1 - k ∧ ∀ t (h : t < vs.length) (h' : t < pls.length),
    pls[t].eqAbove pt = some vs[t] ∧ EAtH M (Q + BitVec.ofNat 64 (16 * t)) (Model.limbs vs[t])

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 45 to 49**: from `Mid`, the selector stored, then `Inv` one placement further or the exit. -/
theorem after {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {pls : List Model.PlacementRust} {pt : List E} {Qw E22 : Word} {q : Nat}
    (F : Fx env p i L need Q ret top rest regs m live τ pls pt Qw E22 q) {k : Nat} {v : E} {R : Reg → Word}
    {M : MachineState}
    (hM : Mid env live ⟨q, alignSize (16 * pls.length)⟩ (τ + alignSize (16 * pls.length)) top ret regs m pls pt Qw
      (m.getMem (regs .x11)) E22 k v R M)
    (ih : ∀ k' R' M', k' < k → Inv env live ⟨q, alignSize (16 * pls.length)⟩ (τ + alignSize (16 * pls.length))
      top ret regs m pls pt Qw (m.getMem (regs .x11)) E22 k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hR, ⟨hkn, hv⟩, ⟨g, hA, hhi⟩, hFr, hSv, hSt, hW, hcd, vs, hvl, hel⟩ := hM
  have hp := F.hp
  have hL := F.hL
  have hq := F.hq
  have hn28 := F.n28
  have hqt := F.qt
  have hqb := F.qb
  have hq8 := F.q8
  have he22 := F.e22
  have hpre_2 := F.x2
  obtain ⟨-, -, -, -, -, -, -, -, hSn, -, -, -, -⟩ := F.pre
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  obtain ⟨nE, -, hnE⟩ := F.hEA
  have hlim96 : env.stackLimit.toNat + 96 ≤ top.toNat := by have := F.stk; omega
  simp only [GenF.Layouts.Placement.byteSize] at hSn
  obtain ⟨j, hjk⟩ : ∃ j, j = pls.length - 1 - k := ⟨_, rfl⟩
  have hv' : ∀ h : j < pls.length, pls[j].eqAbove pt = some v := by subst hjk; exact fun _ => hv
  rw [← hjk] at hR hvl
  have hj : j < pls.length := by omega
  have hal := le_alignSize (16 * pls.length)
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have c8 : (18446744073709551608#64 : Word).toNat = 2 ^ 64 - 8 := rfl
  have aq0 : (Qw + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64).toNat = q + 16 * j := by
    rw [BitVec.toNat_add, c8, BitVec.toNat_add, hq]; simp only [BitVec.toNat_ofNat]; omega
  have aq1 : (Qw + BitVec.ofNat 64 (8 + 16 * j)).toNat = q + 8 + 16 * j := by
    rw [toNat_add_lt (by omega), hq]; omega
  have hW' : ∀ M' : MachineState, M'.code = M.code → WindowsH env top M' := fun M' h => hW.after h
  have hfreeW : ∀ (y : Word), q + 16 * j ≤ y.toNat → y.toNat < q + 16 * j + 16 →
      HeapW env live [] (fun _ _ _ => False) regs m y := fun y h1 h2 =>
    HeapW.free (by omega) (by omega) fun b hb hm => by
      have := disj_head hA.1.2.2.1 hb
      simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega
  obtain ⟨M', hM'⟩ : ∃ M', (M.setMem (Qw + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64)
      (Model.limbs v).1).setMem (Qw + BitVec.ofNat 64 (8 + 16 * j)) (Model.limbs v).2 = M' := ⟨_, rfl⟩
  have hkeep : ∀ y : Word, ¬ (q + 16 * j ≤ y.toNat ∧ y.toNat < q + 16 * j + 16) → M'.getMem y = M.getMem y :=
    fun y hy => by
      rw [← hM', MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [aq1]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [aq0]; omega))]
  have es0 : Qw + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      Qw + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [aq0, BitVec.toNat_add, BitVec.toNat_add, hq]; simp only [BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega
  have es1 : Qw + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 =
      Qw + BitVec.ofNat 64 (8 + 16 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [aq1, BitVec.toNat_add, BitVec.toNat_add, hq]; simp only [BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega
  have hnew : EAtH M' (Qw + BitVec.ofNat 64 (16 * j)) (Model.limbs v) := by
    rw [← hM']
    refine ⟨?_, ?_⟩
    · rw [es0, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [aq0, aq1]; omega)),
        MachineState.getMem_setMem_eq]
    · rw [es1, MachineState.getMem_setMem_eq]
  have hA' : AllocAt env.alloc M' g (⟨q, alignSize (16 * pls.length)⟩ :: live) :=
    allocAt_keep' (W := fun y => q + 16 * j ≤ y.toNat ∧ y.toNat < q + 16 * j + 16) hA (fun y hy => hkeep y hy)
      fun y (hy : q + 16 * j ≤ y.toNat ∧ y.toNat < q + 16 * j + 16) => ⟨by omega, fun g0 hg0 hm =>
        (hole_free hA.1 hg0 hm).2.2 _ (List.mem_cons_self ..)
        ⟨show q ≤ y.toNat by omega, by simp only [Hole.stop]; omega⟩⟩
  have hFr' : ∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M'.getMem y = m.getMem y :=
    fun y hy => by rw [hkeep y fun h => hy (hfreeW y h.1 h.2), hFr y hy]
  have hSv' : ∀ y : Word, top.toNat - 64 ≤ y.toNat → y.toNat < top.toNat →
      M'.getMem y = (mem0 m top ret regs).getMem y := fun y h1 h2 => by
    rw [hkeep y (by omega), hSv y h1 h2]
  have hSt' : env.Static M' := by
    rw [← hM']
    exact EnvH.static_setMem (EnvH.static_setMem hSt (.inl (by rw [aq0]; omega))) (.inl (by rw [aq1]; omega))
  have hW'' : WindowsH env top M' := hW' _ (by rw [← hM']; simp only [MachineState.code_setMem])
  have hcd' : M'.code = m.code := by rw [← hM']; simp only [MachineState.code_setMem]; exact hcd
  have hel' : ∀ t (h : t < (vs ++ [v]).length) (h' : t < pls.length),
      pls[t].eqAbove pt = some (vs ++ [v])[t] ∧
        EAtH M' (Qw + BitVec.ofNat 64 (16 * t)) (Model.limbs (vs ++ [v])[t]) := fun t h h' => by
    simp only [List.length_append, List.length_singleton] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with ht | rfl
    · rw [List.getElem_append_left ht]
      have hx : (Qw + BitVec.ofNat 64 (16 * t)).toNat = q + 16 * t := by rw [toNat_add_lt (by omega), hq]
      exact ⟨(hel t ht h').1, EAtH.keep (fun y h1 h2 => hkeep y (by omega)) (hel t ht h').2 (by omega)⟩
    · rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have e : vs.length = j := hvl
      simp only [e]
      exact ⟨hv' hj, hnew⟩
  have hS16 : (m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j)).toNat = (m.getMem (regs .x11)).toNat + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hstep : (m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j) + 16#64).toNat =
      (m.getMem (regs .x11)).toNat + 16 * j + 16 := by
    rw [BitVec.toNat_add, hS16]; simp only [BitVec.toNat_ofNat]; omega
  rv_introT hR
  rv_symTH hp stop [80, 100] with [hL]
  -- the stores' windows, outside the code and the static data
  · exact inWindow_iff.2 (by rw [aq0]; omega)
  · exact hW.noCodeAt (inWindow_iff.2 (by rw [aq0]; omega)) (by decide)
  · exact inWindow_iff.2 (by rw [aq1]; omega)
  · exact (hW' _ (by simp only [MachineState.code_setMem])).noCodeAt (inWindow_iff.2 (by rw [aq1]; omega))
      (by decide)
  -- the back edge
  · rw [hM']
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hstep, he22]; omega))
    have hjk' : pls.length - 1 - (k - 1) = j + 1 := by omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by omega, ⟨g, hA', hhi⟩, hFr', hSv', hSt', hW'', hcd', vs ++ [v], by simp [hvl, hjk'], hel'⟩
    · rw [Tactic.rf_get_x8, hjk']; apply BitVec.eq_of_toNat_eq
      rw [hstep, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [Tactic.rf_get_x21, hjk']; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, aq1, BitVec.toNat_add, hq]; simp only [BitVec.toNat_ofNat]; omega
  -- the exit
  · have hj1 : j + 1 = pls.length := by
      have := congrArg BitVec.toNat hc; rw [hstep, he22] at this; omega
    rw [hM']
    refine exitT F _ M' ?_ hA' hFr' hSv' hSt' hW'' hcd' (vs := vs ++ [v]) (by simp [hvl, hj1]) hel'
    exact ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x18],
      by rw [Tactic.rf_get_x19], by rw [Tactic.rf_get_x23], by rw [Tactic.rf_get_x24], by rw [Tactic.rf_get_x25],
      by rw [Tactic.rf_get_x26], by rw [Tactic.rf_get_x27]⟩

end Rv64mc.ProofF.Bus.Selectors

/-- info: 'Rv64mc.ProofF.Bus.Selectors.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Selectors.after
