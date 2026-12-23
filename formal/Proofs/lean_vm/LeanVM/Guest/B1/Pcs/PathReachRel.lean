/-
  LeanVM.Guest.B1.Pcs.PathReachRel

  `pcs_path` on the relation, conversely, for a path that reaches the cap and for a path at the
  position of the path before.
-/

module

public import LeanVM.Guest.B1.Pcs.PathOwn
public import LeanVM.Guest.B1.Pcs.PathReachComplete
import LeanVM.Guest.B1.Bits.QueryWindows
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_reach` and `pcs_same` on the relation

On a memory that holds the record chain of a level's walked paths (`ChainHeld`) and the runs of
the path's own call (`OwnRunsHeld`), a walked path that passes the guest's checks (`WalkOk`) has
the call of `pcs_path` at its tie.

* `chainHeld_at`, `ownRecord`: the path's record in the chain, its leaf pointer the call's;
  `WinsHeld.window`, `WinsHeld.capIndex`: the words behind a windows pointer;
* `ppReach_rel_of`, `ppSame_rel_of`: the call from the shape's loads and the windows' calls, at
  the shape's honest frame.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-! ## The chain's records -/

section Chain

variable {w cd j : ℕ} {links leaf : E} {ws : List Walked} {folds : List E} {p : Walked}

/-- The record of the `j`-th walked path, in the chain. -/
theorem chainHeld_at (hchain : ChainHeld rd w cd links ws folds) (hp : ws[j]? = some p) :
    PathHeld rd w cd (pathRecPtr links j) p (folds.getD j 0) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  exact hchain.2 j hj

/-- **The record of the path a call walks**: its leaf pointer is the call's. -/
theorem ownRecord (hchain : ChainHeld rd w cd links ws folds) (hp : ws[j]? = some p)
    (hleaf : LoadHolds rd (pathRecPtr links j) recLeaf leaf) :
    ∃ wins, RecHeld rd w (pathRecPtr links j) wins (folds.getD j 0) leaf p.siblings ∧
      p.siblings.length = p.tie.hashed (qw * w) ∧ WinsHeld rd wins p.leafIndex w cd ∧
      NodeAt rd leaf (p.nodes.getD 0 default) := by
  obtain ⟨wins, leaf', hrec, hsl, hwins, hnode⟩ := chainHeld_at hchain hp
  obtain rfl := loadHolds_unique hrec.leaf hleaf
  exact ⟨wins, hrec, hsl, hwins, hnode⟩

/-- A window below the cap, behind a held windows pointer. -/
theorem WinsHeld.window {wins : E} {q i : ℕ} (h : WinsHeld rd wins q w cd) (hi : i < w) :
    LoadHolds rd wins i (gen ^ pathWindow q i) := by
  have h1 := h i hi.le
  rw [qwVal_window cd hi q] at h1
  exact h1

/-- The cap leaf's index, behind a held windows pointer. -/
theorem WinsHeld.capIndex {wins : E} {q : ℕ} (h : WinsHeld rd wins q w cd)
    (hq : q < 2 ^ (qw * w + cd)) : LoadHolds rd wins w (gen ^ (q / 2 ^ (qw * w))) := by
  have h1 := h w le_rfl
  rw [qwVal_capIndex hq] at h1
  exact h1

end Chain

/-! ## A path that reaches the cap -/

/-- **`pcs_reach` on the relation, from its loads and its windows' calls**, at its honest
frame. -/
theorem ppReach_rel_of {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {c w q x : ℕ} (hw1 : 1 ≤ w)
    (hw4 : w ≤ 4) (hc : c < 2) {leaf rec prev links xi tabs cap flags wins pwins : E} {px : ℕ}
    {run : ℕ → E} {top : Digest320} (hx : x ≤ 2 ^ κ) (hfirst : c = 0 → xi = 1)
    (hpx : c ≠ 0 → px < x)
    (hcall : ∀ v < w, coreProgram.Rel rd (shakeWindowNames.getD (pathWindow q v) 0)
      [if v = 0 then leaf else run (v - 1) * gen ^ pcsTop] [run v])
    (hL : LoadsHeld rd (ppReachLoads c w q x leaf rec prev cap flags wins pwins px run top)) :
    coreProgram.Rel rd (pcsPathName c w) [leaf, rec, prev, links, xi, tabs, cap, flags] [0] := by
  obtain ⟨f, hf, hp, hb⟩ := pcsPath_shape hw1 hw4 (c := c) (by omega)
  refine (rel_iff_sem hf _ _).mpr
    ⟨ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top, ?_, ?_⟩
  · rw [hp]
    exact ppReachVal_params rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
  · rw [hb]
    exact ppReach_holds hκ hlow hc hx hfirst hpx hcall hL

/-! ## A path at the position of the path before -/

/-- **`pcs_same` on the relation, from its loads**, at its honest frame. -/
theorem ppSame_rel_of {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    {leaf rec prev links xi tabs cap flags wins pwins fold pleaf : E} {win : ℕ → E}
    {d : Digest320}
    (hL : LoadsHeld rd (ppSameLoads w leaf rec prev wins pwins fold pleaf win d)) :
    coreProgram.Rel rd (pcsPathName 2 w) [leaf, rec, prev, links, xi, tabs, cap, flags] [0] := by
  obtain ⟨f, hf, hp, hb⟩ := pcsPath_shape hw1 hw4 (c := 2) (by omega)
  have hw : qw * w < 64 := by
    rw [qw_eq]
    omega
  refine (rel_iff_sem hf _ _).mpr
    ⟨ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d, ?_, ?_⟩
  · rw [hp]
    exact ppSameVal_params w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
  · rw [hb]
    exact ppSame_holds hw hL

end

end LeanVM.Guest.B1.Pcs
