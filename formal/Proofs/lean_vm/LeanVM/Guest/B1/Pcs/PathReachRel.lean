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
  the shape's honest frame;
* **`ppReach_rel`**: the first tie and the cap tie; **`ppSame_rel`**: the tie at one position.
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
  have hat := ppReachVal_at rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
  refine (rel_iff_sem hf _ _).mpr
    ⟨ppReachVal rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top, ?_, ?_⟩
  · rw [hp]
    exact ppReachVal_params rd c w q x leaf rec prev links xi tabs cap flags wins pwins px run top
  · rw [hb]
    refine pcsPathT_complete ?_ ?_
    · unfold pcsPathA
      rw [ite_eq_left hc]
      exact (ppReach_in hκ hlow hat hx hfirst hpx hcall).blockOkC hL
    · unfold ppRet
      rw [ite_eq_left hc]
      exact hat.ret

/-- **`pcs_path` at the first tie and at the cap tie**, the `j`-th walked path `p` of a level of
`w` windows below a cap of depth `cd ≤ 8`: on a memory defined below `2^κ`, `8 ≤ κ`, that holds
the record chain, the runs of the path's own call and its cap leaf's node. -/
theorem ppReach_rel {κ w cd j c : ℕ} (hκ : 8 ≤ κ) (hlow : LowDef κ rd) (hw1 : 1 ≤ w)
    (hw4 : w ≤ 4) (hcd : cd ≤ 8) {links tabs cap flags leaf : E} {ws : List Walked}
    {folds : List E} {p : Walked} (hp : ws[j]? = some p)
    (hchain : ChainHeld rd w cd links ws folds)
    (hwalk : WalkOk treeHash (capLeafAt rd cap) (capLeafFlag rd flags) (qw * w) (qw * w + cd) ws)
    (hown : OwnRunsHeld rd (pathRecPtr links j) p)
    (hleaf : LoadHolds rd (pathRecPtr links j) recLeaf leaf)
    (hcapN : NodeAt rd (cap * gen ^ (3 * (p.leafIndex / 2 ^ (qw * w))))
      (p.nodes.getD (qw * w) default))
    (hc : c < 2) (htie : p.tie = Tie.ofCode c) :
    coreProgram.Rel rd (pcsPathName c w)
      [leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
      [0] := by
  have hok := hwalk j p hp
  obtain ⟨wins, hrec, hsl, hwinsH, hleafN⟩ := ownRecord hchain hp hleaf
  have hh : p.tie.hashed (qw * w) = qw * w := by
    rw [htie]
    interval_cases c <;> rfl
  have hq := hok.lt
  -- the windows' runs
  have H : ∀ v, ∃ run : E, v < w → LoadHolds rd (pathRecPtr links j) v run ∧
      ReadsAt rd run (shakeRunW (pathWindow p.leafIndex v) qw (p.nodes.getD (qw * v) default)
        ((p.siblings.drop (qw * v)).take qw)) := fun v ↦ by
    by_cases hv : v < w
    · obtain ⟨run, h1, h2⟩ := hown.1 v (by
        have h1 : qw * (v + 1) ≤ qw * w := Nat.mul_le_mul_left qw hv
        rw [Nat.mul_succ] at h1
        omega)
      exact ⟨run, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose run hrun using H
  obtain ⟨htop, hcall⟩ := ownWalk hok (n := w) (le_of_eq hh.symm) hleafN
    fun v hv ↦ (hrun v hv).2
  -- the tie
  have hx : p.leafIndex / 2 ^ (qw * w) ≤ 2 ^ κ :=
    le_trans (capIndex_lt hq hcd).le (Nat.pow_le_pow_right (by decide) hκ)
  have hT := hok.tie
  rw [htie] at hT
  have key : ∃ (pwins : E) (px : ℕ), (c = 0 → gen ^ j = (1 : E)) ∧
      (c ≠ 0 → LoadHolds rd (links * gen ^ (pcsRec * j)) recWins pwins ∧
        LoadHolds rd pwins w (gen ^ px) ∧ px < p.leafIndex / 2 ^ (qw * w)) ∧
      LoadHolds rd flags (p.leafIndex / 2 ^ (qw * w)) 1 := by
    interval_cases c
    · obtain ⟨hj0, hfl, -⟩ := hT
      exact ⟨0, 0, fun _ ↦ by rw [hj0, pow_zero], fun h ↦ absurd rfl h, hfl⟩
    · obtain ⟨⟨p', hbef, hlt⟩, hfl, -⟩ := hT
      rcases j with _ | k
      · exact absurd hbef (by simp [walkedBefore])
      · have hbef' : ws[k]? = some p' := hbef
        obtain ⟨pwins, _, hprec, -, hpw, -⟩ := chainHeld_at hchain hbef'
        exact ⟨pwins, p'.leafIndex / 2 ^ (qw * w), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨hprec.wins, hpw.capIndex (hwalk k p' hbef').lt, hlt⟩, hfl⟩
  obtain ⟨pwins, px, hfirst, hcapT, hflag⟩ := key
  refine ppReach_rel_of (run := run) (top := p.nodes.getD (qw * w) default) (wins := wins)
    (pwins := pwins) (px := px) (by omega) hlow hw1 hw4 hc hx hfirst (fun h ↦ (hcapT h).2.2)
    hcall ?_
  -- the loads
  have hw0 : ¬ w = 0 := by omega
  intro y hy
  rcases mem_ppReachLoads.mp hy with h | h | h | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hrec.wins
    · exact hwinsH.capIndex hq
  · by_cases h0 : c = 0
    · rw [ite_eq_left h0] at h
      exact absurd h List.not_mem_nil
    · rw [ite_eq_right h0] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact (hcapT h0).1
      · exact (hcapT h0).2.1
  · exact loadsHeld_pwLoads (fun v hv ↦ hwinsH.window hv) (fun v hv ↦ (hrun v hv).1) y h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact (loadHolds_mul_gen_pow rd flags _ 0 1).mpr hflag
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have hn := htop w le_rfl
      rw [ite_eq_right hw0] at hn
      show LoadHolds rd (if w = 0 then leaf else run (w - 1)) (pwTopOff w + i) _
      rw [ite_eq_right hw0, show pwTopOff w = pcsTop from ite_eq_right hw0]
      exact hn.load_add hi
    · exact hcapN.load hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    have h1 := hrec.rest
    rw [hsl, hh, Nat.sub_self, pow_zero] at h1
    exact h1

/-! ## A path at the position of the path before -/

/-- **`pcs_same` on the relation, from its loads**, at its honest frame. -/
theorem ppSame_rel_of {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    {leaf rec prev links xi tabs cap flags wins pwins fold pleaf : E} {win : ℕ → E}
    {d : Digest320}
    (hL : LoadsHeld rd (ppSameLoads w leaf rec prev wins pwins fold pleaf win d)) :
    coreProgram.Rel rd (pcsPathName 2 w) [leaf, rec, prev, links, xi, tabs, cap, flags] [0] := by
  obtain ⟨f, hf, hp, hb⟩ := pcsPath_shape hw1 hw4 (c := 2) (by omega)
  have hat := ppSameVal_at w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
  have hw : qw * w < 64 := by
    rw [qw_eq]
    omega
  refine (rel_iff_sem hf _ _).mpr
    ⟨ppSameVal w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d, ?_, ?_⟩
  · rw [hp]
    exact ppSameVal_params w leaf rec prev links xi tabs cap flags wins pwins fold pleaf win d
  · rw [hb]
    refine pcsPathT_complete ?_ ?_
    · unfold pcsPathA
      rw [ite_eq_right (by decide), ite_eq_left rfl]
      exact (ppSame_in hw hat).blockOkC hL
    · unfold ppRet
      rw [ite_eq_right (by decide), ite_eq_left rfl]
      exact hat.ret

/-- **`pcs_path` at the tie at one position**, the `j`-th walked path `p` of a level of `w`
windows: on a memory that holds the record chain, the path's fold being the fold of the path
before. -/
theorem ppSame_rel {w cd j : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {links tabs cap flags leaf : E}
    {ws : List Walked} {folds : List E} {p : Walked} (hp : ws[j]? = some p)
    (hchain : ChainHeld rd w cd links ws folds)
    (hwalk : WalkOk treeHash (capLeafAt rd cap) (capLeafFlag rd flags) (qw * w) (qw * w + cd) ws)
    (hleaf : LoadHolds rd (pathRecPtr links j) recLeaf leaf) (htie : p.tie = .same)
    (hsame : ∃ k, j = k + 1 ∧ folds.getD j 0 = folds.getD k 0) :
    coreProgram.Rel rd (pcsPathName 2 w)
      [leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
      [0] := by
  have hok := hwalk j p hp
  obtain ⟨wins, hrec, hsl, hwinsH, hleafN⟩ := ownRecord hchain hp hleaf
  have hs0 : p.siblings.length = 0 := by
    rw [hsl, htie]
    rfl
  have hT := hok.tie
  rw [htie] at hT
  obtain ⟨p', hbef, hpos, hnode⟩ := hT
  obtain ⟨k, rfl, hfold⟩ := hsame
  have hbef' : ws[k]? = some p' := hbef
  obtain ⟨pwins, pleaf, hprec, -, hpw, hpleafN⟩ := chainHeld_at hchain hbef'
  rw [hpos] at hpw
  rw [hnode] at hpleafN
  refine ppSame_rel_of (wins := wins) (pwins := pwins) (fold := folds.getD (k + 1) 0)
    (pleaf := pleaf) (win := fun i ↦ gen ^ qwVal (qw * w + cd) cd p.leafIndex i)
    (d := p.nodes.getD 0 default) hw1 hw4 ?_
  intro y hy
  rcases mem_ppSameLoads.mp hy with h | h | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hrec.wins
    · exact hprec.wins
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := Nat.le_of_lt_succ (List.mem_range.mp hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hwinsH i hi
    · exact hpw i hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hrec.fold
    · have h1 := hprec.fold
      rw [← hfold] at h1
      exact h1
    · exact hprec.leaf
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hleafN.load hi
    · exact hpleafN.load hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    have h1 := hrec.rest
    rw [hs0, Nat.sub_zero] at h1
    exact h1

end

end LeanVM.Guest.B1.Pcs
