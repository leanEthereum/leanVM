/-
  Guest.Functions.Merkle.LevelPopsP

  The entries `level_queries` pops at a phase's opened positions (`lqPopsE`) are the level's
  `Hints.levelHintsAt`, stream by stream.
-/

module

public import Guest.Functions.Whir.CLevelHints
public import Guest.Functions.Place.LqAtOP
import Mathlib.Data.List.GetD

/-!
# A level's placed pops are the generator's

At a phase's opened positions (`opPos`, `opSlot`, `opTie`, `opRow`, `opPath`, `opRep` of
`Whir/COpened`):

* `oqSibsE_eq`, `oqRowE_eq`, `lrpPops_eq`: a path's, a deeper row's and the repeats' entries are
  the generator's;
* `oqPairE_sameStreams`: a level-0 iteration's entries, the two slots and rows before the two
  paths, are its two positions', stream by stream;
* `oqPops_sameStreams`: `opening_queries`' entries are the positions' walk entries
  (`posEntries`);
* `lq_sameStreams`: `level_queries`' entries, the cap and flags the generator's, are
  `Hints.levelHintsAt`'s.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Guest.Functions.Whir LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript
open Common.KeccakHash
open Common

@[expose] public section

theorem sameStreams_flatMap {α : Type} {A B : α → List Pop} : ∀ l : List α,
    (∀ x ∈ l, SameStreams (A x) (B x)) → SameStreams (l.flatMap A) (l.flatMap B)
  | [], _ => SameStreams.refl _
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (sameStreams_flatMap l fun y hy => h y (by simp [hy]))

/-- A `flatMap` over `odd + 2N` indices, an odd first one then `N` pairs. -/
private theorem flatMap_range_odd {α : Type} (f : ℕ → List α) {odd : ℕ} (hodd : odd ≤ 1) : ∀ N : ℕ,
    (List.range (odd + 2 * N)).flatMap f =
      (if odd = 1 then f 0 else []) ++ (List.range N).flatMap fun j => f (odd + 2 * j) ++ f (odd + 2 * j + 1)
  | 0 => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hodd with rfl | rfl
    · rfl
    · simp
  | N + 1 => by
    rw [show odd + 2 * (N + 1) = odd + 2 * N + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, flatMap_range_odd f hodd N, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- **A path's entries** are its siblings' below the cap. -/
theorem oqSibsE_eq {pd : ℕ} {path : List Digest256} (hl : pd ≤ path.length) :
    oqSibsE pd (path.take pd) = (path.take pd).map fun d ↦ ("merkle_children", digestCells d) := by
  unfold oqSibsE
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 ↦ ?_
  have hi : i < pd := by simpa using h1
  have hi' : i < (path.take pd).length := by rw [List.length_take]; omega
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi']
  rfl

/-- **A deeper row's entry** is the generator's leaf cells. -/
theorem oqRowE_eq (s : Oq) (hb : s.base ≠ 1) {row : List K} (hrow : row.length = rowLen s.base s.folds) :
    oqRowE s row = ("merkle_leaf_rows", Hints.leafCells false (row.drop 0)) := by
  rw [rowLen, ite_eq_right hb] at hrow
  rw [oqRowE, List.drop_zero, Hints.leafCells, ite_eq_right (by simp), hrow, Nat.mul_div_cancel_left _ (by omega)]
  rfl

/-- **The repeats' entries** are the generator's. -/
theorem lrpPops_eq (phase : List Opening) :
    lrpPops (repeatsOf phase).length (fun r ↦ (opRep phase r).1) (fun r ↦ (opRep phase r).2) =
      repEntries phase := by
  unfold lrpPops repEntries
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < (repeatsOf phase).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, opRep, List.getD_eq_getElem _ _ hi]
  rfl

/-- **A level-0 iteration's entries**, the two slots and rows before the two paths, are position
by position its two positions', stream by stream. -/
theorem oqPairE_sameStreams {sa sb ra rb : Pop} {Sa Sb : List Pop}
    (hsb : sb.1 = "merkle_slots") (hra : ra.1 = "merkle_leaf_rows") (hrb : rb.1 = "merkle_leaf_rows")
    (hS : ∀ p ∈ Sa, p.1 = "merkle_children") :
    SameStreams ([sa, sb, ra, rb] ++ Sa ++ Sb) (([sa, ra] ++ Sa) ++ ([sb, rb] ++ Sb)) := by
  have h1 : SameStreams ([sb] ++ [ra]) ([ra] ++ [sb]) := sameStreams_append_comm fun p hp q hq ↦ by
    rw [List.mem_singleton.mp hp, List.mem_singleton.mp hq, hsb, hra]; decide
  have h2 : SameStreams ([sb, rb] ++ Sa) (Sa ++ [sb, rb]) := sameStreams_append_comm fun p hp q hq ↦ by
    rw [hS q hq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hsb]; decide
    · rw [hrb]; decide
  have h := ((((SameStreams.refl [sa]).append h1).append (SameStreams.refl [rb])).append
    (SameStreams.refl Sa)).append (SameStreams.refl Sb)
  have h' := (((SameStreams.refl [sa, ra]).append h2).append (SameStreams.refl Sb))
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h h' ⊢
  exact h.trans h'

/-- **`opening_queries`' entries are the opened positions' walk entries**, stream by stream: at
level 0 the rows past their `z` zeros, an iteration's slots and rows before its paths. -/
theorem oqPops_sameStreams (s : Oq) {first : Bool} (hfirst : s.base = 1 ↔ first = true)
    (hb : s.base ≤ 1) {z : ℕ} (hz : s.base ≠ 1 → z = 0) {phase : List Opening}
    (hrow : ∀ j < (Hints.openedPositions phase).length, (opRow phase j).length = rowLen s.base s.folds)
    (hl : ∀ j < (Hints.openedPositions phase).length, s.pd ≤ (opPath phase j).length) :
    SameStreams
      (oqPops s z (opSlot phase) (opTie phase s.pd)
        (oqQW (opPos phase) (opRow phase) fun j ↦ (opPath phase j).take s.pd)
        (lqOdd s.base (Hints.openedPositions phase).length)
        (lqIters s.base (Hints.openedPositions phase).length))
      ((List.range (Hints.openedPositions phase).length).flatMap (posEntries first z s.pd phase)) := by
  generalize hnd : (Hints.openedPositions phase).length = nd at hrow hl ⊢
  by_cases hb1 : s.base = 1
  · obtain rfl : first = true := hfirst.mp hb1
    have hP : ∀ j < nd, posEntries true z s.pd phase j =
        [oqSlotE (opSlot phase) (opTie phase s.pd) j, l0RowPop z (opRow phase j)] ++
          oqSibsE s.pd ((opPath phase j).take s.pd) := fun j hj ↦ by
      rw [oqSibsE_eq (hl j hj)]
      rfl
    obtain ⟨odd, N, hodd, hQ, ho, hN⟩ : ∃ odd N, odd ≤ 1 ∧ nd = odd + 2 * N ∧
        lqOdd s.base nd = odd ∧ lqIters s.base nd = N :=
      ⟨nd % 2, nd / 2, by omega, by omega, by rw [lqOdd, hb1], by rw [lqIters, hb1]⟩
    rw [oqPops, ite_eq_left hb1, ho, hN, hQ, flatMap_range_odd _ hodd N]
    refine (SameStreams.of_eq ?_).append (sameStreams_flatMap _ fun i hi ↦ ?_)
    · by_cases h1 : odd = 1
      · rw [ite_eq_left h1, ite_eq_left h1, hP 0 (by omega)]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
    · have hi' := List.mem_range.mp hi
      rw [hP _ (show odd + 2 * i < nd by omega), hP _ (show odd + 2 * i + 1 < nd by omega)]
      refine oqPairE_sameStreams rfl rfl rfl fun p hp ↦ ?_
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp
      rfl
  · obtain rfl : first = false := by cases first <;> simp_all
    obtain rfl := hz hb1
    have hN : lqIters s.base nd = nd := by
      rw [lqIters, show s.base = 0 by omega, Nat.add_zero, Nat.div_one]
    rw [oqPops, ite_eq_right hb1, hN]
    refine SameStreams.of_eq (List.flatMap_congr fun j hj ↦ ?_)
    have hj' := List.mem_range.mp hj
    show [oqSlotE (opSlot phase) (opTie phase s.pd) j, oqRowE s (opRow phase j)] ++
      oqSibsE s.pd ((opPath phase j).take s.pd) = _
    rw [oqSibsE_eq (hl j hj'), oqRowE_eq s hb1 (hrow j hj')]
    rfl

/-- **`level_queries`' entries are `Hints.levelHintsAt`'s**, stream by stream: its positions a
phase's opened ones, its cap and flags the generator's, its rows leading with `z` zeros at level 0
(`z = 0` deeper). -/
theorem lq_sameStreams (s : Oq) {first : Bool} (hfirst : s.base = 1 ↔ first = true) (hb : s.base ≤ 1)
    {z depth count q : ℕ} (hz : s.base ≠ 1 → z = 0)
    (hpd : depth - Hints.capDepthOf count depth = s.pd) {phase : List Opening}
    (hq : (Hints.openedPositions phase).length + (repeatsOf phase).length = q)
    (hrow : ∀ j < (Hints.openedPositions phase).length, (opRow phase j).length = rowLen s.base s.folds)
    (hl : ∀ j < (Hints.openedPositions phase).length, s.pd ≤ (opPath phase j).length)
    {capW flW : List E}
    (hcap : [("merkle_caps", capW), ("merkle_cap_active", flW)] =
      Hints.capPushes depth (Hints.capDepthOf count depth) ((Hints.openedPositions phase).map (·.1))) :
    SameStreams
      (lqPopsE s q z capW flW (Hints.openedPositions phase).length (opSlot phase) (opTie phase s.pd)
        (opPos phase) (opRow phase) (fun j ↦ (opPath phase j).take s.pd)
        (fun r ↦ (opRep phase r).1) (fun r ↦ (opRep phase r).2))
      (Hints.levelHintsAt first z depth count phase) := by
  have hd : lqCapE capW flW s.base (Hints.openedPositions phase).length =
      Hints.capPushes depth (Hints.capDepthOf count depth) ((Hints.openedPositions phase).map (·.1)) ++
        [distinctEntry first (Hints.openedPositions phase).length] := by
    rw [← hcap, lqCapE, distinctEntry]
    by_cases hb1 : s.base = 1
    · obtain rfl : first = true := hfirst.mp hb1
      rw [ite_eq_left hb1, lqIters, lqOdd, hb1]
      rfl
    · obtain rfl : first = false := by cases first <;> simp_all
      rw [ite_eq_right hb1, lqIters, show s.base = 0 by omega, Nat.add_zero, Nat.div_one]
      rfl
  have hr : q - (Hints.openedPositions phase).length = (repeatsOf phase).length := by omega
  rw [lqPopsE, hd, hr, lrpPops_eq]
  have h := ((SameStreams.refl (Hints.capPushes depth (Hints.capDepthOf count depth)
      ((Hints.openedPositions phase).map (·.1)) ++
        [distinctEntry first (Hints.openedPositions phase).length])).append
    (oqPops_sameStreams s hfirst hb hz hrow hl)).append (SameStreams.refl (repEntries phase))
  have h' := levelHintsAt_sameStreams first z depth count phase
  rw [hpd] at h'
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h h' ⊢
  exact h.trans h'

end
end LeanVM.Guest.Functions
