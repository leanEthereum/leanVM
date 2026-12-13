/-
  Guest.Functions.Whir.CLevelHints

  A level's Merkle hints (`Hints.levelHintsAt`), stream by stream, in the order `level_queries`
  pops them.
-/

module

public import Guest.Functions.Whir.COpened
import Guest.Functions.Sig.PopsKit
public import Guest.Pops

/-!
# A level's hints, in the guest's order

The generator pushes a level's hints position by position, each position's repeats behind its
walk, the cap last. `level_queries` pops the cap first, then the distinct positions' count, every
position's walk (`opening_queries`), then the repeats (`level_repeats`). The two orders agree
stream by stream.

* `distinctEntry`, `posEntries`, `repEntries`: the count's entry, opened position `j`'s walk
  entries and the repeats' entries, at the walk's witness (`opSlot`, `opTie`, `opRow`, `opPath`,
  `repeatsOf`);
* `levelHintsAt_sameStreams`: a level's hints, the cap's first, then the count, the walks and the
  repeats.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Functions LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.KeccakHash Common.Transcript

@[expose] public section

/-! ## Streams -/

/-- A `flatMap` over a list's indices is one over the list. -/
theorem flatMap_range_length {α β : Type} (g : α → List β) : ∀ (l : List α) (f : ℕ → List β),
    (∀ k (hk : k < l.length), f k = g l[k]) → (List.range l.length).flatMap f = l.flatMap g
  | [], _, _ => rfl
  | a :: l, f, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      h 0 (by simp), flatMap_range_length g l (fun k => f (k + 1)) fun k hk => h (k + 1) (by simp [hk])]
    rfl

/-! ## The entries -/

/-- The distinct positions' count's entry: at level `0`, walked two at a time, the pairs and
whether one is left. -/
def distinctEntry (first : Bool) (nd : ℕ) : Pop :=
  ("merkle_distinct",
    if first then [Hints.count (nd / 2), Hints.count (nd % 2)] else [Hints.count nd])

/-- Opened position `j`'s walk entries: the query that opens it and its tie, its row past the `z`
zeros, each sibling below the cap. -/
def posEntries (first : Bool) (z pd : ℕ) (phase : List Opening) (j : ℕ) : List Pop :=
  [("merkle_slots", [Hints.count (opSlot phase j), Hints.count (opTie phase pd j)]),
      ("merkle_leaf_rows", Hints.leafCells first ((opRow phase j).drop z))] ++
    ((opPath phase j).take pd).map fun d ↦ ("merkle_children", digestCells d)

/-- The repeats' entries: each repeating query, then the query that opened its position. -/
def repEntries (phase : List Opening) : List Pop :=
  (repeatsOf phase).map fun x ↦ ("merkle_repeats", [Hints.count x.1, Hints.count x.2])

/-! ## A level -/

/-- **A level's hints, in the guest's order**: the cap's, the distinct positions' count, every
opened position's walk, then the repeats. -/
theorem levelHintsAt_sameStreams (first : Bool) (z depth count : ℕ) (phase : List Opening) :
    SameStreams
      (Hints.capPushes depth (Hints.capDepthOf count depth)
          ((Hints.openedPositions phase).map (·.1)) ++
        distinctEntry first (Hints.openedPositions phase).length ::
          ((List.range (Hints.openedPositions phase).length).flatMap
            (posEntries first z (depth - Hints.capDepthOf count depth) phase) ++
          repEntries phase))
      (Hints.levelHintsAt first z depth count phase) := by
  generalize hpd : depth - Hints.capDepthOf count depth = pd
  generalize hop : Hints.openedPositions phase = op
  -- a position's walk entries and its repeats' entries
  let W : Option ℕ × Opening × ℕ × List ℕ → List Pop := fun p ↦
    [("merkle_slots", [Hints.count p.2.2.1, Hints.count (Hints.pathTie pd p.1 p.2.1.leafIndex)]),
        ("merkle_leaf_rows", Hints.leafCells first (p.2.1.leaf.drop z))] ++
      (p.2.1.path.take pd).map fun d ↦ ("merkle_children", digestCells d)
  let R : Option ℕ × Opening × ℕ × List ℕ → List Pop := fun p ↦
    p.2.2.2.map fun other ↦ ("merkle_repeats", [Hints.count other, Hints.count p.2.2.1])
  set Z := (none :: op.map (some ·.1.leafIndex)).zip op with hZ
  have hlen : Z.length = op.length := by simp [hZ]
  have hgen : Hints.levelHintsAt first z depth count phase =
      distinctEntry first op.length :: ((Z.flatMap fun p ↦ W p ++ R p) ++
        Hints.capPushes depth (Hints.capDepthOf count depth) (op.map (·.1))) := by
    simp only [Hints.levelHintsAt, hop, hpd, Hints.positionPushes, distinctEntry]
    rfl
  have hW : (List.range op.length).flatMap (posEntries first z pd phase) = Z.flatMap W := by
    rw [← hlen]
    refine flatMap_range_length W Z _ fun k hk ↦ ?_
    have hk' : k < op.length := hlen ▸ hk
    have hz : Z[k] = ((none :: op.map (some ·.1.leafIndex))[k]'(by simp; omega), op[k]) := by
      simp only [hZ, List.getElem_zip]
    have hb : (none :: op.map (some ·.1.leafIndex))[k]'(by simp; omega) =
        if k = 0 then none else some (opPos phase (k - 1)) := by
      rcases k with _ | k
      · rfl
      · simp only [List.getElem_cons_succ, List.getElem_map, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, opPos, hop, getD_map_lt _ _ _ (show k < op.length by omega)]
    simp only [posEntries, W, hz, hb, opSlot, opTie, opRow, opPath, opPos, hop,
      getD_map_lt _ _ _ hk']
  have hR : repEntries phase = Z.flatMap R := by
    have h1 : Z.flatMap R = op.flatMap fun e ↦
        e.2.2.map fun other ↦ ("merkle_repeats", [Hints.count other, Hints.count e.2.1]) := by
      have : Z.map (·.2) = op := by rw [hZ, List.map_snd_zip (by simp)]
      conv_rhs => rw [← this, List.flatMap_map]
    rw [h1, repEntries, repeatsOf, hop, List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
  rw [hgen, hW, hR]
  have hsplit : SameStreams (Z.flatMap W ++ Z.flatMap R) (Z.flatMap fun p ↦ W p ++ R p) := .of_filter fun s ↦
    (flatMap_split_filter W R (fun x y p hp q hq ↦ by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
      simp only [W, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
      rcases hp with (rfl | rfl) | ⟨_, -, rfl⟩ <;> (dsimp only; decide)) s Z).symm
  refine (sameStreams_append_comm fun p hp q hq ↦ ?_).trans
    ((SameStreams.refl [distinctEntry first op.length]).append
      (hsplit.append (SameStreams.refl _)))
  simp only [Hints.capPushes, List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, distinctEntry] at hq
  rcases hq with rfl | ⟨x, -, hq⟩ | ⟨x, -, hq⟩
  · rcases hp with rfl | rfl <;> (dsimp only; decide)
  · simp only [W, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hq
    rcases hq with (rfl | rfl) | ⟨_, -, rfl⟩ <;> rcases hp with rfl | rfl <;> (dsimp only; decide)
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    rcases hp with rfl | rfl <;> (dsimp only; decide)

end
end LeanVM.Guest.Functions.Whir
