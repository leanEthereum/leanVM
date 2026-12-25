/-
  LeanVM.Guest.B1.Whir.CLevelHints

  A level's Merkle hints (`Hints.levelHintsAt`), stream by stream, in the order `level_queries`
  pops them.
-/

module

public import LeanVM.Guest.B1.Whir.COpened
import LeanVM.Guest.B1.Sig.PopsKit
public import LeanVM.Guest.Pops

/-!
# A level's hints, in the guest's order

The generator pushes a level's hints query by query in the order of the positions, the cap last.
`level_queries` pops the cap first, then every path's walk (`opening_queries`). The two orders agree
stream by stream.

* `posEntries`: path `j`'s walk entries, at the walk's witness (`opSlot`, `opTie`, `opRow`,
  `opPath`);
* `levelHintsAt_sameStreams`: a level's hints, the cap's first, then the walks.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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

/-- Path `j`'s walk entries: the query it opens and its tie, its row past the `z` zeros, each
sibling below the cap. -/
def posEntries (first : Bool) (z pd : ℕ) (phase : List Opening) (j : ℕ) : List Pop :=
  [("merkle_slots", [Hints.count (opSlot phase j), Hints.count (opTie phase pd j)]),
      ("merkle_leaf_rows", Hints.leafCells first ((opRow phase j).drop z))] ++
    ((opPath phase j).take pd).map fun d ↦ ("merkle_children", digestCells d)

/-! ## A level -/

/-- **A level's hints, in the guest's order**: the cap's, then every path's walk. -/
theorem levelHintsAt_sameStreams (first : Bool) (z depth count : ℕ) (phase : List Opening) :
    SameStreams
      (Hints.capPushes depth (Hints.capDepthOf count depth)
          ((Hints.openedQueries phase).map (·.1)) ++
        (List.range phase.length).flatMap
          (posEntries first z (depth - Hints.capDepthOf count depth) phase))
      (Hints.levelHintsAt first z depth count phase) := by
  generalize hpd : depth - Hints.capDepthOf count depth = pd
  have hop := opened_length phase
  set op := Hints.openedQueries phase with hopd
  set Z := (none :: op.map (some ·.1.leafIndex)).zip op with hZ
  have hlen : Z.length = phase.length := by simp [hZ, hop]
  have hgen : Hints.levelHintsAt first z depth count phase =
      Z.flatMap (fun p ↦ Hints.queryPushes first z pd p.1 p.2) ++
        Hints.capPushes depth (Hints.capDepthOf count depth) (op.map (·.1)) := by
    simp only [Hints.levelHintsAt, hpd]
    rfl
  have hW : (List.range phase.length).flatMap (posEntries first z pd phase) =
      Z.flatMap (fun p ↦ Hints.queryPushes first z pd p.1 p.2) := by
    rw [← hlen]
    refine flatMap_range_length _ Z _ fun k hk ↦ ?_
    have hk' : k < op.length := by simp [hZ] at hk; omega
    have hz : Z[k] = ((none :: op.map (some ·.1.leafIndex))[k]'(by simp; omega), op[k]) := by
      simp only [hZ, List.getElem_zip]
    have hb : (none :: op.map (some ·.1.leafIndex))[k]'(by simp; omega) =
        if k = 0 then none else some (opPos phase (k - 1)) := by
      rcases k with _ | k
      · rfl
      · simp only [List.getElem_cons_succ, List.getElem_map, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, opPos, ← hopd, getD_map_lt _ _ _ (show k < op.length by omega)]
    simp only [posEntries, Hints.queryPushes, hz, hb, opSlot, opTie, opRow, opPath, opPos, ← hopd,
      getD_map_lt _ _ _ hk']
  rw [hgen, hW]
  refine sameStreams_append_comm fun p hp q hq ↦ ?_
  simp only [Hints.capPushes, List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [List.mem_flatMap, Hints.queryPushes, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hq
  obtain ⟨x, -, (rfl | rfl) | ⟨_, -, rfl⟩⟩ := hq <;> rcases hp with rfl | rfl <;> (dsimp only; decide)

end
end LeanVM.Guest.B1.Whir
