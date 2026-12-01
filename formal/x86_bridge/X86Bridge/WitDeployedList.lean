module

public import X86Bridge.WitAgg

/-!
# Counts of the declared claims and the duplicates

The declared claims of `aggregate` and the coverage plan's duplicates are at most as many as the claims that enter:
the raw signatures' and the children's.
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Guest.Prover

theorem sortedFirsts_length {α : Type} (key : α → List UInt8) (l : List α) :
    (sortedFirsts key l).length ≤ l.length := by
  unfold sortedFirsts
  dsimp only []
  refine le_trans (List.length_filterMap_le _ _) ?_
  rw [List.length_zip, List.length_cons, List.length_map, List.length_mergeSort, List.length_range]
  omega

theorem pick_length_le {α : Type} (l : List α) (o : List ℕ) : (pick l o).length ≤ o.length :=
  List.length_filterMap_le _ _

/-- The declared claims are at most as many as the claims that enter. -/
theorem declaredClaims_length {α : Type} (key : α → List UInt8) (raw : List α) (ch : List (List α)) :
    (declaredClaims key raw ch).length ≤ raw.length + (ch.map List.length).sum := by
  unfold declaredClaims
  dsimp only []
  refine le_trans (pick_length_le _ _) (le_trans (sortedFirsts_length _ _) ?_)
  rw [List.length_append, List.length_flatten]
  have := pick_length_le raw (sortedFirsts key raw)
  have := sortedFirsts_length key raw
  omega

theorem takeSlot_dups {α : Type} [BEq α] (d : List α) (st : List Bool × List α) (c : α) :
    (takeSlot d st c).2.2.length ≤ st.2.length + 1 := by
  unfold takeSlot
  split <;> simp

theorem takeSlots_dups {α : Type} [BEq α] (d : List α) :
    ∀ (cl : List α) (st : List Bool × List α), (takeSlots d st cl).2.2.length ≤ st.2.length + cl.length
  | [], st => by simp [takeSlots]
  | c :: cl, st => by
    have h1 := takeSlot_dups d st c
    have h2 := takeSlots_dups d cl (takeSlot d st c).2
    simp only [takeSlots, List.length_cons]
    omega

theorem takeSlotsAll_dups {α : Type} [BEq α] (d : List α) :
    ∀ (cls : List (List α)) (st : List Bool × List α),
      (takeSlotsAll d st cls).2.2.length ≤ st.2.length + (cls.map List.length).sum
  | [], st => by simp [takeSlotsAll]
  | c :: cl, st => by
    have h1 := takeSlots_dups d c st
    have h2 := takeSlotsAll_dups d cl (takeSlots d st c).2
    simp only [takeSlotsAll, List.map_cons, List.sum_cons]
    omega

/-- The coverage plan's duplicates are at most as many as the claims that enter. -/
theorem coveragePlan_dups {α : Type} [BEq α] (d raw : List α) (ch : List (List α)) :
    (coveragePlan d raw ch).duplicates.length ≤ raw.length + (ch.map List.length).sum := by
  unfold coveragePlan
  dsimp only []
  have h1 := takeSlots_dups d raw (d.map fun _ => false, [])
  have h2 := takeSlotsAll_dups d ch (takeSlots d (d.map fun _ => false, []) raw).2
  simp only [List.length_nil] at h1
  omega

end X86Bridge.Wit

end
