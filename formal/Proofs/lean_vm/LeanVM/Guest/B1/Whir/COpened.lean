/-
  LeanVM.Guest.B1.Whir.COpened

  A level's opened queries, as the hint generator lists them: every query, in the order of the
  positions, and each path tied to the one before it.
-/

module

public import LeanVM.Guest.Hints
import LeanVM.Guest.Child.Agree
import LeanVM.Guest.B1.Whir.CCaps
import LeanVM.Guest.B1.Whir.CParting
import LeanVM.ToMathlib.List
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Protocol.OpenWithHash
import Mathlib.Data.List.GetD

/-!
# A level's opened queries

`Hints.openedQueries phase` lists a level's queries with their openings in the order of their
positions, a position's queries in the order of their indices. The guest opens them in that order
(`opening_queries`), so its checks hold of them:

* `opened_perm`, `opened_length`: they are the level's queries, each once;
* `opened_sorted`: their positions ascend;
* `opened_tie`: consecutive paths at two positions are tied where they part; `opened_same`: at one
  position they are one opening (`OpeningsAgree.byPosition`);
* `opPos`, `opSlot`, `opRow`, `opPath`, `opTie`: the walk's witness, by path, as the guest's
  functions take it; `opSlot_spec`, `opPos_le`, `opSlot_perm`: the facts above at it; `markOf`,
  `markOf_slot`: the marks the queries' cells end with.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {phase : List Opening}

/-! ## The opened queries -/

/-- **The opened queries are the level's queries**, each once. -/
theorem opened_perm (phase : List Opening) : (Hints.openedQueries phase).Perm phase.zipIdx :=
  List.mergeSort_perm _ _

theorem opened_length (phase : List Opening) : (Hints.openedQueries phase).length = phase.length := by
  rw [(opened_perm phase).length_eq, List.length_zipIdx]

/-- **Their positions ascend.** -/
theorem opened_sorted (phase : List Opening) :
    (Hints.openedQueries phase).Pairwise fun a b ↦ a.1.leafIndex ≤ b.1.leafIndex := by
  have h := List.pairwise_mergeSort (le := fun a b : Opening × ℕ ↦ decide (a.1.leafIndex ≤ b.1.leafIndex))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) phase.zipIdx
  exact h.imp fun h ↦ of_decide_eq_true h

/-- An opened query is a query behind its opening. -/
theorem opened_mem {x : Opening × ℕ} (hx : x ∈ Hints.openedQueries phase) : phase[x.2]? = some x.1 := by
  have h := (List.mem_zipIdx_iff_getElem? (x := x)).mp ((opened_perm phase).subset hx)
  simpa using h

/-! ## The ties -/

theorem opened_getElem_mem {j : ℕ} (hj : j < (Hints.openedQueries phase).length) :
    ((Hints.openedQueries phase)[j]).1 ∈ phase :=
  List.mem_of_getElem? (opened_mem (List.getElem_mem hj))

/-- **Consecutive paths at two positions are tied where they part**, at openings that agree: the
later position is above, they part at a level `t` of the tree, where each one's sibling is the
other's node, and above it they carry the same siblings. -/
theorem opened_tie {depth : ℕ} (hq : ∀ o ∈ phase, o.leafIndex < 2 ^ depth)
    (hag : Guest.Limits.OpeningsAgree depth (phase.map fun o ↦ (o.leafIndex, o))) {j : ℕ}
    (hj : j + 1 < (Hints.openedQueries phase).length) :
    let a := ((Hints.openedQueries phase)[j]).1
    let b := ((Hints.openedQueries phase)[j + 1]).1
    let t := Nat.log2 (b.leafIndex ^^^ a.leafIndex)
    a.leafIndex ≠ b.leafIndex →
    a.leafIndex < b.leafIndex ∧ t < depth ∧
      a.leafIndex / 2 ^ (t + 1) = b.leafIndex / 2 ^ (t + 1) ∧
      a.leafIndex / 2 ^ t % 2 = 0 ∧ b.leafIndex / 2 ^ t % 2 = 1 ∧
      b.path.getD t default = climbD (merkleLeafDigest a.leaf) a.leafIndex (a.path.take t) ∧
      a.path.getD t default = climbD (merkleLeafDigest b.leaf) b.leafIndex (b.path.take t) ∧
      ∀ k, t < k → k < depth → a.path.getD k default = b.path.getD k default := by
  intro a b t hne
  have ha : a ∈ phase := opened_getElem_mem (by omega)
  have hb : b ∈ phase := opened_getElem_mem hj
  have hlt : a.leafIndex < b.leafIndex := Nat.lt_of_le_of_ne
    (List.pairwise_iff_getElem.mp (opened_sorted phase) j (j + 1) (by omega) hj (by omega)) hne
  obtain ⟨h1, h2, h3⟩ := xor_parting hlt
  have ht : t < depth := by
    by_contra hge
    have hbd := hq b hb
    have : b.leafIndex / 2 ^ t = 0 :=
      Nat.div_eq_of_lt (hbd.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    change b.leafIndex / 2 ^ t % 2 = 1 at h3
    omega
  obtain ⟨t1, t2, t3⟩ := Child.openingsAgree_tie hag
    (a := (a.leafIndex, a)) (b := (b.leafIndex, b)) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    (List.mem_map.mpr ⟨b, hb, rfl⟩) ht h1 (by
      change a.leafIndex / 2 ^ t ≠ b.leafIndex / 2 ^ t
      change a.leafIndex / 2 ^ t % 2 = 0 at h2
      change b.leafIndex / 2 ^ t % 2 = 1 at h3
      omega)
  rw [climbTo_eq] at t1 t2
  exact ⟨hlt, ht, h1, h2, h3, t1, t2, t3⟩

/-- **Consecutive paths at one position are one opening.** -/
theorem opened_same {depth : ℕ}
    (hag : Guest.Limits.OpeningsAgree depth (phase.map fun o ↦ (o.leafIndex, o))) {j : ℕ}
    (hj : j + 1 < (Hints.openedQueries phase).length)
    (heq : ((Hints.openedQueries phase)[j]).1.leafIndex =
      ((Hints.openedQueries phase)[j + 1]).1.leafIndex) :
    ((Hints.openedQueries phase)[j + 1]).1 = ((Hints.openedQueries phase)[j]).1 :=
  (hag.byPosition _ (List.mem_map.mpr ⟨_, opened_getElem_mem hj, rfl⟩) _
    (List.mem_map.mpr ⟨_, opened_getElem_mem (j := j) (by omega), rfl⟩) heq.symm)

/-! ## The walk's witness, by path -/

section Witness

variable (phase : List Opening)

/-- Path `j`'s position. -/
def opPos (j : ℕ) : ℕ := ((Hints.openedQueries phase).map (·.1.leafIndex)).getD j 0

/-- The query path `j` opens. -/
def opSlot (j : ℕ) : ℕ := ((Hints.openedQueries phase).map (·.2)).getD j 0

/-- Path `j`'s leaf. -/
def opRow (j : ℕ) : List K := ((Hints.openedQueries phase).map (·.1.leaf)).getD j []

/-- Path `j`'s siblings. -/
def opPath (j : ℕ) : List Digest256 := ((Hints.openedQueries phase).map (·.1.path)).getD j []

/-- Path `j`'s tie to the one before it, below a cap `pd` levels up (`Hints.pathTie`). -/
def opTie (pd j : ℕ) : ℕ :=
  Hints.pathTie pd (if j = 0 then none else some (opPos phase (j - 1))) (opPos phase j)

variable {phase}

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : β) {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k d = f l[k] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

theorem map_range_getD_map {α β : Type} (f : α → β) (l : List α) (d : β) :
    ((List.range l.length).map fun j ↦ (l.map f).getD j d) = l.map f := by
  refine List.ext_getElem (by simp) fun i _ h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact getD_map_lt f l d (by simpa using h2)

/-- **Path `j` opens its query**, at its position. -/
theorem opSlot_spec {j : ℕ} (hj : j < phase.length) :
    ∃ o, phase[opSlot phase j]? = some o ∧ o.leafIndex = opPos phase j ∧ o.leaf = opRow phase j ∧
      o.path = opPath phase j := by
  have hj' : j < (Hints.openedQueries phase).length := by rwa [opened_length]
  refine ⟨((Hints.openedQueries phase)[j]).1, ?_, ?_, ?_, ?_⟩
  · rw [opSlot, getD_map_lt _ _ _ hj']
    exact opened_mem (List.getElem_mem hj')
  · rw [opPos, getD_map_lt _ _ _ hj']
  · rw [opRow, getD_map_lt _ _ _ hj']
  · rw [opPath, getD_map_lt _ _ _ hj']

/-- **The paths' positions ascend.** -/
theorem opPos_le {j : ℕ} (hj : j + 1 < phase.length) : opPos phase j ≤ opPos phase (j + 1) := by
  have hj' : j + 1 < (Hints.openedQueries phase).length := by rwa [opened_length]
  rw [opPos, opPos, getD_map_lt _ _ _ hj', getD_map_lt _ _ _ (by omega)]
  exact List.pairwise_iff_getElem.mp (opened_sorted phase) j (j + 1) (by omega) hj' (by omega)

/-- **The paths open the queries**, each once. -/
theorem opSlot_perm (phase : List Opening) :
    ((List.range phase.length).map (opSlot phase)).Perm (List.range phase.length) := by
  have h1 : (List.range phase.length).map (opSlot phase) = (Hints.openedQueries phase).map (·.2) := by
    rw [← opened_length]; exact map_range_getD_map _ _ _
  rw [h1]
  refine ((opened_perm phase).map _).trans ?_
  rw [List.zipIdx_map_snd, List.range_eq_range']

/-- **Query `k`'s mark**: the mark of the path opening it (`oqMark`), the paths before the
iterations, `odd` of them, marked `0`. -/
def markOf (phase : List Opening) (odd k : ℕ) : E :=
  oqMark odd (((List.range phase.length).map (opSlot phase)).idxOf k)

/-- **Path `j`'s query's mark is `oqMark odd j`.** -/
theorem markOf_slot {odd j : ℕ} (hj : j < phase.length) :
    markOf phase odd (opSlot phase j) = oqMark odd j := by
  have hnd := (opSlot_perm phase).nodup_iff.mpr List.nodup_range
  have hj' : j < ((List.range phase.length).map (opSlot phase)).length := by simpa using hj
  have he : opSlot phase j = ((List.range phase.length).map (opSlot phase))[j] := by simp
  rw [markOf, he, hnd.idxOf_getElem j hj']

end Witness

end
end LeanVM.Guest.B1.Whir
