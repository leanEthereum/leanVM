/-
  Guest.Functions.Whir.COpened

  A level's opened positions, as the hint generator lists them: ascending and distinct, each
  opened by the first query sampling it, the other queries repeating one, and each path tied to
  the one before it.
-/

module

public import Guest.Hints
import Guest.Child.Agree
import Guest.Functions.Whir.CCaps
import Guest.Functions.Whir.CParting
import Iop.ToMathlib.List
public import Guest.Functions.Opening.Interface
public import Snark.Rom.OpenWithHash
public import Theory.Snark.Compiler.Transcript
import Mathlib.Data.List.GetD

/-!
# A level's opened positions

`Hints.openedPositions phase` lists the distinct positions of a level's openings, ascending, each
with its opening, the first query sampling it and the queries repeating it. The guest walks them in
that order (`opening_queries`, `level_repeats`), so its checks hold of them:

* `opened_positions`, `opened_lt`: the positions are the distinct ones, strictly ascending;
* `opened_spec`: an entry's queries are the queries at its position, ascending, the first its
  opener, whose opening is the entry's;
* `opened_queries_perm`: every query is one entry's opener or one of its repeats, once;
* `repeatsOf`, `repeatsOf_length`, `mem_repeatsOf`: the repeats, each with its opener, in the
  order the generator pushes them;
* `opened_tie`: consecutive entries' paths are tied where they part (`Whir/CParting.lean`);
* `opPos`, `opSlot`, `opRow`, `opPath`, `opTie`, `opRep`: the walk's witness, by opened position
  and by repeat, as the guest's functions take it; `opSlot_spec`, `opPos_lt`, `opRep_spec`,
  `opSlot_perm`: the facts above at it; `markOf`, `markOf_slot`,
  `markOf_rep`: the marks the queries' cells end with.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript Snark Snark.Rom
open Common Common.Parameters

@[expose] public section

/-! ## The queries at a position -/

/-- The queries of a phase at the position `p`, ascending, each behind its opening. -/
def queriesAt (phase : List Opening) (p : ℕ) : List (Opening × ℕ) :=
  phase.zipIdx.filter (·.1.leafIndex = p)

variable {phase : List Opening}

theorem mem_queriesAt {p : ℕ} {x : Opening × ℕ} :
    x ∈ queriesAt phase p ↔ phase[x.2]? = some x.1 ∧ x.1.leafIndex = p := by
  rw [queriesAt, List.mem_filter, List.mem_zipIdx_iff_getElem?]
  simp

theorem queriesAt_pairwise (p : ℕ) : ((queriesAt phase p).map (·.2)).Pairwise (· < ·) := by
  have h : (phase.zipIdx.map (·.2)).Pairwise (· < ·) := by
    rw [List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  rw [List.pairwise_map] at h ⊢
  exact h.sublist List.filter_sublist

theorem queriesAt_ne_nil {p : ℕ} (hp : p ∈ phase.map (·.leafIndex)) : queriesAt phase p ≠ [] := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  exact List.ne_nil_of_mem
    ((mem_queriesAt (x := (phase[i], i))).mpr ⟨List.getElem?_eq_getElem hi, rfl⟩)

/-! ## The opened positions -/

/-- **An entry's queries are the queries at its position**: its opener first, behind the entry's
opening, then its repeats. -/
theorem opened_spec {e : Opening × ℕ × List ℕ} (he : e ∈ Hints.openedPositions phase) :
    e.1.leafIndex ∈ phase.map (·.leafIndex) ∧ ∃ others,
      queriesAt phase e.1.leafIndex = (e.1, e.2.1) :: others ∧ e.2.2 = others.map (·.2) := by
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.mp he
  have hp' : p ∈ phase.map (·.leafIndex) := by
    rwa [List.mem_mergeSort, List.mem_eraseDups] at hp
  change (match queriesAt phase p with
    | (o, query) :: others => some (o, query, others.map (·.2))
    | [] => none) = some e at hf
  rcases hq : queriesAt phase p with _ | ⟨⟨o, q⟩, others⟩
  · rw [hq] at hf
    cases hf
  · rw [hq] at hf
    obtain rfl := Option.some.inj hf
    have ho : o.leafIndex = p :=
      (mem_queriesAt.mp (hq ▸ List.mem_cons_self : (o, q) ∈ queriesAt phase p)).2
    exact ⟨ho ▸ hp', others, ho ▸ hq, rfl⟩

/-- **The opened positions are the distinct ones**, ascending. -/
theorem opened_positions (phase : List Opening) :
    (Hints.openedPositions phase).map (·.1.leafIndex) =
      distinctPositions (phase.map (·.leafIndex)) := by
  have key : ∀ l : List ℕ, (∀ p ∈ l, p ∈ phase.map (·.leafIndex)) →
      (l.filterMap fun position ↦
        match phase.zipIdx.filter (·.1.leafIndex = position) with
        | (o, query) :: others => some (o, query, others.map (·.2))
        | [] => none).map (·.1.leafIndex) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro h
      have hne := queriesAt_ne_nil (h p List.mem_cons_self)
      rcases hq : queriesAt phase p with _ | ⟨⟨o, q⟩, others⟩
      · exact absurd hq hne
      · have ho : o.leafIndex = p :=
          (mem_queriesAt.mp (hq ▸ List.mem_cons_self : (o, q) ∈ queriesAt phase p)).2
        rw [queriesAt] at hq
        rw [List.filterMap_cons, hq, List.map_cons, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx),
          ho]
  exact key _ fun p hp ↦ mem_distinctPositions.mp hp

/-- **The opened positions are strictly ascending.** -/
theorem opened_lt (phase : List Opening) :
    (Hints.openedPositions phase).Pairwise fun a b ↦ a.1.leafIndex < b.1.leafIndex := by
  have h := distinctPositions_pairwise (phase.map (·.leafIndex))
  rw [← opened_positions, List.pairwise_map] at h
  exact h

/-- An entry's opening is its opener's, and its repeats are later queries at its position. -/
theorem opened_queries {e : Opening × ℕ × List ℕ} (he : e ∈ Hints.openedPositions phase) :
    phase[e.2.1]? = some e.1 ∧ ∀ i ∈ e.2.2, e.2.1 < i ∧
      ∃ o, phase[i]? = some o ∧ o.leafIndex = e.1.leafIndex := by
  obtain ⟨-, others, hq, ho⟩ := opened_spec he
  have h1 := (mem_queriesAt.mp (hq ▸ List.mem_cons_self : (e.1, e.2.1) ∈ queriesAt phase _)).1
  refine ⟨h1, fun i hi ↦ ?_⟩
  rw [ho] at hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  have hpw := queriesAt_pairwise (phase := phase) e.1.leafIndex
  rw [hq, List.map_cons, List.pairwise_cons] at hpw
  exact ⟨hpw.1 _ hi, x.1, mem_queriesAt.mp (hq ▸ List.mem_cons_of_mem _ hx)⟩

/-- **Every query is one entry's opener or one of its repeats, once.** -/
theorem opened_queries_perm (phase : List Opening) :
    ((Hints.openedPositions phase).flatMap fun e ↦ e.2.1 :: e.2.2).Perm (List.range phase.length) := by
  have hof : ∀ e ∈ Hints.openedPositions phase,
      e.2.1 :: e.2.2 = (queriesAt phase e.1.leafIndex).map (·.2) := fun e he ↦ by
    obtain ⟨-, others, hq, ho⟩ := opened_spec he
    rw [hq, List.map_cons, ho]
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun i ↦ ?_
  · refine List.nodup_flatMap.mpr ⟨fun e he ↦ ?_, (opened_lt phase).imp_of_mem fun {a b} ha hb hab ↦ ?_⟩
    · rw [hof e he]
      exact (queriesAt_pairwise _).imp fun h ↦ Nat.ne_of_lt h
    · rw [Function.onFun, hof a ha, hof b hb]
      intro i hia hib
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hia
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hib
      have h1 := mem_queriesAt.mp hx
      have h2 := mem_queriesAt.mp hy
      rw [hxy, h1.1, Option.some.injEq] at h2
      rw [← h1.2, ← h2.2, h2.1] at hab
      exact Nat.lt_irrefl _ hab
  · rw [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨e, he, hi⟩
      rw [hof e he] at hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      exact (List.getElem?_eq_some_iff.mp (mem_queriesAt.mp hx).1).1
    · intro hi
      have hp : phase[i].leafIndex ∈ (Hints.openedPositions phase).map (·.1.leafIndex) := by
        rw [opened_positions, mem_distinctPositions]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
      obtain ⟨e, he, hpe⟩ := List.mem_map.mp hp
      refine ⟨e, he, ?_⟩
      rw [hof e he]
      exact List.mem_map.mpr ⟨(phase[i], i),
        mem_queriesAt.mpr ⟨List.getElem?_eq_getElem hi, hpe.symm⟩, rfl⟩

/-! ## The repeats -/

/-- **A level's repeats**, each with the query that opened its position, in the order the
generator pushes them (`merkle_repeats`). -/
def repeatsOf (phase : List Opening) : List (ℕ × ℕ) :=
  (Hints.openedPositions phase).flatMap fun e ↦ e.2.2.map fun other ↦ (other, e.2.1)

/-- **The opened positions and the repeats are the queries.** -/
theorem repeatsOf_length (phase : List Opening) :
    (Hints.openedPositions phase).length + (repeatsOf phase).length = phase.length := by
  have h := (opened_queries_perm phase).length_eq
  rw [List.length_range] at h
  rw [← h, repeatsOf]
  generalize Hints.openedPositions phase = op
  induction op with
  | nil => rfl
  | cons e op ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_map] at ih ⊢
    omega

/-- **A repeat** samples its opener's position after it; its opener opens an entry. -/
theorem mem_repeatsOf {x : ℕ × ℕ} (hx : x ∈ repeatsOf phase) :
    ∃ e ∈ Hints.openedPositions phase, x.2 = e.2.1 ∧ x.1 ∈ e.2.2 := by
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact ⟨e, he, rfl, hi⟩

/-! ## The ties -/

/-- **Consecutive opened positions' paths are tied where they part**, at openings that agree: the
later position is above, they part at a level `t` of the tree, where each one's sibling is the
other's node, and above it they carry the same siblings. -/
theorem opened_tie {depth : ℕ} (hq : ∀ o ∈ phase, o.leafIndex < 2 ^ depth)
    (hag : Guest.Limits.OpeningsAgree depth (phase.map fun o ↦ (o.leafIndex, o))) {j : ℕ}
    (hj : j + 1 < (Hints.openedPositions phase).length) :
    let a := ((Hints.openedPositions phase)[j]).1
    let b := ((Hints.openedPositions phase)[j + 1]).1
    let t := Nat.log2 (b.leafIndex ^^^ a.leafIndex)
    a.leafIndex < b.leafIndex ∧ t < depth ∧
      a.leafIndex / 2 ^ (t + 1) = b.leafIndex / 2 ^ (t + 1) ∧
      a.leafIndex / 2 ^ t % 2 = 0 ∧ b.leafIndex / 2 ^ t % 2 = 1 ∧
      b.path.getD t default = climbD (merkleLeafDigest a.leaf) a.leafIndex (a.path.take t) ∧
      a.path.getD t default = climbD (merkleLeafDigest b.leaf) b.leafIndex (b.path.take t) ∧
      ∀ k, t < k → k < depth → a.path.getD k default = b.path.getD k default := by
  intro a b t
  have hmem : ∀ i (hi : i < (Hints.openedPositions phase).length),
      ((Hints.openedPositions phase)[i]).1 ∈ phase := fun i hi ↦
    List.mem_of_getElem? (opened_queries (List.getElem_mem hi)).1
  have ha : a ∈ phase := hmem j (by omega)
  have hb : b ∈ phase := hmem (j + 1) hj
  have hlt : a.leafIndex < b.leafIndex :=
    List.pairwise_iff_getElem.mp (opened_lt phase) j (j + 1) (by omega) hj (by omega)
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

/-! ## The walk's witness, by opened position -/

section Witness

variable (phase : List Opening)

/-- Opened position `j`. -/
def opPos (j : ℕ) : ℕ := ((Hints.openedPositions phase).map (·.1.leafIndex)).getD j 0

/-- The query that opens position `j`. -/
def opSlot (j : ℕ) : ℕ := ((Hints.openedPositions phase).map (·.2.1)).getD j 0

/-- Opened position `j`'s leaf. -/
def opRow (j : ℕ) : List K := ((Hints.openedPositions phase).map (·.1.leaf)).getD j []

/-- Opened position `j`'s path. -/
def opPath (j : ℕ) : List Digest256 := ((Hints.openedPositions phase).map (·.1.path)).getD j []

/-- Opened position `j`'s tie to the one before it, below a cap `pd` levels up
(`Hints.pathTie`). -/
def opTie (pd j : ℕ) : ℕ :=
  Hints.pathTie pd (if j = 0 then none else some (opPos phase (j - 1))) (opPos phase j)

/-- Repeat `r`: the repeating query and the query that opened its position. -/
def opRep (r : ℕ) : ℕ × ℕ := (repeatsOf phase).getD r (0, 0)

variable {phase}

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : β) {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k d = f l[k] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

theorem map_range_getD_map {α β : Type} (f : α → β) (l : List α) (d : β) :
    ((List.range l.length).map fun j ↦ (l.map f).getD j d) = l.map f := by
  refine List.ext_getElem (by simp) fun i _ h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact getD_map_lt f l d (by simpa using h2)

/-- **Opened position `j`'s opening is its opener's**, at the position. -/
theorem opSlot_spec {j : ℕ} (hj : j < (Hints.openedPositions phase).length) :
    ∃ o, phase[opSlot phase j]? = some o ∧ o.leafIndex = opPos phase j ∧ o.leaf = opRow phase j ∧
      o.path = opPath phase j := by
  refine ⟨((Hints.openedPositions phase)[j]).1, ?_, ?_, ?_, ?_⟩
  · rw [opSlot, getD_map_lt _ _ _ hj]
    exact (opened_queries (List.getElem_mem hj)).1
  · rw [opPos, getD_map_lt _ _ _ hj]
  · rw [opRow, getD_map_lt _ _ _ hj]
  · rw [opPath, getD_map_lt _ _ _ hj]

/-- **The opened positions ascend.** -/
theorem opPos_lt {j : ℕ} (hj : j + 1 < (Hints.openedPositions phase).length) :
    opPos phase j < opPos phase (j + 1) := by
  rw [opPos, opPos, getD_map_lt _ _ _ hj, getD_map_lt _ _ _ (by omega)]
  exact List.pairwise_iff_getElem.mp (opened_lt phase) j (j + 1) (by omega) hj (by omega)

/-- **A repeat** is a query sampling, after its opener, its opener's position; its opener opens a
position. -/
theorem opRep_spec {r : ℕ} (hr : r < (repeatsOf phase).length) :
    (opRep phase r).2 < (opRep phase r).1 ∧ (opRep phase r).1 < phase.length ∧
      (∃ j < (Hints.openedPositions phase).length, opSlot phase j = (opRep phase r).2) ∧
      (phase.map (·.leafIndex)).getD (opRep phase r).1 0 =
        (phase.map (·.leafIndex)).getD (opRep phase r).2 0 := by
  have hx : opRep phase r ∈ repeatsOf phase := by
    rw [opRep, List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  obtain ⟨e, he, h2, h1⟩ := mem_repeatsOf hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨hs, hrep⟩ := opened_queries he
  obtain ⟨hlt, o, ho, hpos⟩ := hrep _ h1
  have hi := (List.getElem?_eq_some_iff.mp ho).1
  have hq := (List.getElem?_eq_some_iff.mp hs).1
  refine ⟨h2 ▸ hlt, hi, ⟨j, hj, by rw [opSlot, getD_map_lt _ _ _ hj, h2]⟩, ?_⟩
  rw [getD_map_lt _ _ _ hi, h2, getD_map_lt _ _ _ hq, (List.getElem?_eq_some_iff.mp ho).2,
    (List.getElem?_eq_some_iff.mp hs).2, hpos]

/-- **The openers and the repeats are the queries**, each once. -/
theorem opSlot_perm (phase : List Opening) :
    ((List.range (Hints.openedPositions phase).length).map (opSlot phase) ++
      (List.range (repeatsOf phase).length).map fun r ↦ (opRep phase r).1).Perm
      (List.range phase.length) := by
  refine List.Perm.trans ?_ (opened_queries_perm phase)
  have h1 : (List.range (Hints.openedPositions phase).length).map (opSlot phase) =
      (Hints.openedPositions phase).map (·.2.1) := map_range_getD_map _ _ _
  have h2 : (List.range (repeatsOf phase).length).map (fun r ↦ (opRep phase r).1) =
      (repeatsOf phase).map (·.1) := List.map_range_getD _ _ _
  rw [h1, h2, repeatsOf]
  generalize Hints.openedPositions phase = op
  induction op with
  | nil => exact List.Perm.refl _
  | cons e op ih =>
    have he : (e.2.2.map fun other ↦ (other, e.2.1)).map (·.1) = e.2.2 := by
      rw [List.map_map]
      exact (List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id _)
    rw [List.map_cons, List.flatMap_cons, List.map_append, he, List.flatMap_cons, List.cons_append,
      List.cons_append]
    exact ((List.perm_append_comm_assoc _ _ _).trans (ih.append_left _)).cons _

/-- **Query `k`'s mark**: `g^(r + 1)` at repeat `r`, `1` at an opener (`open_query`,
`level_repeats`). -/
def markOf (phase : List Opening) (k : ℕ) : E :=
  if ((repeatsOf phase).map (·.1)).idxOf k < (repeatsOf phase).length then
    gen ^ (((repeatsOf phase).map (·.1)).idxOf k + 1)
  else 1

theorem opSlot_nodup (phase : List Opening) :
    ((List.range (Hints.openedPositions phase).length).map (opSlot phase) ++
      (repeatsOf phase).map (·.1)).Nodup := by
  have h := (opSlot_perm phase).nodup_iff.mpr List.nodup_range
  rwa [show ((List.range (repeatsOf phase).length).map fun r ↦ (opRep phase r).1) =
    (repeatsOf phase).map (·.1) from List.map_range_getD _ _ _] at h

/-- **An opener's mark is `1`.** -/
theorem markOf_slot {j : ℕ} (hj : j < (Hints.openedPositions phase).length) :
    markOf phase (opSlot phase j) = 1 := by
  have hd := (List.nodup_append.mp (opSlot_nodup phase)).2.2
  have hn : opSlot phase j ∉ (repeatsOf phase).map (·.1) := fun hm ↦
    hd _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) _ hm rfl
  rw [markOf, ite_eq_right]
  rw [List.idxOf_eq_length_iff.mpr hn, List.length_map]
  exact Nat.lt_irrefl _

/-- **Repeat `r`'s mark is `g^(r + 1)`.** -/
theorem markOf_rep {r : ℕ} (hr : r < (repeatsOf phase).length) :
    markOf phase (opRep phase r).1 = gen ^ (r + 1) := by
  have hnd : ((repeatsOf phase).map (·.1)).Nodup := (List.nodup_append.mp (opSlot_nodup phase)).2.1
  have hr' : r < ((repeatsOf phase).map (·.1)).length := by rwa [List.length_map]
  have he : (opRep phase r).1 = ((repeatsOf phase).map (·.1))[r] := by
    rw [opRep, List.getD_eq_getElem _ _ hr, List.getElem_map]
  have hi : ((repeatsOf phase).map (·.1)).idxOf (opRep phase r).1 = r := by
    rw [he]
    exact hnd.idxOf_getElem r hr'
  rw [markOf, hi, ite_eq_left hr]

end Witness

end
end LeanVM.Guest.Functions.Whir
