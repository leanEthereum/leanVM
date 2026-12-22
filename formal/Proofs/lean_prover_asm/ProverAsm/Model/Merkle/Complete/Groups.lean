module

public import ProverAsm.Model.Merkle.Complete.Written

/-!
# The leaf groups an opening takes

A cut tree keeps nothing below level `cut`, so `CutTree::open` takes again the rows of every leaf
group (`2^cut` aligned leaves) a position falls in. `CutTree::groups` lists those groups, sorted
and deduplicated (`sort_unstable`, then `Vec::dedup`, which drops adjacent repeats); `group_positions`
lists their leaves. `open` hashes those rows into a local tree of `n` leaves (`Nodes::new(n, 0)`),
climbs it `cut` levels, keeps the levels below `cut` and `assume_init`s them (`openLocal`).

`mem_groups` and `groups_sorted`: the groups are exactly the positions' groups, strictly
ascending (so `binary_search` in `open` finds each). `mem_groupPositions`, `groupPositions_sorted`
and `length_groupPositions`: the leaves are exactly those sharing a group with a position, strictly
ascending, `2^cut` per group. `openLocal_written`: every node the local tree keeps is written.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- `Vec::dedup`: adjacent repeats removed. -/
def dedupAdjacent : List Nat → List Nat
  | a :: b :: l => if a = b then dedupAdjacent (b :: l) else a :: dedupAdjacent (b :: l)
  | l => l

theorem mem_dedupAdjacent : ∀ {l : List Nat} {x : Nat}, x ∈ dedupAdjacent l ↔ x ∈ l
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: l, x => by
    unfold dedupAdjacent
    have ih := @mem_dedupAdjacent (b :: l) x
    split
    · rename_i hab; subst hab; rw [ih]; simp
    · rw [List.mem_cons, ih]; exact List.mem_cons.symm

/-- An ascending list deduplicated is strictly ascending. -/
theorem dedupAdjacent_sorted : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) → (dedupAdjacent l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    unfold dedupAdjacent
    have ih := @dedupAdjacent_sorted (b :: l) (List.pairwise_cons.mp h).2
    split
    · exact ih
    · rename_i hab
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih⟩
      have hab' : a ≤ b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
      have hbx : b ≤ x := by
        rcases List.mem_cons.mp (mem_dedupAdjacent.mp hx) with rfl | hx
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 x hx
      omega

namespace CutTree

/-- `CutTree::groups`: the distinct groups the positions fall in, ascending. -/
def groups (t : CutTree) (positions : List Nat) : List Nat :=
  dedupAdjacent ((positions.map (· >>> t.cut)).mergeSort fun a b ↦ decide (a ≤ b))

/-- `CutTree::group_positions`: every leaf of the groups the positions fall in, ascending. -/
def groupPositions (t : CutTree) (positions : List Nat) : List Nat :=
  (t.groups positions).flatMap fun g ↦ List.range' (g <<< t.cut) ((g + 1) <<< t.cut - g <<< t.cut)

theorem mem_groups (t : CutTree) (positions : List Nat) (g : Nat) :
    g ∈ t.groups positions ↔ ∃ p ∈ positions, p >>> t.cut = g := by
  rw [groups, mem_dedupAdjacent, List.mem_mergeSort, List.mem_map]

theorem groups_sorted (t : CutTree) (positions : List Nat) : (t.groups positions).Pairwise (· < ·) := by
  apply dedupAdjacent_sorted
  have := List.pairwise_mergeSort (le := fun a b : Nat ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (positions.map (· >>> t.cut))
  exact this.imp fun h ↦ of_decide_eq_true h

/-- Group `g`'s leaves: `g << cut .. (g + 1) << cut`. -/
theorem mem_groupLeaves (c g q : Nat) :
    q ∈ List.range' (g <<< c) ((g + 1) <<< c - g <<< c) ↔ q >>> c = g := by
  rw [List.mem_range'_1, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.succ_mul,
    Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by rwa [Nat.succ_mul])
  · rintro rfl
    have := Nat.div_add_mod' q (2 ^ c)
    have := Nat.mod_lt q (Nat.two_pow_pos c)
    omega

theorem mem_groupPositions (t : CutTree) (positions : List Nat) (q : Nat) :
    q ∈ t.groupPositions positions ↔ ∃ p ∈ positions, q >>> t.cut = p >>> t.cut := by
  rw [groupPositions, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hq⟩
    obtain ⟨p, hp, rfl⟩ := (t.mem_groups positions g).mp hg
    exact ⟨p, hp, (mem_groupLeaves _ _ _).mp hq⟩
  · rintro ⟨p, hp, hq⟩
    exact ⟨_, (t.mem_groups positions _).mpr ⟨p, hp, rfl⟩, (mem_groupLeaves _ _ _).mpr hq⟩

theorem groupPositions_sorted (t : CutTree) (positions : List Nat) :
    (t.groupPositions positions).Pairwise (· < ·) := by
  rw [groupPositions, List.pairwise_flatMap]
  refine ⟨fun g _ ↦ ?_, (t.groups_sorted positions).imp fun hgg x hx y hy ↦ ?_⟩
  · exact List.pairwise_lt_range' 1
  · rw [mem_groupLeaves, Nat.shiftRight_eq_div_pow] at hx hy
    subst hx hy
    refine Nat.lt_of_not_le fun hyx ↦ ?_
    have := Nat.div_le_div_right (c := 2 ^ t.cut) hyx
    omega

theorem length_groupPositions (t : CutTree) (positions : List Nat) :
    (t.groupPositions positions).length = (t.groups positions).length * 2 ^ t.cut := by
  rw [groupPositions, List.length_flatMap]
  have : ∀ g, (List.range' (g <<< t.cut) ((g + 1) <<< t.cut - g <<< t.cut)).length = 2 ^ t.cut := by
    intro g
    rw [List.length_range', Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.succ_mul, Nat.add_sub_cancel_left]
  simp only [this]
  generalize t.groups positions = l
  induction l with
  | nil => simp
  | cons g l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

end CutTree

/-! ## The local tree of an opening -/

/-- The local tree `CutTree::open` builds from `groupRows`, the rows of the opened groups back to
back: `Nodes::new(n, 0)`, the rows hashed as leaves `zeros(leaf_words - row_words) ‖ row`
(`LeafHasher::new(8 * row_words, 8 * row_words, 8 * leaf_words)`), climbed `cut` levels. Its
batch width is never read. -/
def openLocal (π : KeccakState → KeccakState) (cut rowWords leafWords : Nat) (groupRows : List (List UInt8)) :
    Builder :=
  let st : Builder := ⟨groupRows.length, 0, LeafHasher.new (8 * rowWords) (8 * rowWords) (8 * leafWords), 1,
    fun _ _ ↦ none, fun _ _ ↦ 0⟩
  (st.hashLeaves π 0 groupRows).climb π 0 0 groupRows.length cut

/-- **Every node the local tree keeps is written**: the levels below `cut` (and level `cut`) of
`n = groups·2^cut` leaves, `n / 2^j` nodes on level `j`. -/
theorem openLocal_written (π : KeccakState → KeccakState) (cut rowWords leafWords groups : Nat)
    (groupRows : List (List UInt8)) (hn : groupRows.length = groups * 2 ^ cut) :
    ∀ j ≤ cut, ∀ i < groupRows.length / 2 ^ j, (openLocal π cut rowWords leafWords groupRows).Written j i := by
  intro j hj i hi
  obtain ⟨-, hl⟩ := Builder.hashLeaves_written (π := π)
    (⟨groupRows.length, 0, LeafHasher.new (8 * rowWords) (8 * rowWords) (8 * leafWords), 1,
      fun _ _ ↦ none, fun _ _ ↦ 0⟩ : Builder) 0 groupRows
  have := (Builder.climb_written (π := π) cut 0 0 groupRows.length _ (Nat.dvd_zero _)
    (hn ▸ Nat.dvd_mul_left _ _) (fun i _ h2 ↦ hl i (Nat.zero_le _) h2)).2 j hj i (by simp) (by simpa using hi)
  rwa [Nat.zero_add] at this

end ProverAsm.Model.Merkle

end
