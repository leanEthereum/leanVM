/-
  Rv64mc.Proof.Bytecode.BlockMembersW.Model

  The model facts `block_members`' functional proof (`BlockMembersW`) reads: `Model.blockMembersRust` as a fold over
  its order a step at a time (`acc`, `takeStep`, `bm_eq`, `acc_succ`), the order (`orderOf`) a permutation of the
  groups' indices sorted on their position counts (`orderOf_eq`, `orderOf_lt`), and every group of
  `Model.groupByWordRust` nonempty and with at most the block's length positions (`grp_pos`, `grp_le`).

  ## Main definitions

  * `takeStep`, `acc`, `orderOf`, `lensOf`

  ## Main results

  * `bm_eq`, `acc_succ`, `acc_snd_length`, `acc_fst_length`, `grp_le`, `grp_pos`, `orderOf_eq`, `orderOf_length`,
    `orderOf_lt`, `bm_length`
-/

import Rv64mc.Proof.Bytecode.BlockMembersW.Base
import Rv64mc.Proof.Bytecode.CountingSortUsizeW

namespace Rv64mc.Proof.Bytecode.BlockMembersW

open Rv64mc.Spec.Bytecode.CountingSortUsize (key)

/-- One placing step: the member at `index` appended to the result, emptied in place. -/
def takeStep (a : List (BitVec 64 × List (BitVec 16)) × List (BitVec 64 × List (BitVec 16))) (index : Nat) :
    List (BitVec 64 × List (BitVec 16)) × List (BitVec 64 × List (BitVec 16)) :=
  (a.1 ++ [a.2.getD index (0, [])], a.2.set index ((a.2.getD index (0, [])).1, []))

/-- The result and the members after the first `j` placements. -/
def acc (gs : List (BitVec 64 × List (BitVec 16))) (order : List Nat) (j : Nat) :
    List (BitVec 64 × List (BitVec 16)) × List (BitVec 64 × List (BitVec 16)) :=
  (order.take j).foldl takeStep ([], gs)

/-- The groups' position counts. -/
def lensOf (gs : List (BitVec 64 × List (BitVec 16))) : List Nat := gs.map fun g => g.2.length

/-- `block_members`' order: the groups' indices sorted on their position counts. -/
def orderOf (block : List (BitVec 64)) : List Nat :=
  Model.countingSortRust (List.range (Model.groupByWordRust block).length) (block.length + 1)
    fun index => ((Model.groupByWordRust block).getD index (0, [])).2.length

theorem bm_eq (block : List (BitVec 64)) :
    Model.blockMembersRust block = (acc (Model.groupByWordRust block) (orderOf block) (orderOf block).length).1 := by
  unfold Model.blockMembersRust acc orderOf
  rw [List.take_length]
  rfl

theorem acc_succ {gs : List (BitVec 64 × List (BitVec 16))} {order : List Nat} {j : Nat} (hj : j < order.length) :
    acc gs order (j + 1) = takeStep (acc gs order j) order[j] := by
  rw [acc, acc, List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

theorem foldl_lengths (l : List Nat) :
    ∀ a, (l.foldl takeStep a).1.length = a.1.length + l.length ∧ (l.foldl takeStep a).2.length = a.2.length := by
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    refine ⟨?_, by simp [takeStep]⟩
    simp only [takeStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem acc_snd_length (gs : List (BitVec 64 × List (BitVec 16))) (order : List Nat) (j : Nat) :
    (acc gs order j).2.length = gs.length :=
  (foldl_lengths _ _).2

theorem acc_fst_length (gs : List (BitVec 64 × List (BitVec 16))) {order : List Nat} {j : Nat}
    (hj : j ≤ order.length) : (acc gs order j).1.length = j := by
  rw [acc, (foldl_lengths _ _).1, List.length_take]
  simp only [List.length_nil, Nat.zero_add]
  omega

theorem length_le_pairsOf {ms : List (BitVec 64 × List (BitVec 16))} {g : BitVec 64 × List (BitVec 16)}
    (h : g ∈ ms) : g.2.length ≤ (Model.pairsOf ms).length := by
  unfold Model.pairsOf
  rw [List.length_flatMap]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun m : BitVec 64 × List (BitVec 16) =>
    (m.2.map fun p => (m.1, p)).length) h)
  simpa using this

/-- Every group has at most the block's length positions. -/
theorem grp_le {block : List (BitVec 64)} {g : BitVec 64 × List (BitVec 16)}
    (h : g ∈ Model.groupByWordRust block) : g.2.length ≤ block.length := by
  refine (length_le_pairsOf h).trans ?_
  rw [(Model.pairsOf_groupByWord block).length_eq, Model.wordPairs, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem groupStep_pos (ms : List (BitVec 64 × List (BitVec 16))) (p : BitVec 64 × BitVec 16)
    (h : ∀ g ∈ ms, 0 < g.2.length) : ∀ g ∈ Model.groupStep ms p, 0 < g.2.length := by
  unfold Model.groupStep
  split
  · split
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact h g (List.dropLast_subset _ hg)
      · rw [List.mem_singleton.mp hg]; simp
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact h g hg
      · rw [List.mem_singleton.mp hg]; simp
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h g hg
    · rw [List.mem_singleton.mp hg]; simp

theorem foldl_groupStep_pos (l : List (BitVec 64 × BitVec 16)) :
    ∀ ms : List (BitVec 64 × List (BitVec 16)), (∀ g ∈ ms, 0 < g.2.length) →
      ∀ g ∈ l.foldl Model.groupStep ms, 0 < g.2.length := by
  induction l with
  | nil => intro ms h; exact h
  | cons p l ih => intro ms h; exact ih _ (groupStep_pos ms p h)

/-- Every group has a position. -/
theorem grp_pos {block : List (BitVec 64)} {g : BitVec 64 × List (BitVec 16)}
    (h : g ∈ Model.groupByWordRust block) : 0 < g.2.length := by
  unfold Model.groupByWordRust at h
  exact foldl_groupStep_pos _ [] (fun _ h => absurd h (List.not_mem_nil)) g h

theorem key_lensOf (gs : List (BitVec 64 × List (BitVec 16))) :
    key (lensOf gs) = fun index => (gs.getD index (0, [])).2.length := by
  funext i
  simp only [key, lensOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases gs[i]? <;> rfl

theorem orderOf_eq (block : List (BitVec 64)) :
    orderOf block = Model.countingSortRust (List.range (Model.groupByWordRust block).length) (block.length + 1)
      (key (lensOf (Model.groupByWordRust block))) := by
  rw [key_lensOf]; rfl

theorem orderOf_perm (block : List (BitVec 64)) :
    (orderOf block).Perm (List.range (Model.groupByWordRust block).length) :=
  Model.countingSortRust_perm _ _ _ fun i hi => by
    have hi' : i < (Model.groupByWordRust block).length := List.mem_range.mp hi
    show ((Model.groupByWordRust block).getD i (0, [])).2.length < block.length + 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact Nat.lt_succ_of_le (grp_le (List.getElem_mem hi'))

theorem orderOf_length (block : List (BitVec 64)) :
    (orderOf block).length = (Model.groupByWordRust block).length := by
  rw [(orderOf_perm block).length_eq, List.length_range]

theorem orderOf_lt (block : List (BitVec 64)) {j : Nat} (hj : j < (orderOf block).length) :
    (orderOf block)[j] < (Model.groupByWordRust block).length :=
  List.mem_range.mp ((orderOf_perm block).subset (List.getElem_mem hj))

theorem bm_length (block : List (BitVec 64)) :
    (Model.blockMembersRust block).length = (Model.groupByWordRust block).length :=
  (Model.blockMembersRust_perm block).length_eq

end Rv64mc.Proof.Bytecode.BlockMembersW
