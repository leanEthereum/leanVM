/-
  Rv64mcFaithful.ProofF.Main.Model

  **A Model fact `main`'s frees need**: every member of every block `Bytecode::new` prepares has a position
  (`group_by_word` makes no empty group, `block_members` permutes the groups). So each member's positions buffer has
  a nonzero capacity, and the free loop at 537 frees it.

  ## Main results

  * `newRust_member_pos`
-/

import Rv64mc.Heap.BlockMembers

namespace Rv64mc.ProofF.Main

/-- **Every member of every block of a prepared bytecode has a position.** -/
theorem newRust_member_pos {ws : List (BitVec 64)} {b : Model.BytecodeRust} (h : Model.newRust ws = some b) :
    ∀ ms ∈ b.blocks, ∀ x ∈ ms, 0 < x.2.length := by
  unfold Model.newRust at h
  split at h
  · cases h
    intro ms hms x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hms
    have hg := (Model.blockMembersRust_perm c).mem_iff.1 hx
    unfold Model.groupByWordRust at hg
    exact List.length_pos_iff.2 (Heap.BlockMembers.foldl_groupStep_ne_nil _ [] (by simp) x hg)
  · cases h

/-- info: 'Rv64mc.ProofF.Main.newRust_member_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newRust_member_pos

end Rv64mc.ProofF.Main
