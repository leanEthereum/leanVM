module

public import NativeVm.Model.Transcript

/-!
# `climbLevel` a node at a time

The loop of `climb_level` keeps the parents `ps` written so far and the state `s'`; the rest of
the run is `climbLevel` of the nodes from `i` (`prefixed ps`). A node and the next one its
sibling (`run_pair`), a node with a sibling from the back cursor (`run_back`), the end
(`run_nil`).
-/

namespace NativeRustcVm.Transcript.ClimbLevel

open NativeVm.Model

@[expose] public section

/-- A run's parents after `ps`. -/
def prefixed (ps : List NodeW) (r : Option (List NodeW × TState)) : Option (List NodeW × TState) :=
  r.map fun p ↦ (ps ++ p.1, p.2)

end

public section

theorem run_cons (m : VM (List NodeW)) (node : NodeW) (t : TState) :
    (do let up ← m; pure (node :: up) : VM (List NodeW)).run t =
      (m.run t).map fun x ↦ (node :: x.1, x.2) := by
  rw [StateT.run_bind]
  rcases m.run t <;> rfl

theorem prefixed_cons (ps : List NodeW) (x : NodeW) (r : Option (List NodeW × TState)) :
    prefixed ps (r.map fun p ↦ (x :: p.1, p.2)) = prefixed (ps ++ [x]) r := by
  rcases r with _ | ⟨a, b⟩ <;> simp [prefixed]

theorem run_nil (s : TState) : (climbLevel []).run s = some ([], s) := by
  rw [climbLevel]; rfl

/-- A node and its sibling, the next node. -/
theorem run_pair (node other : NodeW) (rest : List NodeW) (h : other.key = node.key ^^^ 1)
    (s : TState) :
    (climbLevel (node :: other :: rest)).run s =
      ((climbLevel rest).run s).map fun p ↦ (node.parent other.digest :: p.1, p.2) := by
  rw [climbLevel, ite_eq_left_of_eq_true _ _ (eq_true (by simp [h])), run_cons]

/-- A node whose sibling is not the next node: the back cursor's digest. -/
theorem run_back (node : NodeW) (tl : List NodeW)
    (h : ∀ other rest, tl = other :: rest → other.key ≠ node.key ^^^ 1) (s : TState) :
    (climbLevel (node :: tl)).run s = (backDigest.run s).bind fun p ↦
      ((climbLevel tl).run p.2).map fun q ↦ (node.parent p.1 :: q.1, q.2) := by
  rcases tl with _ | ⟨other, rest⟩
  · conv_lhs => rw [climbLevel]
    rw [StateT.run_bind]
    rcases backDigest.run s with _ | ⟨d, s'⟩
    · rfl
    · simp [run_nil]
  · rw [climbLevel, ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h other rest rfl)),
      StateT.run_bind]
    rcases backDigest.run s with _ | ⟨d, s'⟩
    · rfl
    · show (do let up ← climbLevel (other :: rest); pure (node.parent d :: up) :
        VM (List NodeW)).run s' = _
      rw [run_cons]; rfl

/-- `nodes[i+1].key ^ node.key == 1`, the machine's sibling test. -/
theorem xor_eq_one_iff (x y : UInt64) : (y ^^^ x = 1) ↔ y = x ^^^ 1 := by
  constructor
  · intro h; rw [← h, UInt64.xor_comm y x, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  · intro h; rw [h, UInt64.xor_comm x 1, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

end

end NativeRustcVm.Transcript.ClimbLevel
