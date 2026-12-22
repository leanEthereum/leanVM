module

public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Model.Bus.Leaves.Arith

/-!
# `FlatMap<…build_leaves…>::next`: the tasks left

The model's tasks (`Model.Bus.Leaves.tasks`) of the groups from `idx` on are group `idx`'s runs, then those of the
groups past it (`tasks_drop`); a front iterator of `k + 1` steps yields its first run, then is the iterator one run
on (`front_succ`). So the tasks an iterator has left (`TasksIt.rest`) are those of the iterator `next` leaves, after
the run it returns.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open ProverAsm.Model.Bus.Leaves ProverAsm.Contract.Bus.BalanceCallees

@[expose] public section

/-- A group's runs from `z`: `k` runs of `rows` rows. -/
def runs (g rows z k : Nat) : List (Nat × Nat × Nat) :=
  (List.range k).map fun j ↦ (g, z + j * rows, z + j * rows + rows)

/-- A group's step count: its height over its rows, rounded up. -/
def stepsOf (κ rows : Nat) : Nat := (2 ^ κ + rows - 1) / rows

theorem range'_eq (r : Nat) : ∀ n s, List.range' s n r = (List.range n).map (s + · * r)
  | 0, _ => rfl
  | n + 1, s => by
    rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map, range'_eq r n (s + r)]
    congr 1
    · simp
    · refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
      omega

/-- **The tasks of a group, then of the rest.** -/
theorem tasks_cons (s : Nat × Nat) (ss : List (Nat × Nat)) (b : List LeafBlock) (bs : List (List LeafBlock)) :
    tasks (s :: ss) (b :: bs) = runs 0 (taskRows b.length s.1) 0 (stepsOf s.1 (taskRows b.length s.1)) ++
      (tasks ss bs).map fun t ↦ (t.1 + 1, t.2) := by
  unfold tasks
  rw [List.zip_cons_cons, List.zipIdx_cons, List.flatMap_cons, List.zipIdx_succ, List.flatMap_map,
    List.map_flatMap]
  congr 1
  · simp only [runs, stepsOf, range'_eq, List.map_map]
    rfl
  · refine List.flatMap_congr fun x _ ↦ ?_
    simp only [List.map_map]
    rfl

/-- The front iterator's runs: its first, then those of the iterator one run on. -/
theorem runs_succ (g rows z k : Nat) : runs g rows z (k + 1) = (g, z, z + rows) :: runs g rows (z + rows) k := by
  simp only [runs, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    ext <;> simp only <;> omega

/-- **The tasks of the groups from `idx` on**: group `idx`'s runs, then the tasks of the groups past it. -/
theorem tasks_drop {shapes : List (Nat × Nat)} {groups : List (List LeafBlock)} {idx : Nat}
    (hi : idx < shapes.length) (hl : groups.length = shapes.length) :
    (tasks (shapes.drop idx) (groups.drop idx)).map (fun t ↦ (t.1 + idx, t.2)) =
      runs idx (taskRows (groups[idx]'(hl ▸ hi)).length shapes[idx].1) 0
        (stepsOf shapes[idx].1 (taskRows (groups[idx]'(hl ▸ hi)).length shapes[idx].1)) ++
      (tasks (shapes.drop (idx + 1)) (groups.drop (idx + 1))).map (fun t ↦ (t.1 + (idx + 1), t.2)) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons (show idx < groups.length by omega), tasks_cons, List.map_append,
    List.map_map]
  congr 1
  · simp [runs]
  · refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp]
    congr 1
    omega

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
