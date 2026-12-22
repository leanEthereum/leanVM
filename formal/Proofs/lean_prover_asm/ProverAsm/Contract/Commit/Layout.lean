module

public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# The lengths of the commitment's byte layouts

`length_flatMap_toBytes`: words laid out as bytes (`K.toBytes`) take eight bytes each.
`length_nttTables`: `standard(dim)`'s byte tables (`nttTables`, `Statement/Commit/Layout.lean`) are `768`
words a row.
-/

namespace ProverAsm.Contract.Commit

open LeanVM.Parameters ProverAsm.Statement.Commit

@[expose] public section

theorem length_flatMap_toBytes (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]; rfl

theorem length_nttTables (dim : Nat) : (nttTables dim).length = 768 * dim := by
  have row (i : Nat) : (nttTable dim i).length = 768 := by
    simp only [nttTable, List.length_flatMap, List.length_map, List.length_range]
    rfl
  have h : ∀ l : List Nat, (l.flatMap (nttTable dim)).length = 768 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, row, Nat.mul_succ, Nat.add_comm]
  rw [nttTables, h, List.length_range]

end

end ProverAsm.Contract.Commit
