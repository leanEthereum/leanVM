/-
  LeanVM.Facts.LanesOf

  An opened row's lanes (`lanesOf`, `Spec/Verifier/Whir.lean`) and a row's bytes.
-/

module

public import Spec.Verifier.Whir

/-!
# An opened row's lanes

At level `0` the lanes are the leaf's words lifted to `E`, zero past them (`getD_lanesOf_zero`),
`2^fold` of them (`length_lanesOf_zero`); deeper, the row regrouped (`lanesOf_of_ne_zero`). Read
lane by lane, they do not depend on the fold (`getD_lanesOf`).
-/

@[expose] public section

namespace LeanVM.Parameters

theorem getD_map_ofK (l : List K) (j : Nat) : (l.map ofK).getD j 0 = ofK (l.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

/-- A row of `n` words has `8 n` bytes. -/
theorem length_flatMap_toBytes (ws : List K) : (ws.flatMap K.toBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      show (K.toBytes w).length = 8 from rfl]
    omega

end LeanVM.Parameters

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

theorem length_extRow : ∀ w : List K, (extRow w).length = w.length / 3
  | c0 :: c1 :: c2 :: rest => by
    rw [extRow, List.length_cons, length_extRow rest]
    simp only [List.length_cons]
    omega
  | [] | [_] | [_, _] => by simp [extRow]

theorem lanesOf_zero (fold : Nat) (row : List K) :
    lanesOf 0 fold row = row.map ofK ++ List.replicate (2 ^ fold - row.length) 0 := rfl

theorem lanesOf_of_ne_zero {index : Nat} (h : index ≠ 0) (fold : Nat) (row : List K) :
    lanesOf index fold row = extRow row := by
  simp [lanesOf, h]

private theorem getD_append_replicate_zero (l : List E) (n j : Nat) :
    (l ++ List.replicate n 0).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j l.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_replicate, List.getElem?_eq_none h]
    split <;> rfl

/-- **Lane `u` of a level-0 row is word `u` of its leaf**, zero at or past the leaf's length. -/
theorem getD_lanesOf_zero (fold : Nat) (row : List K) (u : Nat) :
    (lanesOf 0 fold row).getD u 0 = ofK (row.getD u 0) := by
  rw [lanesOf_zero, getD_append_replicate_zero, getD_map_ofK]

/-- A level-0 row of at most `2^fold` words has `2^fold` lanes. -/
theorem length_lanesOf_zero {fold : Nat} {row : List K} (h : row.length ≤ 2 ^ fold) :
    (lanesOf 0 fold row).length = 2 ^ fold := by
  rw [lanesOf_zero, List.length_append, List.length_map, List.length_replicate]
  omega

/-- The lanes of a row, read lane by lane, at any fold. -/
theorem getD_lanesOf (index fold fold' : Nat) (row : List K) (j : Nat) :
    (lanesOf index fold row).getD j 0 = (lanesOf index fold' row).getD j 0 := by
  by_cases h : index = 0
  · subst h
    rw [getD_lanesOf_zero, getD_lanesOf_zero]
  · rw [lanesOf_of_ne_zero h, lanesOf_of_ne_zero h]

end LeanVM.Protocol.Verifier

end
