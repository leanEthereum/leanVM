module

public import LeanVM.Pcs.Zk.AlgInterface
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Algebra.CharP.Two

/-!
# The coupling of the honest prover's masks and the simulator's

For data `data` and a point `p` that hides it, the simulator opens the table of
`fakeData p value` with the masks `R + fakeMask oodPoint p value` (`fakePick`), `value` the value
of the data at `p`. Let `masks` complete the difference of the two data into a table that is
zero at the out-of-domain point, as `AlgFacts.cancel` gives. Then the honest prover with the
masks `R` and the simulator with the masks `shiftMasks … R`, the sum of `R`, `masks` and
`fakeMask oodPoint p value`:

* commit the same value at the out-of-domain point (`fake_committed_eval`);
* open tables that differ by the table of the difference of the data with `masks`
  (`fake_opened_eq`), which is invisible for good challenges.

The shift is a bijection of the masks (`shiftMasks_involutive`), so it keeps their uniform law.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier

/-! ## Sums of words -/

theorem addWords_getElem {m : Nat} (a b : Vector K m) (i : Nat) (hi : i < m) :
    (addWords a b)[i] = a[i] + b[i] := by
  simp only [addWords, Vector.getElem_zipWith]

theorem addWords_comm {m : Nat} (a b : Vector K m) : addWords a b = addWords b a :=
  Vector.ext fun i hi ↦ by rw [addWords_getElem, addWords_getElem, add_comm]

theorem addWords_assoc {m : Nat} (a b c : Vector K m) :
    addWords (addWords a b) c = addWords a (addWords b c) :=
  Vector.ext fun i hi ↦ by simp only [addWords_getElem, add_assoc]

theorem addWords_zero {m : Nat} (a : Vector K m) : addWords a (Vector.replicate m 0) = a :=
  Vector.ext fun i hi ↦ by rw [addWords_getElem, Vector.getElem_replicate, add_zero]

theorem zero_addWords {m : Nat} (a : Vector K m) : addWords (Vector.replicate m 0) a = a := by
  rw [addWords_comm, addWords_zero]

/-- In characteristic two a table is its own opposite. -/
theorem addWords_self {m : Nat} (a : Vector K m) : addWords a a = Vector.replicate m 0 :=
  Vector.ext fun i hi ↦ by
    rw [addWords_getElem, Vector.getElem_replicate, CharTwo.add_self_eq_zero]

/-- A table added twice is gone. -/
theorem addWords_cancel_right {m : Nat} (a b : Vector K m) : addWords (addWords a b) b = a := by
  rw [addWords_assoc, addWords_self, addWords_zero]

/-- **The multilinear extension of a sum of tables** is the sum of theirs. -/
theorem evalWords_add {m : Nat} (a b : Vector K (2 ^ m)) (point : List E) :
    evalWords (addWords a b) point = evalWords a point + evalWords b point := by
  have h : (addWords a b).toList.map ofK =
      Whir.Complete.axpy 1 (a.toList.map ofK) (b.toList.map ofK) := by
    refine List.ext_getElem (by simp [Whir.Complete.axpy]) fun i h1 h2 ↦ ?_
    have hi : i < 2 ^ m := by simpa using h1
    simp only [Whir.Complete.axpy, List.getElem_map, List.getElem_zipWith, Vector.getElem_toList,
      addWords_getElem a b i hi, one_mul]
    exact map_add ofKHom _ _
  rw [evalWords, h, Whir.Complete.multilinearEval_axpy 1 point _ _ (by simp), one_mul]
  rfl

/-- A word of a sum of tables, read with a default of zero. -/
theorem getD_addWords {m : Nat} (a b : Vector K m) (j : Nat) :
    (addWords a b).toArray.getD j 0 = a.toArray.getD j 0 + b.toArray.getD j 0 := by
  by_cases hj : j < m
  · have h : ∀ v : Vector K m, v.toArray.getD j 0 = v[j] := fun v ↦ by
      rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem hj,
        Option.getD_some]
    rw [h, h, h, addWords_getElem a b j hj]
  · have h : ∀ v : Vector K m, v.toArray.getD j 0 = 0 := fun v ↦ by
      rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
        Vector.getElem?_eq_none (Nat.not_lt.mp hj), Option.getD_none]
    rw [h, h, h, add_zero]

/-! ## Sums of tables in the layout -/

/-- **The layout's table of sums** of data and of masks is the sum of the tables. -/
theorem table_add {n : Nat} (data data' : Vector K (2 ^ n)) (masks masks' : Vector K (2 ^ (n + 2))) :
    Zk.table (addWords data data') (addWords masks masks') =
      addWords (Zk.table data masks) (Zk.table data' masks') := by
  refine Vector.ext fun i hi ↦ ?_
  rw [addWords_getElem _ _ i hi]
  simp only [Zk.table, Vector.getElem_ofFn]
  split
  · next j _ => rw [getD_addWords]
  · exact addWords_getElem _ _ i hi

/-- A table in the layout is the table of its data with no masks plus that of its masks with no
data. -/
theorem table_eq_add {n : Nat} (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))) :
    Zk.table data masks =
      addWords (Zk.table data (Vector.replicate _ 0)) (Zk.table (Vector.replicate _ 0) masks) := by
  rw [← table_add, addWords_zero, zero_addWords]

/-! ## The shift of the masks -/

/-- **The simulator's masks for the honest prover's**: the honest masks, plus masks that complete
the difference of the data, plus the simulator's own shift. -/
noncomputable def shiftMasks {n : Nat} (oodPoint : List E) (p : Vector E n) (value : E)
    (completing masks : Vector K (2 ^ (n + 2))) : Vector K (2 ^ (n + 2)) :=
  addWords (addWords masks completing) (fakeMask oodPoint p value)

/-- The shift of the masks is its own inverse. -/
theorem shiftMasks_involutive {n : Nat} (oodPoint : List E) (p : Vector E n) (value : E)
    (completing : Vector K (2 ^ (n + 2))) :
    Function.Involutive (shiftMasks oodPoint p value completing) := fun masks ↦ by
  unfold shiftMasks
  rw [addWords_assoc (addWords masks completing), addWords_comm (fakeMask oodPoint p value),
    ← addWords_assoc (addWords masks completing), addWords_cancel_right, addWords_cancel_right]

/-- **The simulator opens the honest table plus the completed difference of the data**: at the
shifted masks, the simulator's opened table is the honest prover's plus the table of the
difference of the two data with the completing masks. -/
theorem fake_opened_eq {n : Nat} (data : Vector K (2 ^ n)) (oodPoint : List E) (p : Vector E n)
    (value : E) (completing masks : Vector K (2 ^ (n + 2))) :
    (fakePick n).opened (shiftMasks oodPoint p value completing masks) oodPoint p value =
      addWords ((realPick n data).opened masks oodPoint p value)
        (Zk.table (addWords data (fakeData p value)) completing) := by
  simp only [fakePick, realPick, shiftMasks]
  rw [addWords_cancel_right, ← table_add, ← addWords_assoc, addWords_self, zero_addWords]

/-- **The simulator commits the honest value**: if the simulator's shift cancels its data at the
out-of-domain point, and the completing masks cancel the difference of the two data there, then
at the shifted masks the simulator's committed table takes at that point the value of the honest
prover's. -/
theorem fake_committed_eval {n : Nat} (data : Vector K (2 ^ n)) (oodPoint : List E)
    (p : Vector E n) (value : E) (completing masks : Vector K (2 ^ (n + 2)))
    (hshift : evalWords (Zk.table (fakeData p value) (fakeMask oodPoint p value)) oodPoint = 0)
    (hcompleting :
      evalWords (Zk.table (addWords data (fakeData p value)) completing) oodPoint = 0) :
    evalWords ((fakePick n).committed (shiftMasks oodPoint p value completing masks)) oodPoint =
      evalWords ((realPick n data).committed masks) oodPoint := by
  have e1 : (fakePick n).committed (shiftMasks oodPoint p value completing masks) =
      addWords (addWords (Zk.table data masks)
        (Zk.table (addWords data (fakeData p value)) completing))
        (Zk.table (fakeData p value) (fakeMask oodPoint p value)) := by
    simp only [fakePick, shiftMasks]
    rw [← table_add, ← table_add, addWords_assoc data, addWords_cancel_right, addWords_self]
  rw [e1, evalWords_add, evalWords_add, hshift, hcompleting, add_zero, add_zero]
  rfl

/-- **The simulator's shift cancels its data** at an out-of-domain point with no coordinate in
`K`. -/
theorem evalWords_fakeMask {good : (n logInvRate : Nat) → Vector E n → List E → Level0Coins → Prop}
    (alg : AlgFacts good) {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (oodPoint : List E) (hlen : oodPoint.length = n + 2)
    (hood : (oodPoint.all fun x ↦ !inK x) = true) (p : Vector E n) (value : E) :
    evalWords (Zk.table (fakeData p value) (fakeMask oodPoint p value)) oodPoint = 0 := by
  have h := alg.existsOodMask n logInvRate hvalid oodPoint hlen hood (fakeData p value)
  unfold fakeMask
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- **The simulator's data takes the claimed value** at a point that hides the data. -/
theorem evalWords_fakeData {good : (n logInvRate : Nat) → Vector E n → List E → Level0Coins → Prop}
    (alg : AlgFacts good) {n : Nat} (p : Vector E n) (hides : Zk.hides p = true) (value : E) :
    evalWords (fakeData p value) p.toList = value := by
  have h := alg.existsData n p hides value
  unfold fakeData
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

end LeanPcs.Zk

end
