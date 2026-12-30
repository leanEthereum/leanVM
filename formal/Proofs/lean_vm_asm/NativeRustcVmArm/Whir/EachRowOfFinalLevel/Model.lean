module

public import NativeRustcVm.Whir.MathInduced
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVmArm.Spec.Whir

/-!
# What `each_row`'s proofs need of the model

An opened row's lanes fit the output array. The final row condition in `EachRowFinalPost`
equals a query-by-query test: either its authenticated leaf is missing or its folded value
must agree with the residual polynomial at that query.
-/

namespace NativeRustcVmArm.Whir.EachRow

open NativeVm.Model NativeRustcVm

public section

/-- An opened row's lanes fit the output array. -/
theorem lanesOf_size_le (index : Nat) {row : Array UInt64}
    (h : row.size ≤ NativeRustcVm.Transcript.maxLeafWords) :
    (lanesOf index row).size ≤ NativeRustcVm.Whir.laneCap := by
  change row.size ≤ 64 at h
  change _ ≤ 64
  unfold lanesOf
  split
  · simp only [Array.size_append, Array.size_map, Array.size_replicate]
    change row.size + (64 - row.size) ≤ 64
    omega
  · simp [extRow]
    omega

/-- The machine compares all three field limbs. -/
theorem ew_beq (a b : EW) : (a == b) = (a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2) := by
  cases a; cases b
  rw [Bool.eq_iff_iff]
  simp [and_assoc]

/-- The check of query `i`. -/
@[expose] def rowOk (index mu : Nat) (alphas folded : Array EW)
    (q : UInt64) (row : Array UInt64) : Bool :=
  foldRow (lanesOf index row) alphas == novelEval folded (subspaceAtTable (subspaceTable mu) q)
end

@[expose] public section

/-- The check of query `q`: its leaf, and that leaf's `rowOk`. -/
def leafOk (index mu : Nat) (alphas folded : Array EW) (rows : RowsW)
    (q : UInt64) : Bool :=
  (rows.leaf q).elim false (rowOk index mu alphas folded q)

end

public section

theorem list_mapM_all {α β : Type} (f : α → Option β) (g : α → β → Bool) (qs : List α) :
    (qs.mapM f).elim false (fun ws ↦ (qs.zip ws).all fun p ↦ g p.1 p.2) =
      qs.all fun q ↦ (f q).elim false (g q) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.mapM_cons, List.all_cons]
    cases hf : f q with
    | none => rfl
    | some w =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
      revert ih
      cases qs.mapM f with
      | none => intro ih; simp [← ih]
      | some ws => intro ih; simp [← ih]

/-- **The final level's check, query by query.** -/
theorem eachRowFinal_eq (index mu : Nat) (alphas folded : Array EW)
    (qs : Array UInt64) (rows : RowsW) :
    (match qs.mapM rows.leaf with
      | some words => finalOk index mu alphas folded qs words
      | none => false) = qs.all (leafOk index mu alphas folded rows) := by
  unfold finalOk
  rw [Array.mapM_eq_mapM_toList, ← Array.all_toList]
  refine Eq.trans ?_ (list_mapM_all rows.leaf (rowOk index mu alphas folded) qs.toList)
  cases qs.toList.mapM rows.leaf with
  | none => rfl
  | some ws =>
    show ((qs.zip ws.toArray).all _) = _
    rw [← Array.all_toList, Array.toList_zip, List.toList_toArray]
    rfl

/-- A leaf's words. -/
theorem leaf_size {rows : RowsW} {q : UInt64} {w : Array UInt64} (h : rows.leaf q = some w) :
    w.size = rows.width := by
  unfold RowsW.leaf at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [RowsW.leafAt]

/-- Every element checked: `all`. -/
theorem all_of {α : Type} {f : α → Bool} {qs : Array α} {j : Nat} (hj : qs.size ≤ j)
    (h : ∀ i (hi : i < qs.size), i < j → f qs[i] = true) : qs.all f = true :=
  Array.all_eq_true.mpr fun i hi ↦ h i hi (by omega)

/-- An element failing: not `all`. -/
theorem all_false {α : Type} {f : α → Bool} {qs : Array α} {j : Nat} (hj : j < qs.size)
    (h : f qs[j] = false) : qs.all f = false := by
  cases hf : qs.all f
  · rfl
  · rw [Array.all_eq_true.mp hf j hj] at h
    cases h

end

end NativeRustcVmArm.Whir.EachRow
