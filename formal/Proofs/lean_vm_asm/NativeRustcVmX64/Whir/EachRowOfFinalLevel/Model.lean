module

public import NativeRustcVm.Whir.MathInduced
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVmX64.Spec.Whir

/-! Model lemmas shared by the final and non-final row iterators. -/

namespace NativeRustcVmX64.Whir.EachRow

open NativeVm.Model NativeRustcVm
open NativeRustcVm.Whir (pairsOf PairsAt)
public section

theorem pairsOf_of_pairsAt {d : Mem 64} {a : BitVec 64} {ps : List (UInt64 × UInt64)}
    (h : PairsAt d a ps) : pairsOf d a ps.length = ps := NativeRustcVm.Whir.pairsOf_of_pairsAt h

theorem lanesOf_size_le (index : Nat) (row : Array UInt64) (h : row.size ≤ 64) :
    (lanesOf index row).size ≤ 64 := by
  unfold lanesOf
  split
  · rw [Array.size_append, Array.size_map, Array.size_replicate]
    change row.size + (64 - row.size) ≤ 64
    omega
  · simp [extRow]
    omega

theorem leaf_size {rows : RowsW} {q : UInt64} {w : Array UInt64} (h : rows.leaf q = some w) :
    w.size = rows.width := by
  unfold RowsW.leaf at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [RowsW.leafAt]

end

@[expose] public section

abbrev rowOk (index mu : Nat) (alphas folded : Array EW) (q : UInt64) (row : Array UInt64) : Bool :=
  foldRow (lanesOf index row) alphas == novelEval folded (subspaceAtTable (subspaceTable mu) q)

/-- Read the authenticated leaf before testing the residual identity. -/
def leafOk (index mu : Nat) (alphas folded : Array EW) (rows : RowsW) (q : UInt64) : Bool :=
  (rows.leaf q).elim false (rowOk index mu alphas folded q)

/-- The non-final worker keeps both the partial batch and the next power of λ. -/
def nextPartial (index : Nat) (alphas : Array EW) (words : Array (Array UInt64)) (lambda : EW) (j : Nat) : EW × EW :=
  (words.toList.take j).foldl (fun (acc : EW × EW) row ↦
    (acc.1 + acc.2 * foldRow (lanesOf index row) alphas, acc.2 * lambda)) (0, 1)

end

public section

private theorem list_mapM_all {α β : Type} (f : α → Option β) (g : α → β → Bool) (qs : List α) :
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

/-- Checking the authenticated rows is equivalent to checking each query separately. -/
theorem eachRowFinal_eq (index mu : Nat) (alphas folded : Array EW) (qs : Array UInt64) (rows : RowsW) :
    NativeRustcVmX64.eachRowFinal index mu alphas folded qs rows = qs.all (leafOk index mu alphas folded rows) := by
  unfold NativeRustcVmX64.eachRowFinal finalOk
  rw [Array.mapM_eq_mapM_toList, ← Array.all_toList]
  refine Eq.trans ?_ (list_mapM_all rows.leaf (rowOk index mu alphas folded) qs.toList)
  cases qs.toList.mapM rows.leaf with
  | none => rfl
  | some ws =>
    show ((qs.zip ws.toArray).all _) = _
    rw [← Array.all_toList, Array.toList_zip]
    simp only [Option.elim_some]

variable {index : Nat} {alphas : Array EW} {words : Array (Array UInt64)} {lambda : EW}

theorem nextPartial_zero : nextPartial index alphas words lambda 0 = (0, 1) := rfl

theorem nextPartial_succ {j : Nat} (hj : j < words.size) :
    nextPartial index alphas words lambda (j + 1) =
      let acc := nextPartial index alphas words lambda j
      (acc.1 + acc.2 * foldRow (lanesOf index words[j]) alphas, acc.2 * lambda) := by
  rw [nextPartial, nextPartial, List.take_add_one, List.foldl_append]
  simp [hj]

theorem batchedOf_eq : batchedOf index alphas words lambda = (nextPartial index alphas words lambda words.size).1 := by
  simp only [batchedOf, sumWithPowers, nextPartial, List.take_of_length_le (by simp : words.toList.length ≤ words.size)]
  rw [← Array.foldl_toList]

end

end NativeRustcVmX64.Whir.EachRow
