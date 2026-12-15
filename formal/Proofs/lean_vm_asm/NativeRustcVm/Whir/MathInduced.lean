module

public import NativeVm.Model.Whir
public import NativeRustcVm.Whir.Rep
public import NativeRustcVm.Arrays.ReadLemmas
import NativeRustcVm.Transcript.Frame

/-!
# `induced_weight` as `whir.rs` computes it

`induced_weight` sums, query by query (`indTot`, `indTot_succ`), the weight times the factors
`1 + (1 ⊕ What_i)·r_i` over the point and the query's `What`s, one at a time (`indProd`,
`indProd_succ`); the factor is the limbs' `kmul` by `1 ⊕ What_i`, `1` added to the low one
(`indFactor_eq`). The pairs of the subspace table in memory read back as themselves
(`pairsOf_of_pairsAt`).
-/

namespace NativeRustcVm.Whir

open NativeVm.Model

@[expose] public section

/-- A factor `1 + (1 ⊕ v)·c`. -/
def indFactor (c : EW) (v : UInt64) : EW := 1 + EW.scale (1 ^^^ v) c

/-- The product of the weight and the first `t` factors. -/
def indProd (point : Array EW) (what : Array UInt64) (w : EW) (t : Nat) : EW :=
  ((point.toList.zip what.toList).take t).foldl (fun p cv ↦ p * indFactor cv.1 cv.2) w

/-- The weighted sum and the next power after the first `j` queries. -/
def indTot (mu : Nat) (queries : Array UInt64) (lambda : EW) (point : Array EW) (j : Nat) : EW × EW :=
  (queries.toList.take j).foldl (fun (acc : EW × EW) q ↦
    let what := subspaceAt mu q
    (acc.1 + indProd point what acc.2 (min point.size what.size), acc.2 * lambda)) (0, 1)

end

public section

/-- The factor as the code computes it. -/
theorem indFactor_eq (c : EW) (v : UInt64) :
    indFactor c v = ⟨kmul (1 ^^^ v) c.c0 ^^^ 1, kmul (1 ^^^ v) c.c1, kmul (1 ^^^ v) c.c2⟩ := by
  show (⟨1 ^^^ kmul (1 ^^^ v) c.c0, 0 ^^^ kmul (1 ^^^ v) c.c1,
    0 ^^^ kmul (1 ^^^ v) c.c2⟩ : EW) = _
  rw [UInt64.xor_comm 1, UInt64.zero_xor, UInt64.zero_xor]

theorem indProd_zero (point : Array EW) (what : Array UInt64) (w : EW) :
    indProd point what w 0 = w := by
  simp [indProd]

theorem indProd_succ (point : Array EW) (what : Array UInt64) (w : EW) {t : Nat}
    (h1 : t < point.size) (h2 : t < what.size) :
    indProd point what w (t + 1) = indProd point what w t * indFactor point[t] what[t] := by
  rw [indProd, indProd, List.take_add_one, List.foldl_append]
  simp [h1, h2]

/-- The full product. -/
theorem indProd_full (point : Array EW) (what : Array UInt64) (w : EW) :
    (point.zip what).foldl
        (fun product (challenge, value) ↦ product * (1 + EW.scale (1 ^^^ value) challenge)) w =
      indProd point what w (min point.size what.size) := by
  rw [indProd, List.take_of_length_le (by simp), ← Array.foldl_toList, Array.toList_zip]
  rfl

theorem indTot_zero (mu : Nat) (queries : Array UInt64) (lambda : EW) (point : Array EW) :
    indTot mu queries lambda point 0 = (0, 1) := rfl

theorem indTot_succ (mu : Nat) (queries : Array UInt64) (lambda : EW) (point : Array EW) {j : Nat}
    (hj : j < queries.size) :
    indTot mu queries lambda point (j + 1) =
      let acc := indTot mu queries lambda point j
      let what := subspaceAt mu queries[j]
      (acc.1 + indProd point what acc.2 (min point.size what.size), acc.2 * lambda) := by
  rw [indTot, indTot, List.take_add_one, List.foldl_append]
  simp [hj]

/-- `inducedWeight` is the weighted sum after all queries. -/
theorem inducedWeight_eq (mu : Nat) (queries : Array UInt64) (lambda : EW) (point : Array EW) :
    inducedWeight mu queries lambda point = (indTot mu queries lambda point queries.size).1 := by
  simp only [inducedWeight, sumWithPowers, indTot, subspaceAt, indProd_full,
    List.take_of_length_le (by simp : queries.toList.length ≤ queries.size)]
  rw [← Array.foldl_toList]

/-- The pairs of a table read back at their two-word stride. -/
theorem pairsOf_of_pairsAt {d : Mem 64} {p : BitVec 64} {ps : List (UInt64 × UInt64)}
    (h : PairsAt d p ps) : pairsOf d p ps.length = ps := by
  have hp {p ps} (h : PairsAt d p ps) (i : Nat) (hi : i < ps.length) :
      WordAt d (Transcript.off p (16 * i)) ps[i].1 ∧
        WordAt d (Transcript.off p (16 * i + 8)) ps[i].2 := by
    induction ps generalizing p i with
    | nil => simp at hi
    | cons x xs ih =>
      have h' : WordsAt d p (x.1 :: x.2 :: pairWords xs) := h
      rw [Transcript.wordsAt_cons, Transcript.wordsAt_cons, Transcript.off_off] at h'
      rcases i with _ | i
      · simpa only [Nat.mul_zero, Nat.zero_add, Transcript.off_zero, List.getElem_cons_zero]
          using And.intro h'.1 h'.2.1
      · obtain ⟨h0, h1⟩ := ih (p := Transcript.off p 16) h'.2.2 i (by simpa using hi)
        simp only [Transcript.off_off] at h0 h1
        rw [show 16 + 16 * i = 16 * (i + 1) by omega] at h0
        rw [show 16 + (16 * i + 8) = 16 * (i + 1) + 8 by omega] at h1
        exact ⟨h0, h1⟩
  apply List.ext_getElem
  · simp [pairsOf]
  · intro i _ hi
    simp [pairsOf, wordOf_of_wordAt (hp h i hi).1, wordOf_of_wordAt (hp h i hi).2]

end

end NativeRustcVm.Whir
