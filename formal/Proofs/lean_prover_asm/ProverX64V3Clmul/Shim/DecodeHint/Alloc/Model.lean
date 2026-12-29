module

public import ProverX64V3Clmul.Shim.DecodeHint.ModelSplit

/-!
# `decodeHint` on `AllocArm`

Kind `4` reads the count `n` (word `4`) below `2^32` and at most the sizes left, allocates the
sizes' `Vec<u32>` (one answer, `vec_with`'s), takes the first `n` sizes, each below `2^32`, then
words `2` and `3` below `2^32`; it leaves the sizes after the first `n`. `alloc_big`, `alloc_short`,
`alloc_failed`, `alloc_size`, `alloc_word` and `alloc_ok` are `decodeHint`'s results on its paths.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open ProverAsm.Model.Shim ProverAsm.Model.Execute

@[expose] public section

variable {w : Nat → Nat} {names : List String} {arms : List Nat}

/-- **`AllocArm`'s match** past the count's checks: the allocation, the sizes, words `2` and `3`. -/
theorem armPart_4 (hK : w 1 = 4) (hn : w 4 < 2 ^ 32) (hle : w 4 ≤ arms.length) :
    armPart (recOf w) names arms = (reserve >>= fun _ ↦ (arms.take (w 4)).mapM u32Of >>= fun sz ↦
      u32Of (w 2) >>= fun a ↦ u32Of (w 3) >>= fun b ↦
        pure (RHint.allocArm a b sz, 3, arms.drop (w 4))) := by
  have hle' : ¬ arms.length < w 4 := Nat.not_lt.mpr hle
  simp only [armPart, getD_recOf' w 1, getD_recOf' w 2, getD_recOf' w 3, getD_recOf' w 4, hK,
    Nat.reduceAdd, u32Of_pos hn, pure_bind, hle', ↓reduceIte]

/-- **The count not below `2^32`**: `BAD_INPUT`. -/
theorem alloc_big (hK : w 1 = 4) (hn : ¬ w 4 < 2 ^ 32) :
    armPart (recOf w) names arms = fail badInput := by
  simp only [armPart, getD_recOf' w 1, getD_recOf' w 4, hK, Nat.reduceAdd, u32Of_neg hn, fail_bind]

/-- **Fewer sizes left than the count**: `BAD_INPUT`. -/
theorem alloc_short (hK : w 1 = 4) (hn : w 4 < 2 ^ 32) (hlt : arms.length < w 4) :
    armPart (recOf w) names arms = fail badInput := by
  simp only [armPart, getD_recOf' w 1, getD_recOf' w 4, hK, Nat.reduceAdd, u32Of_pos hn, pure_bind,
    hlt, ↓reduceIte, fail_bind]

/-- **The allocation failed**: `ALLOC_FAILED`, on the answer `false`. -/
theorem alloc_failed (hK : w 1 = 4) (hn : w 4 < 2 ^ 32) (hle : w 4 ≤ arms.length) :
    Consumes (decodeHint (recOf w) names arms) [false] (.error allocFailed) := by
  rw [decodeHint_recOf, armPart_4 hK hn hle, bind_assoc]
  exact Consumes.bind_error Consumes.reserve_false

/-- After the allocation, the rest of the match failing with `s`: the whole fails, on `true`. -/
theorem alloc_rest_fail {s : Nat} (hK : w 1 = 4) (hn : w 4 < 2 ^ 32) (hle : w 4 ≤ arms.length)
    (hrest : ((arms.take (w 4)).mapM u32Of >>= fun sz ↦ u32Of (w 2) >>= fun a ↦ u32Of (w 3) >>=
      fun b ↦ (pure (RHint.allocArm a b sz, 3, arms.drop (w 4)) : Dec _)) = fail s) :
    Consumes (decodeHint (recOf w) names arms) [true] (.error s) := by
  rw [decodeHint_recOf, armPart_4 hK hn hle]
  refine Consumes.bind_error ?_
  have := Consumes.bind (o' := []) Consumes.reserve_true (f := fun _ ↦
    ((arms.take (w 4)).mapM u32Of >>= fun sz ↦ u32Of (w 2) >>= fun a ↦ u32Of (w 3) >>= fun b ↦
      (pure (RHint.allocArm a b sz, 3, arms.drop (w 4)) : Dec _))) (r := .error s)
    (by rw [hrest]; exact Consumes.fail s)
  rwa [List.append_nil] at this

/-- **A size not below `2^32`**: `BAD_INPUT`, on the answer `true`. -/
theorem alloc_size (hK : w 1 = 4) (hn : w 4 < 2 ^ 32) (hle : w 4 ≤ arms.length)
    (hbad : ∃ x ∈ arms.take (w 4), ¬ x < 2 ^ 32) :
    Consumes (decodeHint (recOf w) names arms) [true] (.error badInput) :=
  alloc_rest_fail hK hn hle (by rw [mapM_u32Of_neg hbad, fail_bind])

/-- **The sizes below `2^32`, word `2` or `3` not**: `BAD_INPUT`, on the answer `true`. -/
theorem alloc_word (hK : w 1 = 4) (hn : w 4 < 2 ^ 32) (hle : w 4 ≤ arms.length)
    (hsz : ∀ x ∈ arms.take (w 4), x < 2 ^ 32) (hbad : ¬ (w 2 < 2 ^ 32 ∧ w 3 < 2 ^ 32)) :
    Consumes (decodeHint (recOf w) names arms) [true] (.error badInput) := by
  refine alloc_rest_fail hK hn hle ?_
  rw [mapM_u32Of_pos hsz, pure_bind]
  by_cases h2 : w 2 < 2 ^ 32
  · rw [u32Of_pos h2, pure_bind, u32Of_neg fun h3 ↦ hbad ⟨h2, h3⟩, fail_bind]
  · rw [u32Of_neg h2, fail_bind]

/-- **`AllocArm`'s hint**, on the answer `true`: the first `n` sizes, the rest left. -/
theorem alloc_ok (hK : w 1 = 4) (hn : w 4 < 2 ^ 32) (hle : w 4 ≤ arms.length)
    (hsz : ∀ x ∈ arms.take (w 4), x < 2 ^ 32) (h2 : w 2 < 2 ^ 32) (h3 : w 3 < 2 ^ 32) :
    Consumes (armPart (recOf w) names arms) [true]
      (.ok (RHint.allocArm (w 2) (w 3) (arms.take (w 4)), 3, arms.drop (w 4))) := by
  rw [armPart_4 hK hn hle]
  have := Consumes.bind (o' := []) Consumes.reserve_true (f := fun _ ↦
    ((arms.take (w 4)).mapM u32Of >>= fun sz ↦ u32Of (w 2) >>= fun a ↦ u32Of (w 3) >>= fun b ↦
      (pure (RHint.allocArm a b sz, 3, arms.drop (w 4)) : Dec _)))
    (r := .ok (RHint.allocArm (w 2) (w 3) (arms.take (w 4)), 3, arms.drop (w 4))) (by
      rw [mapM_u32Of_pos hsz, pure_bind, u32Of_pos h2, pure_bind, u32Of_pos h3, pure_bind]
      exact Consumes.pure _)
  rwa [List.append_nil] at this

end

end ProverX64V3Clmul.Shim.DecodeHint
