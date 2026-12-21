module

public import ProverAsm.Runtime.Order

/-!
# The determinism schema on `g_powers`

`primitives::field::g_powers(n)` (`crates/prover/primitives/src/field/mod.rs`) fills `n` slots with
`g^0, …, g^(n-1)` through `parallel::chunks_mut(v, CHUNK, …)`: task `ci` seeds `acc` with
`g_pow(ci·4096)`, then writes `acc` to each slot of its chunk in order and multiplies `acc` by `g`
(`mul_by_g`). In the pinned assembly the dispatch's trampoline is
`parallel::for_each::<for_each_chunks_mut<…, chunks_mut<…, g_powers::{closure#0}::{closure#0}>>>
::{closure#0}`, whose claims run the tasks of `[start, stop)` in order (`loopEff`).

This module models the task on a buffer of slots (`gPowersTask`, with the field abstract: `gPow k`
is `g_pow(k)` and `mulG` is `mul_by_g`) and proves that every tiling of the tasks among any number
of workers, in every order that keeps each worker's claims in order, fills slot `j < n` with
`gPow j` and leaves the others (`gPowers_deterministic`). It assumes `mulG (gPow k) = gPow (k + 1)`,
the field fact that `g_pow` is a power of `g`, which is the field library's.
-/

namespace ProverAsm.Runtime

public section

variable {F : Type}

/-- The buffer `v` with slot `i` set to `x`. -/
def setAt (v : Nat → F) (i : Nat) (x : F) : Nat → F := fun j ↦ if j = i then x else v j

/-- `g_powers`'s task `ci` on `n` slots: `acc` starts at `gPow (ci·4096)`; each slot of the chunk,
in order, gets `acc`, then `acc` becomes `mulG acc`. -/
def gPowersTask (gPow : Nat → F) (mulG : F → F) (n ci : Nat) (v : Nat → F) : Nat → F :=
  ((List.range' (4096 * ci) (min n (4096 * (ci + 1)) - 4096 * ci)).foldl
    (fun (st : F × (Nat → F)) i ↦ (mulG st.1, setAt st.2 i st.1)) (gPow (4096 * ci), v)).2

variable {gPow : Nat → F} {mulG : F → F}

theorem fill_range' (hg : ∀ k, mulG (gPow k) = gPow (k + 1)) :
    ∀ (k s : Nat) (v : Nat → F),
      (List.range' s k).foldl (fun (st : F × (Nat → F)) i ↦ (mulG st.1, setAt st.2 i st.1))
          (gPow s, v) = (gPow (s + k), fun j ↦ if s ≤ j ∧ j < s + k then gPow j else v j)
  | 0, s, v => by
    simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
    refine Prod.ext rfl (funext fun j ↦ ?_)
    show v j = if s ≤ j ∧ j < s then gPow j else v j
    rw [ite_eq_right]
    omega
  | k + 1, s, v => by
    rw [List.range'_succ, List.foldl_cons, hg, fill_range' hg k (s + 1)]
    refine Prod.ext (by simp only; congr 1; omega) (funext fun j ↦ ?_)
    simp only [setAt]
    by_cases h1 : s + 1 ≤ j ∧ j < s + 1 + k
    · rw [ite_eq_left h1, ite_eq_left]
      omega
    · by_cases h2 : j = s
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left]
        omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right]
        omega

/-- A task writes `gPow j` to each slot `j` of its chunk. -/
theorem gPowersTask_eq (hg : ∀ k, mulG (gPow k) = gPow (k + 1)) (n ci : Nat) (v : Nat → F) :
    gPowersTask gPow mulG n ci v = fun j ↦
      if 4096 * ci ≤ j ∧ j < min n (4096 * (ci + 1)) then gPow j else v j := by
  rw [gPowersTask, fill_range' hg]
  funext j
  show (if _ then _ else _) = _
  by_cases h : 4096 * ci ≤ j ∧ j < min n (4096 * (ci + 1))
  · rw [ite_eq_left h, ite_eq_left]
    omega
  · rw [ite_eq_right h, ite_eq_right]
    omega

/-- The first `t` tasks fill the slots below `min n (t·4096)`. -/
theorem gPowers_prefix (hg : ∀ k, mulG (gPow k) = gPow (k + 1)) (n : Nat) :
    ∀ (t : Nat) (v : Nat → F),
      (List.range t).foldl (fun d i ↦ gPowersTask gPow mulG n i d) v =
        fun j ↦ if j < min n (4096 * t) then gPow j else v j
  | 0, v => by funext j; simp
  | t + 1, v => by
    rw [List.range_succ, List.foldl_append, gPowers_prefix hg n t, List.foldl_cons,
      List.foldl_nil, gPowersTask_eq hg]
    funext j
    by_cases h1 : 4096 * t ≤ j ∧ j < min n (4096 * (t + 1))
    · rw [ite_eq_left h1, ite_eq_left]
      omega
    · by_cases h2 : j < min n (4096 * t)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left]
        omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right]
        omega

/-- Two tasks write their own slots with values that do not depend on the buffer, so they
commute. -/
theorem gPowersTask_comm (hg : ∀ k, mulG (gPow k) = gPow (k + 1)) (n : Nat) :
    ∀ i j, i ≠ j → ∀ v : Nat → F,
      gPowersTask gPow mulG n i (gPowersTask gPow mulG n j v) =
        gPowersTask gPow mulG n j (gPowersTask gPow mulG n i v) := by
  intro i j _ v
  simp only [gPowersTask_eq hg]
  funext x
  by_cases hi : 4096 * i ≤ x ∧ x < min n (4096 * (i + 1)) <;>
    by_cases hj : 4096 * j ≤ x ∧ x < min n (4096 * (j + 1))
  · rw [ite_eq_left hi, ite_eq_left hj]
  · rw [ite_eq_left hi, ite_eq_right hj, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_left hj, ite_eq_left hj]
  · rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right hj, ite_eq_right hi]

/-- **`g_powers` is deterministic**: every tiling of its `⌈n / 4096⌉` tasks among `T` workers, in
every order that keeps each worker's claims in order, fills slot `j < n` with `gPow j` and leaves
the other slots. -/
theorem gPowers_deterministic (hg : ∀ k, mulG (gPow k) = gPow (k + 1)) {T n : Nat}
    {cs π : List Claim} (ht : Tiles T 0 ((n + 4096 - 1) / 4096) cs) (hr : Reorder cs π)
    (v : Nat → F) :
    runClaims (loopEff (gPowersTask gPow mulG n)) π v = fun j ↦ if j < n then gPow j else v j := by
  rw [forEach_deterministic _ (gPowersTask_comm hg n) ht hr, gPowers_prefix hg]
  funext j
  by_cases h : j < n
  · rw [ite_eq_left h, ite_eq_left]
    omega
  · rw [ite_eq_right h, ite_eq_right]
    omega

end

end ProverAsm.Runtime
