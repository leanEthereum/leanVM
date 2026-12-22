module

public import ProverAsm.Contract.Bus.Equiv

/-!
# The bus's statements mean what they say

- `leavesOf_exists`: three trees' leaves, their depth and their roots meet the conditions that
  `gkr::prove_products_with`'s contract (`ProverAsm.Statement.Bus.X64.ProductsPre`) takes of them together:
  `LeavesOf`, the first tree `log2Ceil` deep, the first two roots equal.
- `tables_exist`: six tables meet the conditions that `table_sumcheck::prove`'s contract (`TablePre`) takes of
  them together, and their setup holds the model's facts (`setupOf_ok`), so the contract's transcript is the
  model's (`prove_spec`).
-/

public section

namespace ProverAsm.Witness.Bus

open LeanVM.Parameters LeanVM.Prover ProverAsm.Statement.Bus ProverAsm.Contract.Bus

theorem storesLevel_one : StoresLevel [1] #[1] := by
  refine ⟨by decide, by decide, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  rfl

/-- **Three trees' leaves meet `prove_products_with`'s conditions together.** -/
theorem leavesOf_exists : ∃ (D : Nat) (P : Fin 3 → Array E) (l : Fin 3 → LeafVecs),
    (∀ t, LeavesOf (P t) D (l t)) ∧ D = LeanVM.log2Ceil (l 0).values.length ∧
    ((treeLayers D (P 1)).getD D #[]).getD 0 0 = ((treeLayers D (P 0)).getD D #[]).getD 0 0 :=
  ⟨0, fun _ ↦ #[1], fun _ ↦ ⟨[1], [1], [1], []⟩,
    fun _ ↦ ⟨rfl, storesLevel_one, nofun, nofun, List.Pairwise.nil, nofun⟩, rfl, rfl⟩

/-- A table of one row, one column of zeros, summand its column. -/
def oneRow : TableInputData := ⟨0, [[0]], [1], [], 0⟩

/-- **Six tables meet `table_sumcheck::prove`'s conditions together**, and their setup holds the model's facts. -/
theorem tables_exist : ∃ ts : List TableInputData, ts.length = 6 ∧
    (∀ t ∈ ts, (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length) ∧
    (ts.map (·.tau)).foldl max 0 ≤ ([] : List E).length ∧ (setupOf [] ts).Ok := by
  have hshape : ∀ t ∈ List.replicate 6 oneRow, (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length := by
    intro t ht
    rw [List.eq_of_mem_replicate ht]
    exact ⟨by simp [oneRow], by simp [oneRow]⟩
  have hn : ((List.replicate 6 oneRow).map (·.tau)).foldl max 0 ≤ ([] : List E).length := by
    simp [oneRow]
  exact ⟨_, rfl, hshape, hn, (setupOf_ok [] _ rfl hshape hn).1⟩

end ProverAsm.Witness.Bus

end
