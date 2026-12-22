module

public import ProverAsm.Model.Table.Top
public import ProverAsm.Model.Witness.Columns.Equiv
import Mathlib.Tactic.IntervalCases

/-!
# The witness model gives the table phase's columns

`ColsOk_colsOf`: the specification's instance columns (`colsOf`) hold every table's columns, `2^τ`
values each, at its log-heights. `ColsOk_of_witness`: so do the witness build's columns
(`Witness::columns`, `build_eq`), which `tableFast` reads in the specification's prover.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Witness.Columns

theorem width_tables {t : Nat} (ht : t < 6) : (tables.getD t default).width = tableWidths.getD t 0 := by
  interval_cases t <;> rfl

/-- **The instance's columns hold the tables' columns.** -/
theorem ColsOk_colsOf {κ : Nat} (img : MemoryImage κ) (acc : Rows) (logs : List Nat) :
    ColsOk (colsOf img acc logs) logs := by
  intro t ht
  rw [width_tables ht]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have : (colsOf img acc logs).size = 210 := by simp [colsOf]
    rw [this, globalColumnBases_eq, tableWidths_eq]
    interval_cases t <;> simp
  · rw [colsOf_table img acc logs ht hi, tableCol]
    split
    · rename_i h
      rw [h.1]
      simp [keccakOutColumn]; rfl
    · simp [tableColumn]

/-- **The witness build's columns hold the tables' columns**, at the layout's log-heights. -/
theorem ColsOk_of_witness {κ : Nat} (img : MemoryImage κ) (acc : Rows) (bytecode : List K)
    (L : Layout) (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    (r : Run) (hr : RunAgrees img acc r) (fill : Nat → Nat → Array K)
    (hfill : ∀ t < 6, ∀ i < tableWidths.getD t 0, fill t i = tableCol acc L.tableLogHeights t i)
    (chunk : Nat) (hchunk : 0 < chunk) :
    ∃ w, build chunk fill r (StackLayout.ofLayout L) = some w ∧
      ColsOk (w.columns (StackLayout.ofLayout L)) L.tableLogHeights := by
  obtain ⟨w, hw, hcols, -, -⟩ := build_eq img acc bytecode L hL hmem hbc r hr fill hfill chunk hchunk
  exact ⟨w, hw, hcols ▸ ColsOk_colsOf img acc L.tableLogHeights⟩

end ProverAsm.Model.Table

end
