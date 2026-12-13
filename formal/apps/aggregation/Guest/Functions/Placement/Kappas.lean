/-
  Guest.Functions.Placement.Kappas

  The committed columns, their sizes over the guest's sources, and every committed column's log
  size below `N_COLUMN_LOGS` once the stack is at most `2^MAX_STACK_LOG` (`HypKappa`).
-/

module

public import Guest.Functions.Placement.InterfaceP
import Zkvm.Facts.Layout
import Guest.KernelLit
import Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# The committed columns' sizes

`committedCols nGlobalCols` is every global column but `KECCAK`'s columns with a `q_keccak` slot
and its virtual columns (`committedCols_global`, the specification's `blockCols_194`). Over the
base `[0, log_mem, τ_0, …, τ_5]`, the sources `colKappaSrc`, `colKappaAdj` give exactly
`committedKappas (columnKappas log_mem BYTECODE_LOG τ)` (`committedKappas_columnKappas`).

`hypKappa_holds`: every committed column's `κ` is at most `log2Ceil (stackTotal kappas)`, since
`2^κ` is one of its summands; so below `N_COLUMN_LOGS` once the stack is at most
`2^MAX_STACK_LOG`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
open Common

@[expose] public section

theorem nGlobalCols_eq : nGlobalCols = 194 := by decide +kernel

/-- The committed columns: all but `KECCAK`'s columns with a `q_keccak` slot and its virtual
columns. -/
theorem committedCols_global :
    committedCols nGlobalCols = List.range 66 ++ [80, 81] ++ (List.range 31).map (· + 163) := by
  rw [nGlobalCols_eq]; exact blockCols_194

theorem committedCols_length : (committedCols nGlobalCols).length = nCommittedCols := by
  rw [committedCols_global]; decide +kernel

theorem columnKappas_length (lm lb : ℕ) (hs : List ℕ) : (columnKappas lm lb hs).length = nGlobalCols := by
  simp only [nGlobalCols, columnKappas, List.length_append, List.length_cons, List.length_nil,
    List.length_flatMap, List.length_replicate]

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by decide +kernel

/-- `committedKappas_columnKappas` over six heights, as functions, checked by the kernel alone:
the elaborator's unifier compares the two lists far more slowly. -/
private kernel_rfl committedKappas_columnKappas_fn :
    (fun lm h0 h1 h2 h3 h4 h5 =>
        committedKappas (columnKappas lm guestLogBytecode [h0, h1, h2, h3, h4, h5])) =
      fun lm h0 h1 h2 h3 h4 h5 => (List.range nCommittedCols).map fun c ↦
        (0 :: lm :: [h0, h1, h2, h3, h4, h5]).getD (colKappaSrc c) 0 + colKappaAdj c

/-- **The guest's sizes are the specification's**: column `c`'s source and adjustment over the
base `[0, log_mem, τ_0, …, τ_5]` give `committedKappas (columnKappas log_mem BYTECODE_LOG τ)`. -/
theorem committedKappas_columnKappas (lm : ℕ) (hs : List ℕ) (hl : hs.length = nPlaceTables) :
    committedKappas (columnKappas lm guestLogBytecode hs) =
      (List.range nCommittedCols).map fun c ↦ (0 :: lm :: hs).getD (colKappaSrc c) 0 +
        colKappaAdj c := by
  obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ :
      ∃ h0 h1 h2 h3 h4 h5, hs = [h0, h1, h2, h3, h4, h5] := by
    match hs, hl with
    | [h0, h1, h2, h3, h4, h5], _ => exact ⟨h0, h1, h2, h3, h4, h5, rfl⟩
  exact congrArg (· lm h0 h1 h2 h3 h4 h5) committedKappas_columnKappas_fn

theorem committedKappas_length (kappas : List ℕ) (h : kappas.length = nGlobalCols) :
    (committedKappas kappas).length = nCommittedCols := by
  rw [committedKappas, List.length_map, h, committedCols_length]

theorem tb_le_log2Ceil_of_two_pow_le {k N : ℕ} (h : 2 ^ k ≤ N) : k ≤ log2Ceil N := by
  by_contra hlt
  have h1 := log2Ceil_le_iff.mp (show log2Ceil N ≤ k - 1 by omega)
  have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem tb_single_le_sum_map (l : List ℕ) (c : ℕ) (hc : c < l.length) :
    2 ^ l.getD c 0 ≤ (l.map (2 ^ ·)).sum := by
  rw [List.getD_eq_getElem _ _ hc]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hc, rfl⟩)

/-- Past the committed columns, a column's key is the last one's past them (`getD`'s default). -/
theorem colKappaKey_of_ge {c : ℕ} (h : nCommittedCols ≤ c) :
    colKappaKey c = colKappaKey nCommittedCols := by
  unfold colKappaKey
  rw [List.getD_eq_default _ _ (by rw [committedCols_length]; exact h),
    List.getD_eq_default _ _ (by rw [committedCols_length])]

private theorem colKappa_upto : ∀ c < nCommittedCols + 1, colKappaSrc c < 8 ∧
    colKappaAdj c = if c = 3 then guestLogBytecode else if c = 4 then qkeccakSlotBits else 0 := by
  decide +kernel

/-- Every column's source is a `kappa_base` entry: `0`, `1` or `2 + t`, `t < N_TABLES`. -/
theorem colKappaSrc_lt (c : ℕ) : colKappaSrc c < 8 := by
  by_cases h : c < nCommittedCols
  · exact (colKappa_upto c (by omega)).1
  · rw [colKappaSrc, colKappaKey_of_ge (by omega)]
    exact (colKappa_upto nCommittedCols (by omega)).1

/-- Only the bytecode's column (`3`) and `q_keccak` (`4`) add to their source's log size. -/
theorem colKappaAdj_eq (c : ℕ) :
    colKappaAdj c = if c = 3 then guestLogBytecode else if c = 4 then qkeccakSlotBits else 0 := by
  by_cases h : c < nCommittedCols
  · exact (colKappa_upto c (by omega)).2
  · have h99 : nCommittedCols = 99 := rfl
    have hadj : colKappaAdj c = colKappaAdj nCommittedCols := by
      unfold colKappaAdj; rw [colKappaKey_of_ge (by omega)]
    rw [hadj, (colKappa_upto nCommittedCols (by omega)).2]
    simp [h99, show c ≠ 3 by omega, show c ≠ 4 by omega]

theorem colKappaSrc_three : colKappaSrc 3 = 0 := by decide +kernel

theorem colKappaSrc_four : colKappaSrc 4 = 7 := by decide +kernel

/-- **Every committed column's `κ` is below `N_COLUMN_LOGS`** once the stack is at most
`2^MAX_STACK_LOG`. -/
theorem hypKappa_holds : HypKappa := by
  intro kappas hl h30 c hc
  have hcl : c < (committedKappas kappas).length := by
    rw [committedKappas_length _ hl]; exact hc
  have := tb_le_log2Ceil_of_two_pow_le (tb_single_le_sum_map _ c hcl)
  rw [← stackTotal] at this
  have hb : placeMaxStackLog < nColumnLogs := by decide
  omega

end
end LeanVM.Guest.Functions.Tables
