/-
  LeanVM.Guest.B1.Placement.Kappas

  The committed columns, their sizes over the guest's sources, and every committed column's log
  size below `N_COLUMN_LOGS` once the stack is at most `2^MAX_STACK_LOG` (`HypKappa`).
-/

module

public import LeanVM.Guest.B1.Placement.InterfaceP
import LeanVM.Facts.Layout
import LeanVM.Guest.KernelLit
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import LeanVM.Guest.LitRef

/-!
# The committed columns' sizes

`committedCols nGlobalCols` is every global column but `KECCAK`'s columns with a `q_keccak` slot
and its virtual columns (`committedCols_global`). Over the
base `[0, log_mem, τ_0, …, τ_5]`, the sources `colKappaSrc`, `colKappaAdj` give exactly
`committedKappas (columnKappas log_mem BYTECODE_LOG τ)` (`committedKappas_columnKappas`).

`hypKappa_holds`: every committed column's `κ` is below `log2Ceil (stackTotal kappas)`, since
`2^κ` is one of its summands and the others are positive; so below `N_COLUMN_LOGS` once the
stack is at most `2^MAX_STACK_LOG`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem nGlobalCols_eq : nGlobalCols = 208 := by decide +kernel

/-- The committed columns: all but `KECCAK`'s columns with a `q_keccak` slot and its virtual
columns. -/
theorem committedCols_global :
    committedCols nGlobalCols = List.range 71 ++ [85, 86, 87, 88] ++ (List.range 31).map (· + 177) := by
  rw [nGlobalCols_eq, committedCols]; decide +kernel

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

theorem tb_lt_log2Ceil_of_two_pow_lt {k N : ℕ} (h : 2 ^ k < N) : k < log2Ceil N := by
  by_contra hle
  have := log2Ceil_le_iff.mp (show log2Ceil N ≤ k by omega)
  omega

/-- A list of at least two entries: each entry's power of two is below the sum of all. -/
theorem tb_single_lt_sum_map : ∀ (l : List ℕ) (c : ℕ), c < l.length → 2 ≤ l.length →
    2 ^ l.getD c 0 < (l.map (2 ^ ·)).sum
  | [], _, h, _ => absurd h (by simp)
  | [_], 0, _, h => absurd h (by simp)
  | _ :: b :: t, 0, _, _ => by
    simp only [List.getD_cons_zero, List.map_cons, List.sum_cons]
    have := Nat.one_le_two_pow (n := b)
    omega
  | a :: t, c + 1, hc, _ => by
    simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
    have := tb_single_le_sum_map t c (by simpa using hc)
    have := Nat.one_le_two_pow (n := a)
    omega

/-- Past the committed columns, a column's key is the last one's past them (`getD`'s default). -/
theorem colKappaKey_of_ge {c : ℕ} (h : nCommittedCols ≤ c) :
    colKappaKey c = colKappaKey nCommittedCols := by
  unfold colKappaKey
  rw [List.getD_eq_default _ _ (by rw [committedCols_length]; exact h),
    List.getD_eq_default _ _ (by rw [committedCols_length])]

private theorem colKappa_upto : ∀ c < nCommittedCols + 1, colKappaSrc c < 8 ∧
    colKappaAdj c = if c = 4 then guestLogBytecode else if c = 5 then qkeccakSlotBits else 0 := by
  decide +kernel

/-- Every column's source is a `kappa_base` entry: `0`, `1` or `2 + t`, `t < N_TABLES`. -/
theorem colKappaSrc_lt (c : ℕ) : colKappaSrc c < 8 := by
  by_cases h : c < nCommittedCols
  · exact (colKappa_upto c (by omega)).1
  · rw [colKappaSrc, colKappaKey_of_ge (by omega)]
    exact (colKappa_upto nCommittedCols (by omega)).1

/-- Only the bytecode's column (`4`) and `q_keccak` (`5`) add to their source's log size. -/
theorem colKappaAdj_eq (c : ℕ) :
    colKappaAdj c = if c = 4 then guestLogBytecode else if c = 5 then qkeccakSlotBits else 0 := by
  by_cases h : c < nCommittedCols
  · exact (colKappa_upto c (by omega)).2
  · have hcc : nCommittedCols = lit% nCommittedCols := rfl
    have hadj : colKappaAdj c = colKappaAdj nCommittedCols := by
      unfold colKappaAdj; rw [colKappaKey_of_ge (by omega)]
    rw [hadj, (colKappa_upto nCommittedCols (by omega)).2]
    simp [hcc, show c ≠ 4 by omega, show c ≠ 5 by omega]

theorem colKappaSrc_four : colKappaSrc 4 = 0 := by decide +kernel

theorem colKappaSrc_five : colKappaSrc 5 = 7 := by decide +kernel

/-- **Every committed column's `κ` is below `N_COLUMN_LOGS`** once the stack is at most
`2^MAX_STACK_LOG`. -/
theorem hypKappa_holds : HypKappa := by
  intro kappas hl h30 c hc
  have hcl : c < (committedKappas kappas).length := by
    rw [committedKappas_length _ hl]; exact hc
  have := tb_lt_log2Ceil_of_two_pow_lt
    (tb_single_lt_sum_map _ c hcl (by rw [committedKappas_length _ hl]; decide))
  rw [← stackTotal] at this
  have hb : placeMaxStackLog ≤ nColumnLogs := by decide
  omega

end
end LeanVM.Guest.B1.Tables
