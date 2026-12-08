/-
  LeanVM.Guest.B1.Placement.Kappas

  The committed columns, their sizes over the guest's sources, and every committed column's log
  size below `33` once the stack is at most `2^32` (`HypKappa`).
-/

module

public import LeanVM.Guest.B1.Placement.InterfaceP
import LeanVM.Facts.Layout
import LeanVM.Guest.KernelLit
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# The committed columns' sizes

`committedCols 176` is every global column but `KECCAK`'s value words and its columns with a
`q_keccak` slot (`committedCols_176`): the framework's five, then each table's columns, `KECCAK`'s
flags and pieces (global `73 .. 89`) and its twenty-seven read counts (global `149 .. 175`). Over
the base `[0, log_mem, τ_0, …, τ_5]`, the guest's sources
`colKappaSrc`, `colKappaAdj` give exactly `committedKappas (columnKappas log_mem 19 τ)`
(`committedKappas_columnKappas`).

`hypKappa_holds`: every committed column's `κ` is at most `log2Ceil (stackTotal kappas)`, since `2^κ` is
one of its summands; so `≤ 30` once the stack is at most `2^30`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The committed columns: all but `KECCAK`'s value words and the columns with a `q_keccak`
slot, global columns `66 .. 72` and `90 .. 148`. -/
theorem committedCols_176 :
    committedCols 176 = List.range 66 ++ (List.range 17).map (· + 73) ++ (List.range 27).map (· + 149) :=
  blockCols_222

theorem committedCols_176_length : (committedCols 176).length = nCommittedCols := by
  rw [committedCols_176]; simp

theorem columnKappas_length (lm lb : ℕ) (hs : List ℕ) : (columnKappas lm lb hs).length = 176 := by
  simp only [columnKappas, List.length_append, List.length_cons, List.length_nil,
    List.length_flatMap, List.length_replicate]
  decide +kernel

theorem keccakLaneBits_eq : keccakLaneBits = 5 := rfl

/-- `committedKappas_columnKappas` over six heights, as functions, checked by the kernel alone:
the elaborator's unifier compares the two lists far more slowly. -/
private kernel_rfl committedKappas_columnKappas_fn :
    (fun lm h0 h1 h2 h3 h4 h5 => committedKappas (columnKappas lm guestLogBytecode [h0, h1, h2, h3, h4, h5])) =
      fun lm h0 h1 h2 h3 h4 h5 => (List.range nCommittedCols).map fun c ↦
        (0 :: lm :: [h0, h1, h2, h3, h4, h5]).getD (colKappaSrc c) 0 + colKappaAdj c

/-- **The guest's sizes are the specification's**: column `c`'s source and adjustment over the
base `[0, log_mem, τ_0, …, τ_5]` give `committedKappas (columnKappas log_mem 19 τ)`. -/
theorem committedKappas_columnKappas (lm : ℕ) (hs : List ℕ) (hl : hs.length = 6) :
    committedKappas (columnKappas lm guestLogBytecode hs) =
      (List.range nCommittedCols).map fun c ↦ (0 :: lm :: hs).getD (colKappaSrc c) 0 +
        colKappaAdj c := by
  obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ : ∃ h0 h1 h2 h3 h4 h5, hs = [h0, h1, h2, h3, h4, h5] := by
    match hs, hl with
    | [h0, h1, h2, h3, h4, h5], _ => exact ⟨h0, h1, h2, h3, h4, h5, rfl⟩
  exact congrArg (· lm h0 h1 h2 h3 h4 h5) committedKappas_columnKappas_fn

theorem committedKappas_length (kappas : List ℕ) (h : kappas.length = 176) :
    (committedKappas kappas).length = nCommittedCols := by
  rw [committedKappas, List.length_map, h, committedCols_176_length]

theorem tb_le_log2Ceil_of_two_pow_le {k N : ℕ} (h : 2 ^ k ≤ N) : k ≤ log2Ceil N := by
  by_contra hlt
  have h1 := log2Ceil_le_iff.mp (show log2Ceil N ≤ k - 1 by omega)
  have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem tb_single_le_sum_map (l : List ℕ) (c : ℕ) (hc : c < l.length) :
    2 ^ l.getD c 0 ≤ (l.map (2 ^ ·)).sum := by
  rw [List.getD_eq_getElem _ _ hc]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hc, rfl⟩)

/-- **Every committed column's `κ` is below 33** once the stack is at most `2^32`. -/
theorem hypKappa_holds : HypKappa := by
  intro kappas hl h30 c hc
  have hcl : c < (committedKappas kappas).length := by
    rw [committedKappas_length _ hl]; exact hc
  have := tb_le_log2Ceil_of_two_pow_le (tb_single_le_sum_map _ c hcl)
  rw [← stackTotal] at this
  omega

end
end LeanVM.Guest.B1.Tables
