/-
  LeanVM.Guest.B1.Main.Basic

  The vocabulary of `main`'s proof: claims and digests as the cells the guest holds them in, and
  the statement's digest from the bytes `statement_digest` hashes.
-/

module

public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Digest.Steps
public import LeanVM.Guest.B1.Main.DigestCells
import LeanVM.Guest.Value.Tower

/-!
# `main`: claims, digests and cells

* `claims_bytes`: the claims of `5n` cells, five a claim, hash as the cells' bytes;
* `pcs_bytes`: the leanPCS statements of `3n` cells, three a statement, hash as the cells' bytes
  when their padding lanes are zero;
* `cellAt_eq_memAt`, `readCells_eq_memRun`: `main`'s memory reads are the digest family's.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## Bytes of cells -/

theorem length_kBytes (a : K) : (K.toBytes a).length = 8 := by simp [K.toBytes, wordBytes]

/-! ## Memory reads -/

theorem cellAt_eq_memAt : cellAt = memAt := rfl

theorem readCells_eq_memRun : readCells = memRun := rfl

/-! ## The claim lists -/

/-- **The claims of `5n` cells**, five a claim, hash as the cells' bytes. -/
theorem claims_bytes : ∀ (cells : List E) (n : ℕ), cells.length = 5 * n →
    ((List.range n).map fun s ↦ (Vector.ofFn fun i : Fin 5 ↦ cells.getD (5 * s + i) 0 : Claim)).flatMap
      Node.cellBytes = cellsBytes cells := by
  intro cells n
  induction n generalizing cells with
  | zero => intro h; simp_all [cellsBytes]
  | succ n ih =>
    intro h
    obtain ⟨a, b, c, d, e, rest, rfl⟩ : ∃ a b c d e rest, cells = a :: b :: c :: d :: e :: rest := by
      match cells, h with
      | a :: b :: c :: d :: e :: rest, _ => exact ⟨a, b, c, d, e, rest, rfl⟩
    have hs : ((fun s ↦ (Vector.ofFn fun i : Fin 5 ↦ (a :: b :: c :: d :: e :: rest).getD (5 * s + i) 0 :
        Claim)) ∘ Nat.succ) = fun s ↦ Vector.ofFn fun i : Fin 5 ↦ rest.getD (5 * s + i) 0 := by
      funext s
      simp only [Function.comp, show ∀ i : ℕ, 5 * (s + 1) + i = 5 * s + i + 1 + 1 + 1 + 1 + 1 by omega,
        List.getD_cons_succ]
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map, hs,
      ih rest (by simp at h; omega)]
    simp [Node.cellBytes, cellsBytes, LeanVM.Guest.Value.Keccak.cellBytes, List.ofFn_succ, Vector.toList_ofFn]

/-- **The statements of `3n` cells**, three a statement, hash as the cells' bytes when every
statement's padding lane, the second lane of its last cell, is zero. -/
theorem pcs_bytes : ∀ (cells : List E) (n : ℕ), cells.length = 3 * n →
    (∀ j < n, (cells.getD (3 * j + 2) 0).limb 1 = 0) →
    ((List.range n).map fun s ↦ pcsStatementOfCells
      ((List.range 3).map fun i ↦ cells.getD (3 * s + i) 0)).flatMap pcsStatementBytes =
      cellsBytes cells := by
  intro cells n
  induction n generalizing cells with
  | zero => intro h _; simp_all [cellsBytes]
  | succ n ih =>
    intro h hp
    obtain ⟨a, b, c, rest, rfl⟩ : ∃ a b c rest, cells = a :: b :: c :: rest := by
      match cells, h with
      | a :: b :: c :: rest, _ => exact ⟨a, b, c, rest, rfl⟩
    have hs : ((fun s ↦ pcsStatementOfCells
        ((List.range 3).map fun i ↦ (a :: b :: c :: rest).getD (3 * s + i) 0)) ∘ Nat.succ) =
        fun s ↦ pcsStatementOfCells ((List.range 3).map fun i ↦ rest.getD (3 * s + i) 0) := by
      funext s
      simp only [Function.comp, show ∀ i : ℕ, 3 * (s + 1) + i = 3 * s + i + 1 + 1 + 1 by omega,
        List.getD_cons_succ]
    have hc : c.limb 1 = 0 := hp 0 (by omega)
    rw [List.range_succ_eq_map (n := n), List.map_cons, List.flatMap_cons, List.map_map, hs,
      ih rest (by simp at h; omega) (fun j hj ↦ by
        have := hp (j + 1) (by omega)
        rwa [show 3 * (j + 1) + 2 = 3 * j + 2 + 1 + 1 + 1 by omega, List.getD_cons_succ,
          List.getD_cons_succ, List.getD_cons_succ] at this)]
    show pcsStatementBytes (pcsStatementOfCells [a, b, c]) ++ cellsBytes rest =
      cellsBytes (a :: b :: c :: rest)
    rw [pcsStatementBytes_ofCells hc]
    simp [cellsBytes, LeanVM.Guest.Value.Keccak.cellBytes]

end
end LeanVM.Guest.B1.Main
