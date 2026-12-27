/-
  LeanVM.Guest.B1.Main.Basic

  The vocabulary of `main`'s proof: claims and digests as the cells the guest holds them in, and
  the statement's digest from the bytes `statement_digest` hashes.
-/

module

public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Digest.Steps
public import LeanVM.Guest.B1.Main.DigestCells
import LeanVM.Core.Value.Tower

/-!
# `main`: claims, digests and cells

* `claims_bytes`: the claims of `5n` cells, five a claim, hash as the cells' bytes;
* `lean_pcs_bytes`: the leanPCS statements of `5n` cells, five a statement, hash as the cells' bytes
  when every statement's cells hold nothing past its `40` bytes;
* `cellAt_eq_memAt`, `readCells_eq_memRun`: `main`'s memory reads are the digest family's.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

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
    simp [Node.cellBytes, cellsBytes, LeanVM.Core.Value.Keccak.cellBytes, List.ofFn_succ, Vector.toList_ofFn]

/-- **The statements of `5n` cells**, five a statement, hash as the cells' bytes when every
statement's cells hold nothing past its `40` bytes: the second lane of the third is zero, and so
are the fourth and the fifth. -/
theorem lean_pcs_bytes : ∀ (cells : List E) (n : ℕ), cells.length = 5 * n →
    (∀ j < n, (cells.getD (5 * j + 2) 0).limb 1 = 0 ∧ cells.getD (5 * j + 3) 0 = 0 ∧
      cells.getD (5 * j + 4) 0 = 0) →
    ((List.range n).map fun s ↦ leanPcsStatementOfCells
      (Vector.ofFn fun i : Fin 5 ↦ cells.getD (5 * s + i) 0 : Claim).toList).flatMap leanPcsStatementBytes =
      cellsBytes cells := by
  intro cells n
  induction n generalizing cells with
  | zero => intro h _; simp_all [cellsBytes]
  | succ n ih =>
    intro h hp
    obtain ⟨a, b, c, d, e, rest, rfl⟩ : ∃ a b c d e rest, cells = a :: b :: c :: d :: e :: rest := by
      match cells, h with
      | a :: b :: c :: d :: e :: rest, _ => exact ⟨a, b, c, d, e, rest, rfl⟩
    have hs : ((fun s ↦ leanPcsStatementOfCells (Vector.ofFn fun i : Fin 5 ↦
        (a :: b :: c :: d :: e :: rest).getD (5 * s + i) 0 : Claim).toList) ∘ Nat.succ) =
        fun s ↦ leanPcsStatementOfCells (Vector.ofFn fun i : Fin 5 ↦ rest.getD (5 * s + i) 0 : Claim).toList := by
      funext s
      simp only [Function.comp, show ∀ i : ℕ, 5 * (s + 1) + i = 5 * s + i + 1 + 1 + 1 + 1 + 1 by omega,
        List.getD_cons_succ]
    obtain ⟨hc, hd, he⟩ : c.limb 1 = 0 ∧ d = 0 ∧ e = 0 := hp 0 (by omega)
    have e0 : (Vector.ofFn fun i : Fin 5 ↦ (a :: b :: c :: d :: e :: rest).getD (5 * 0 + i) 0 :
        Claim).toList = [a, b, c, d, e] := by
      simp [Vector.toList_ofFn, List.ofFn_succ]
    rw [List.range_succ_eq_map (n := n), List.map_cons, List.flatMap_cons, List.map_map, hs,
      ih rest (by simp at h; omega) (fun j hj ↦ by
        simpa only [show ∀ i : ℕ, 5 * (j + 1) + i = 5 * j + i + 1 + 1 + 1 + 1 + 1 by omega,
          List.getD_cons_succ] using hp (j + 1) (by omega)),
      e0, leanPcsStatementBytes_ofCells hc hd he]
    simp [cellsBytes, LeanVM.Core.Value.Keccak.cellBytes]

end
end LeanVM.Guest.B1.Main
