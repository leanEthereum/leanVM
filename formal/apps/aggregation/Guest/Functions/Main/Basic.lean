/-
  Guest.Functions.Main.Basic

  The vocabulary of `main`'s proof: claims and digests as the cells the guest holds them in, and
  the statement's digest from the bytes `statement_digest` hashes.
-/

module

public import Guest.Functions.Main.Interface
public import Guest.Functions.Digest.Steps
public import Guest.Functions.Main.DigestCells
import Guest.Value.Tower

/-!
# `main`: claims, digests and cells

* `claims_bytes`: the claims of `5n` cells, five a claim, hash as the cells' bytes;
* `cellAt_eq_memAt`, `readCells_eq_memRun`: `main`'s memory reads are the digest family's.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Guest.Value.Keccak LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common Common.KeccakHash
open LeanVM.Guest.Functions.Digest LeanVM.Node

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
    simp [Node.cellBytes, cellsBytes, LeanVM.Guest.Value.Keccak.cellBytes, List.ofFn_succ, Vector.toList_ofFn,
      E.toBytes]

end
end LeanVM.Guest.Functions.Main
