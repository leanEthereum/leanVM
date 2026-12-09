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

* `claims_bytes`: the claims of `2n` cells, two a claim (`digestOfCells`), hash as the cells' bytes;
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

/-- **The claims of `2n` cells**, two a claim (`digestOfCells`), hash as the cells' bytes. -/
theorem claims_bytes : ∀ (cells : List E) (n : ℕ), cells.length = 2 * n →
    ((List.range n).map fun s => digestOfCells (cells.getD (2 * s) 0) (cells.getD (2 * s + 1) 0)).flatMap
      digestBytes = cellsBytes cells := by
  intro cells n
  induction n generalizing cells with
  | zero => intro h; simp_all
  | succ n ih =>
    intro h
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, cells = a :: b :: rest := by
      match cells, h with
      | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
    have hs : ((fun s => digestOfCells ((a :: b :: rest).getD (2 * s) 0)
        ((a :: b :: rest).getD (2 * s + 1) 0)) ∘ Nat.succ) =
        fun s => digestOfCells (rest.getD (2 * s) 0) (rest.getD (2 * s + 1) 0) := by
      funext s
      simp only [Function.comp, show 2 * (s + 1) = 2 * s + 1 + 1 by omega, List.getD_cons_succ]
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map, hs,
      ih rest (by simp at h; omega)]
    simp [digestBytes_ofCells, cellsBytes]


end
end LeanVM.Guest.B1.Main
