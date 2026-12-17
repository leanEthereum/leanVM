/-
  LeanVM.Guest.B1.Opening.QueriesFlat

  Blocks of atoms and `match`es of atom arms: their relation, statement by statement.
-/

module

import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.Value.Bits
import LeanVM.Parameters.Generator

/-!
# Flat blocks

A query of `opening_queries` (1a379148) walks its Merkle path by `match`es on window words
(`walk_path`), each arm a run of atoms (`walk_window`). `Flat ss`: every statement is an atom or a
`match` whose arms are atoms only. `holdsList_flat`: such a block holds exactly when every
statement does (`StmtOk`: an atom holds; a `match` on `x` picks an arm `j` with `x = g^j` whose
atoms hold), then `next`. `match_arm_of_gen_pow`: on `x = g^v`, `v` below the arms' count, the arm
picked is `v`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- Every statement is an atom, or a `match` of atom arms. -/
def Flat (ss : List Stmt) : Prop :=
  ∀ s ∈ ss, (∃ a, s = .atom a) ∨ ∃ x arms, s = .match_ x arms ∧ ∀ arm ∈ arms, AllAtoms arm

/-- What a statement of a flat block asks of a valuation. -/
def StmtOk (rd : Reader) (σ : Val) : Stmt → Prop
  | .atom a => a.Holds rd σ
  | .match_ x arms => ∃ (j : ℕ) (h : j < arms.length), σ x = ofK (addressOfIndex j) ∧
      ∀ a, Stmt.atom a ∈ arms[j] → a.Holds rd σ
  | _ => False

/-- **The arm a `match` picks on `g^v`** is `v`. -/
theorem match_arm_of_gen_pow {x : E} {j v : ℕ} (hj : j < 2 ^ 32) (hv : v < 2 ^ 32)
    (h1 : x = ofK (addressOfIndex j)) (h2 : x = gen ^ v) : j = v := by
  rw [h2, gen_pow_eq_ofK] at h1
  exact (gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h1)).symm

/-- The statements of a block hold, statement by statement. -/
def BlockOk (rd : Reader) (σ : Val) (ss : List Stmt) : Prop := ∀ s ∈ ss, StmtOk rd σ s

theorem BlockOk.atom {rd : Reader} {σ : Val} {ss : List Stmt} (h : BlockOk rd σ ss) {a : Atom}
    (ha : Stmt.atom a ∈ ss) : a.Holds rd σ := h _ ha

theorem BlockOk.mono {rd : Reader} {σ : Val} {ss ts : List Stmt} (h : BlockOk rd σ ts)
    (hs : ∀ s ∈ ss, s ∈ ts) : BlockOk rd σ ss := fun s hs' ↦ h s (hs s hs')

theorem flat_of_atoms {ss : List Stmt} (h : AllAtoms ss) : Flat ss := fun s hs ↦ Or.inl (h s hs)

theorem flat_append {ss ts : List Stmt} (h1 : Flat ss) (h2 : Flat ts) : Flat (ss ++ ts) :=
  fun s hs ↦ (List.mem_append.mp hs).elim (h1 s) (h2 s)

end
end LeanVM.Guest.B1
