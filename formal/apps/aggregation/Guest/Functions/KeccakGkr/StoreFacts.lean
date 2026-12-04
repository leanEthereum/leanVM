/-
  Guest.Functions.KeccakGkr.StoreFacts

  Kernel-checkable facts about a block's stores, and `keccak_layer`'s position rounds.
-/

module

public import Guest.Functions.KeccakGkr.LocalRounds

/-!
# Stores

`noStoreVia ps S`: no store of `S` goes through a pointer of `ps` (`not_mem_of_noStoreVia`).
`noneIn as S`: none of the atoms `as` is a store of `S` (`not_mem_of_noneIn`). `localS`:
`keccak_layer`'s position rounds (`localRoundsT` from the cursor `o + 807`, the local point
`o + 809`, the value `o + 808` and the capacity `o + 802 ..`, `o` the specialization's offset).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions

@[expose] public section

/-- The position rounds. -/
def localS (o : ℕ) : List Stmt :=
  localRoundsT (.n (o + 807)) (.n (o + 809)) (.n (o + 808)) (cap5 (o + 802)) (o + 810) 11

/-- No store goes through the pointers `ps`. -/
def noStoreVia (ps : List V) (S : List Atom) : Bool := S.all fun a ↦ match a with
  | .load _ p _ => !ps.contains p
  | _ => true

theorem not_mem_of_noStoreVia {ps : List V} {S : List Atom} (h : noStoreVia ps S = true) {p : V}
    (hp : p ∈ ps) (d : V) (off : ℕ) : Atom.load d p off ∉ S := by
  intro hm
  have h' := List.all_eq_true.mp h _ hm
  simp only at h'
  rw [List.contains_iff_mem.mpr hp] at h'
  exact absurd h' (by decide)

private theorem atomEqb_refl (a : Atom) : atomEqb a a = true := by
  cases a <;> simp [atomEqb, vEqb, eEqb, vsEqb_iff]

/-- None of the atoms `as` is a store, compared by `atomEqb` (`DecidableEq Atom` is slow in the kernel). -/
def noneIn (as S : List Atom) : Bool := as.all fun a ↦ !S.any (atomEqb a)

theorem not_mem_of_noneIn {as S : List Atom} (h : noneIn as S = true) : ∀ a ∈ as, a ∉ S := by
  intro a ha hm
  have h' := List.all_eq_true.mp h a ha
  rw [List.any_eq_true.mpr ⟨a, hm, atomEqb_refl a⟩] at h'
  exact absurd h' (by decide)

end
end LeanVM.Guest.Functions.VerifySub
