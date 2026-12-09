/-
  LeanVM.Guest.Memory.RetokPlainOwner

  An owner's reads: at a node whose token cells are known, reads in the region or in its data off those cells, and
  callees reading within the same, give the node's `Tree.PlainIn`.
-/

module

public import LeanVM.Guest.Memory.RetokPlain

/-!
# Reads at an owner

`plainIn_node` composes a node loading no token. An owner (the function allocating a token buffer) loads tokens
itself and passes the buffer to callees that load tokens too. `plainIn_owner`: every cell the node's accesses store at
in `Tok`, the node's own reads and its callees' regions within the region `R` or the node's data off `Tok`, each
callee reading in its region or its data off `Tok`, give the node's `PlainIn R`. It names no placement: an owner
shows its reads off `Tok` by its buffers' pointers.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool}

/-- **Reads at an owner**: the cells its accesses store at in `Tok`, its own reads and its callees' regions within
`R` or its data off `Tok`, each callee reading in its region or its data off `Tok`, give the node's `PlainIn R`. -/
theorem plainIn_owner {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {R : ℕ → Prop} (Tok : K → Prop)
    (htok : ∀ A, (true, A) ∈ (Tree.node f σ bufs kids).accs P tk → Tok A)
    (hown : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ A ∈ e.plainAddrs (tk f) σ,
      (∃ i, A = addressOfIndex i ∧ R i) ∨ ((Tree.node f σ bufs kids).DataAddrs P A ∧ ¬ Tok A))
    (hkids : ∀ k ∈ kids, ∃ Q : ℕ → Prop,
      (∀ A ∈ k.plainAddrs P tk, (∃ i, A = addressOfIndex i ∧ Q i) ∨ (k.DataAddrs P A ∧ ¬ Tok A)) ∧
      ∀ i, Q i → (∃ j, addressOfIndex i = addressOfIndex j ∧ R j) ∨
        ((Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧ ¬ Tok (addressOfIndex i))) :
    (Tree.node f σ bufs kids).PlainIn P tk R := by
  have hoff : ∀ A, (Tree.node f σ bufs kids).DataAddrs P A ∧ ¬ Tok A →
      (Tree.node f σ bufs kids).DataAddrs P A ∧ (true, A) ∉ (Tree.node f σ bufs kids).accs P tk :=
    fun A ⟨hd, hnt⟩ => ⟨hd, fun hT => hnt (htok A hT)⟩
  intro A hA
  rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk, hAk⟩
  · exact (hown e he A hAe).imp_right (hoff A)
  · obtain ⟨Q, hQ, hQR⟩ := hkids k hk
    rcases hQ A hAk with ⟨i, rfl, hi⟩ | ⟨hd, hnt⟩
    · exact (hQR i hi).imp_right (hoff _)
    · exact Or.inr (hoff A ⟨dataAddrs_kid hk hd, hnt⟩)

end

end LeanVM.Guest.Memory
