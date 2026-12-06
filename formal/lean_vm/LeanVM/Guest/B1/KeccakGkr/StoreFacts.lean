/-
  LeanVM.Guest.B1.KeccakGkr.StoreFacts

  Kernel-checkable facts about a block's stores, and `keccak_layer`'s position rounds.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
public import LeanVM.Guest.B1.KeccakGkr.PackLoop

/-!
# Stores

`noStoreVia ps S`: no store of `S` goes through a pointer of `ps` (`not_mem_of_noStoreVia`).
`noneIn as S`: none of the atoms `as` is a store of `S` (`not_mem_of_noneIn`). `localS`:
`keccak_layer`'s position rounds (`localRoundsT` from the cursor `o + 807`, the local point
`o + 809`, the value `o + 808` and the capacity `o + 802 ..`, `o` the specialization's offset).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1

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

/-- An atom's key among stores: a load's destination, `0` for any other atom. -/
def stKey : Atom → ℕ
  | .load d _ _ => Nat.add (Nat.mul 2 d.idx) 1
  | _ => 0

/-- The keys of the atoms `S`, a bit each. -/
def stKeys : List Atom → ℕ
  | [] => 0
  | b :: S => Nat.lor (Nat.shiftLeft 1 (stKey b)) (stKeys S)

theorem testBit_stKeys (S : List Atom) (k : ℕ) : (stKeys S).testBit k = S.any fun b ↦ stKey b == k := by
  induction S with
  | nil => simp [stKeys]
  | cons b S ih =>
    show (1 <<< stKey b ||| stKeys S).testBit k = _
    rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow, List.any_cons]
    by_cases h : stKey b = k <;> simp [h]

/-- None of the atoms `as` is a store (`noneIn_eq`): an atom whose key no store has is none, and any
other is compared with each store by `atomEqb` (`DecidableEq Atom` is slow in the kernel). -/
def noneIn (as S : List Atom) : Bool :=
  as.all fun a ↦ Nat.beq (Nat.mod (Nat.shiftRight (stKeys S) (stKey a)) 2) 0 || !S.any (atomEqb a)

theorem noneIn_eq (as S : List Atom) : noneIn as S = as.all fun a ↦ !S.any (atomEqb a) := by
  unfold noneIn
  congr 1
  funext a
  by_cases hk : (stKeys S).testBit (stKey a) = true
  · have h0 : Nat.beq (Nat.mod (Nat.shiftRight (stKeys S) (stKey a)) 2) 0 = false := by
      rw [← Nat.add_zero (stKey a), ← Nat.testBit_shiftRight, Nat.testBit_zero, decide_eq_true_eq] at hk
      refine Bool.eq_false_iff.mpr fun h ↦ ?_
      have h' : (stKeys S >>> stKey a) % 2 = 0 := Nat.eq_of_beq_eq_true h
      omega
    rw [h0, Bool.false_or]
  · have hS : S.any (atomEqb a) = false := by
      rw [testBit_stKeys] at hk
      refine Bool.eq_false_iff.mpr fun h ↦ hk ?_
      obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨b, hb, by rw [← atomEqb_sound hab]; exact beq_self_eq_true _⟩
    rw [hS]
    simp

theorem not_mem_of_noneIn {as S : List Atom} (h : noneIn as S = true) : ∀ a ∈ as, a ∉ S := by
  intro a ha hm
  rw [noneIn_eq] at h
  have h' := List.all_eq_true.mp h a ha
  rw [List.any_eq_true.mpr ⟨a, hm, atomEqb_refl a⟩] at h'
  exact absurd h' (by decide)

end
end LeanVM.Guest.B1.VerifySub
