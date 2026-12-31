/-
  LeanVM.Guest.B1.Sig.Owners

  A link's owners are distinct when their names' numbers ascend.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.B1.Sig.Names

/-!
# Owners in ascending order

A link's check needs its map's owners to own names of distinct numbers (`distinct`), which the
kernel decides with a bit set of the numbers met so far: for a map of `10^5` owners and numbers
as large, each step builds a number of that many bits. When the names are numbered in the order
the map meets their owners (`Coded`), `ascending` decides the same with one small number a step:
each owner's number at least the bound, the next bound one more.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Core

@[expose] public section

open LeanVM.Guest.B1.Sig in
/-- Numbers for `verify_lean_xmss`'s link, ascending in the order the names' values are defined:
the claim's words, the hints, then each digit group's arms (each arm the values its four chains
reach, the group's product and encoding after its first arm), the key's states and the windows. -/
instance : Coded XName where
  code
    | .signer => 0
    | .h i => 1 + i
    | .rnd j => 14 + j
    | .spare => 16
    | .his w => 17 + w
    | .win w => 21 + w
    | .dig => 25
    | .grp g => 26 + g
    | .start i => 46 + i
    | .st k => 126 + k
    | .rc g j => 218 + 3 * g + j
    | .cv i v u => 278 + i / 4 * 2050 + (8 * v + if v = 0 then 0 else 2) + 2 * (i % 4) + (u - 1)
    | .prod g => 278 + g * 2050 + 8
    | .encd g => 278 + g * 2050 + 9
    | .state j => 41278 + j
    | .cur z => if z = 0 then 41434 else 41703 + 100 * ((z - 1) / 8) + (z - 1) % 8
    | .sib z => 41435 + z
    | .q k => 41467 + k
    | .rcw w j => 41700 + 100 * w + j
    | .tmp k => 42100 + k

variable {X : Type} [Coded X]

/-- The owners' numbers ascend from `lo`. -/
def ascending : List (Tm X × Bool) → Nat → Bool
  | [], _ => true
  | e :: l, lo =>
      match ownerCode e with
      | some c => Nat.ble lo c && ascending l (c + 1)
      | none => ascending l lo

/-- **Owners whose numbers ascend are distinct**, from any bit set below the first. -/
theorem distinct_of_ascending : ∀ (l : List (Tm X × Bool)) (lo U : Nat), ascending l lo = true →
    U < 2 ^ lo → distinct l U = true
  | [], _, _, _, _ => rfl
  | e :: l, lo, U, h, hU => by
    unfold ascending at h
    unfold distinct
    split at h
    · rename_i c hc
      rw [Bool.and_eq_true, Nat.ble_eq] at h
      have hc' : U < 2 ^ c := lt_of_lt_of_le hU (Nat.pow_le_pow_right (by decide) h.1)
      simp only [hc, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨Nat.testBit_lt_two_pow hc',
        distinct_of_ascending l (c + 1) _ h.2 (Nat.or_lt_two_pow ?_ ?_)⟩
      · exact lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
    · rename_i hc
      simp only [hc]
      exact distinct_of_ascending l lo U h hU

end
end LeanVM.Guest.Ref
