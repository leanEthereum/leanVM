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

@[expose] public section

open LeanVM.Guest.B1.Sig in
/-- Numbers for `verify_lean_xmss`'s link, ascending in the order the names' values are defined:
the claim's cells, the hints, then each digit group's arms (each arm four chains' slots, the
group's product and encoding after its first arm, the key's first two values in the first group's
first arm), the key's blocks and the windows. A chain's start is `start (2 i)`, `start (2 i + 1)`:
the numbers of `cv i v 0` and `cv i v 1` are unused. -/
instance : Coded XName where
  code
    | .signer => 0
    | .h i => 1 + i
    | .rnd j => 14 + j
    | .edge j => 16 + j
    | .spare j => 18 + j
    | .his w => 26 + w
    | .win w => 30 + w
    | .dig j => 34 + j
    | .grp g => 36 + g
    | .start k => 56 + k
    | .st k => 215 + k
    | .rc g j => 313 + 3 * g + j
    | .cv i v u => 373 + i / 4 * 8194 + (32 * v + if v = 0 then 0 else 2) + 8 * (i % 4) + u
    | .vals k => 373 + 8 * (k / 2) + 6 + k % 2
    | .prod g => 373 + g * 8194 + 32
    | .encd g => 373 + g * 8194 + 33
    | .state j => 164300 + j
    | .cur k => if k < 2 then 164500 + k else 165003 + 100 * ((k - 2) / 16) + (k - 2) % 16
    | .sib k => 164600 + k
    | .q k => 164700 + k
    | .rcw w j => 165000 + 100 * w + j
    | .tmp k => 170000 + k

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
      have hc' : U < 2 ^ c := lt_of_lt_of_le hU (Nat.pow_le_pow_right (by native_decide) h.1)
      simp only [hc, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨Nat.testBit_lt_two_pow hc',
        distinct_of_ascending l (c + 1) _ h.2 (Nat.or_lt_two_pow ?_ ?_)⟩
      · exact lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by native_decide) (by omega))
      · rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by native_decide) (by omega)
    · rename_i hc
      simp only [hc]
      exact distinct_of_ascending l lo U h hU

end
end LeanVM.Guest.Ref
