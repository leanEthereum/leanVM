module

public import Kraken.X64.Semantics

/-!
# Lanes of vectors

Kraken writes a vector instruction's value lane by lane (`BitVec.ofLanes`) and reads a lane with `BitVec.lane`.
`lane_ofLanes`: lane `i` of the vector whose lanes are `f` is `f i`. With it, a lane of an instruction's value is
the scalar operation on lanes of its operands.
-/

namespace BitVec

public section

/-- The bits of the fold `ofLanes` runs, after its first `n` lanes. -/
theorem getLsbD_ofLanes_fold {w c : Nat} (f : Nat → BitVec c) (hc : 0 < c) :
    ∀ (n : Nat) (p : Nat), n * c ≤ w →
      ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w).getLsbD p =
        (decide (p < n * c) && (f (p / c)).getLsbD (p % c))
  | 0, p, _ => by simp
  | n + 1, p, hn => by
    have hn' : n * c ≤ w := by rw [Nat.succ_mul] at hn; omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getLsbD_or,
      getLsbD_ofLanes_fold f hc n p hn', getLsbD_shiftLeft, getLsbD_setWidth]
    have hdm := Nat.div_add_mod p c
    by_cases hp : p < n * c
    · have h1 : p < c * n := by rw [Nat.mul_comm]; exact hp
      have h2 : p < (n + 1) * c := by rw [Nat.succ_mul]; omega
      simp [hp, h1, h2]
    · have h1 : ¬p < c * n := by rw [Nat.mul_comm]; exact hp
      by_cases hq : p < (n + 1) * c
      · have hdiv : p / c = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) hq
        have hmod : p % c = p - c * n := by rw [hdiv] at hdm; omega
        have hw : p < w := by omega
        simp [hp, h1, hq, hdiv, hmod, hw, show p - c * n < w by omega]
      · have hge : c ≤ p - c * n := by rw [Nat.succ_mul] at hq; rw [Nat.mul_comm]; omega
        simp [hp, h1, hq, getLsbD_of_ge _ _ hge]

/-- **Lane `i` of the vector whose lanes are `f` is `f i`.** -/
theorem lane_ofLanes {w c : Nat} (f : Nat → BitVec c) {i : Nat} (hc : 0 < c) (hi : i < w / c) :
    (BitVec.ofLanes w c f).lane c i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hmul : (i + 1) * c ≤ w / c * c := Nat.mul_le_mul_right c hi
  have hle : w / c * c ≤ w := Nat.div_mul_le_self w c
  unfold BitVec.lane BitVec.ofLanes
  rw [getLsbD_extractLsb', getLsbD_ofLanes_fold f hc _ _ hle]
  have hdiv : (c * i + t) / c = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod : (c * i + t) % c = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hlt : c * i + t < w / c * c := by rw [Nat.succ_mul] at hmul; rw [Nat.mul_comm]; omega
  simp [ht, hdiv, hmod, hlt]

end

end BitVec
