module

public import X86.Pilot.NC7Inv2

/-!
# `New_call_7`'s round values: ρ and π's target words against `linear`

π is a bijection of the 25 lanes (`pi_inv`, `pi_surj`); the turn of lane `l` at position `z` writes `u`'s word
`8 (64 π(l) + (ρ(l) + z) % 64) + j`, which is `linear`'s (`linear_at`). `UAt` grows by a turn (`UAt.turn`), by a lane
(`UAt.lane`), and ends as `UDone`-shaped (`UAt.done`).
-/

namespace X86.Pilot.NC7RoundV

open X86.Model.Keccak X86.Pilot.NC7Model X86.Pilot.NC7Inv2

@[expose] public section

theorem pi_inv_ok :
    (List.range 25).all (fun l => NC7Model.piInv (keccakPi l) == l && decide (keccakPi l < 25)) = true := by
  decide

theorem pi_inv {l : Nat} (hl : l < 25) : NC7Model.piInv (keccakPi l) = l := by
  have h := List.all_eq_true.mp pi_inv_ok l (List.mem_range.mpr hl)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1

theorem pi_lt {l : Nat} (hl : l < 25) : keccakPi l < 25 := by
  have h := List.all_eq_true.mp pi_inv_ok l (List.mem_range.mpr hl)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.2

theorem rho_ok : (List.range 25).all (fun l => decide (keccakRho.getD l 0 < 64)) = true := by decide

theorem rho_lt {l : Nat} (hl : l < 25) : keccakRho.getD l 0 < 64 := by
  have h := List.all_eq_true.mp rho_ok l (List.mem_range.mpr hl)
  simpa only [decide_eq_true_eq] using h

theorem pi_inj {l l' : Nat} (hl : l < 25) (hl' : l' < 25) (h : keccakPi l = keccakPi l') : l = l' := by
  rw [← pi_inv hl, ← pi_inv hl', h]

theorem pi_surj_ok : (List.range 25).all (fun t => (List.range 25).any fun l => keccakPi l == t) = true := by
  decide

theorem pi_surj {t : Nat} (ht : t < 25) : ∃ l < 25, keccakPi l = t := by
  have h := List.all_eq_true.mp pi_surj_ok t (List.mem_range.mpr ht)
  obtain ⟨l, hl, he⟩ := List.any_eq_true.mp h
  exact ⟨l, List.mem_range.mp hl, beq_iff_eq.mp he⟩

/-- The word index ρ and π's turn of lane `l` at `z` writes, word `j` of the position. -/
def uIdx (l z j : Nat) : Nat := 8 * (64 * keccakPi l + (keccakRho.getD l 0 + z) % 64) + j

theorem linear_at (s : Buf) {l z j : Nat} (hl : l < 25) (hz : z < 64) (hj : j < 8) :
    linear s (uIdx l z j) = s (8 * (64 * l + z) + j) ^^^ dOf s (l % 5) z j := by
  unfold uIdx
  have h1 : (8 * (64 * keccakPi l + (keccakRho.getD l 0 + z) % 64) + j) / 8 / 64 = keccakPi l := by omega
  have h2 : (8 * (64 * keccakPi l + (keccakRho.getD l 0 + z) % 64) + j) / 8 % 64 =
      (keccakRho.getD l 0 + z) % 64 := by omega
  have h3 : (8 * (64 * keccakPi l + (keccakRho.getD l 0 + z) % 64) + j) % 8 = j := by omega
  have h4 : ((keccakRho.getD l 0 + z) % 64 + 64 - keccakRho.getD l 0 % 64) % 64 = z := by omega
  simp only [linear, h1, h2, h3, pi_inv hl, h4]

/-- A word of lane `π l` at position `z` is the turn's word. -/
theorem idx_of {l z k : Nat} (hl : keccakPi l = k / 512)
    (hz : (k / 8 % 64 + 64 - keccakRho.getD l 0 % 64) % 64 = z) : k = uIdx l z (k % 8) := by
  unfold uIdx
  omega

/-- **`UAt` through a turn**: the turn's 8 words written, the others kept. -/
theorem UAt.turn {s : Buf} {uP : BitVec 64} {l z : Nat} {d d' : DataMem}
    (h : UAt s uP l z d)
    (hw : ∀ j < 8, word d' (uP + BitVec.ofNat 64 (8 * uIdx l z j)) = linear s (uIdx l z j))
    (hk : ∀ k < 12800, (k / 512 ≠ keccakPi l ∨ (k / 8 % 64 + 64 - keccakRho.getD l 0 % 64) % 64 ≠ z) →
      word d' (uP + BitVec.ofNat 64 (8 * k)) = word d (uP + BitVec.ofNat 64 (8 * k))) :
    UAt s uP l (z + 1) d' := by
  intro k hk12 hc
  by_cases he : k / 512 = keccakPi l ∧ (k / 8 % 64 + 64 - keccakRho.getD l 0 % 64) % 64 = z
  · rw [idx_of he.1.symm he.2]
    exact hw _ (Nat.mod_lt _ (by decide))
  · rw [hk k hk12 (by omega)]
    refine h k hk12 ?_
    rcases hc with ⟨l', hl', he'⟩ | ⟨he1, he2⟩
    · exact .inl ⟨l', hl', he'⟩
    · exact .inr ⟨he1, by omega⟩

/-- **`UAt` from a lane to the next.** -/
theorem UAt.lane {s : Buf} {uP : BitVec 64} {l : Nat} {d : DataMem} (h : UAt s uP l 64 d) :
    UAt s uP (l + 1) 0 d := by
  intro k hk hc
  refine h k hk ?_
  rcases hc with ⟨l', hl', he'⟩ | ⟨-, h0⟩
  · by_cases hle : l' = l
    · subst hle
      exact .inr ⟨he', Nat.mod_lt _ (by decide)⟩
    · exact .inl ⟨l', by omega, he'⟩
  · exact absurd h0 (Nat.not_lt_zero _)

/-- **`UAt` of all 25 lanes**: every word of `u`. -/
theorem UAt.done {s : Buf} {uP : BitVec 64} {d : DataMem} (h : UAt s uP 25 0 d) :
    ∀ k < 12800, word d (uP + BitVec.ofNat 64 (8 * k)) = linear s k := fun k hk => by
  obtain ⟨l, hl, he⟩ := pi_surj (t := k / 512) (by omega)
  exact h k hk (.inl ⟨l, hl, he⟩)

/-- `D`'s word as the turn computes it. -/
theorem dOf_turn (a : Buf) (x z w : Nat) :
    cOf a ((x + 1) % 5) ((63 + z) % 64) w ^^^ cOf a ((x + 4) % 5) z w = dOf a x z w := by
  unfold dOf
  rw [BitVec.xor_comm, Nat.add_comm 63 z]

end

end X86.Pilot.NC7RoundV
