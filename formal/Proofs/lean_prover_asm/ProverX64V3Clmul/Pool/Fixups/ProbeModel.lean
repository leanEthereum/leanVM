module

public import ProverAsm.Model.Segments.RawTable

/-!
# hashbrown's probe, as the machine runs it

The machine scans a group's bytes equal to the key's `h2` from the lowest (`tzcnt`, then clearing
the lowest bit), comparing each bucket's key with the key. `BitInv t k pos R j0`: the mask `R` holds
the group's `h2` bytes from `j0` on, and no byte below `j0` is a hit. From there the scan finds
`RawTable.probe`'s byte (`bitInv_hit`), or clears the bit and goes on (`bitInv_next`), or runs out
when the group holds no hit (`bitInv_none`). `probe_hit`, `probe_next`: a group's outcome in
`RawTable.probe`.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open ProverAsm.Model.Segments (RawTable foldHash h2 ctrlEmpty)

@[expose] public section

/-- The mask `R` holds the group's bytes equal to `k`'s `h2` from `j0` on, and no byte below `j0`
is a hit. -/
structure BitInv {V : Type} (t : RawTable V) (k pos R j0 : Nat) : Prop where
  bits : ∀ j, R.testBit j = (decide (j0 ≤ j ∧ j < 16) && t.ctrl (pos + j) == h2 (foldHash k))
  miss : ∀ j < j0, t.hit k pos j = false

end

public section

variable {V : Type} {t : RawTable V} {k pos : Nat}

/-! ## `find?` on a range -/

theorem find?_range_of_first {p : Nat → Bool} :
    ∀ n b, b < n → p b = true → (∀ j < b, p j = false) → (List.range n).find? p = some b
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, b, hb, hpb, hlt => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge b n with h | h
    · rw [find?_range_of_first n b h hpb hlt]
      rfl
    · have hbn : b = n := by omega
      subst hbn
      rw [List.find?_eq_none.mpr fun j hj ↦ by
        rw [hlt j (List.mem_range.mp hj)]; decide]
      simp [hpb]

theorem find?_range_none {p : Nat → Bool} {n : Nat} (h : ∀ j < n, p j = false) :
    (List.range n).find? p = none :=
  List.find?_eq_none.mpr fun j hj ↦ by rw [h j (List.mem_range.mp hj)]; decide

/-! ## The lowest bit -/

/-- `R` with its lowest set bit `b` cleared. -/
theorem testBit_and_sub_one {R b : Nat} (hb : R.testBit b = true)
    (hlow : ∀ j < b, R.testBit j = false) (j : Nat) :
    (R &&& (R - 1)).testBit j = (R.testBit j && decide (j ≠ b)) := by
  have hmod : R % 2 ^ (b + 1) = 2 ^ b := Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < b + 1
    · rcases Nat.lt_or_ge i b with h | h
      · simp [hi, hlow i h, show b ≠ i by omega]
      · have : i = b := by omega
        subst this
        simp [hb]
    · simp [hi, show b ≠ i by omega]
  have hR : R = 2 ^ (b + 1) * (R / 2 ^ (b + 1)) + 2 ^ b := by
    have := Nat.div_add_mod R (2 ^ (b + 1))
    omega
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hR1 : R - 1 = 2 ^ (b + 1) * (R / 2 ^ (b + 1)) + (2 ^ b - 1) := by omega
  have hlt1 : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.testBit_and, hR1]
  conv => lhs; arg 1; rw [hR]
  conv => rhs; arg 1; rw [hR]
  rw [Nat.testBit_two_pow_mul_add _ hlt1, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < b + 1
  · simp only [hj, ↓reduceIte]
    by_cases hjb : j = b
    · subst hjb; simp
    · simp [hjb, Ne.symm hjb]
  · simp only [hj, ↓reduceIte, Bool.and_self]
    simp [show j ≠ b by omega]

/-! ## The scan of a group -/

theorem BitInv.lowest_ge {R j0 b : Nat} (h : BitInv t k pos R j0) (hb : R.testBit b = true) :
    j0 ≤ b ∧ b < 16 ∧ t.ctrl (pos + b) = h2 (foldHash k) := by
  rw [h.bits] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

/-- **A hit**: the lowest byte of the mask whose bucket holds the key is `find?`'s. -/
theorem bitInv_hit {R j0 b : Nat} (h : BitInv t k pos R j0) (hb : R.testBit b = true)
    (hlow : ∀ j < b, R.testBit j = false) (hk : t.key ((pos + b) &&& t.mask) = k) :
    (List.range 16).find? (t.hit k pos) = some b := by
  obtain ⟨h0, h16, hc⟩ := h.lowest_ge hb
  refine find?_range_of_first 16 b h16 (by simp [RawTable.hit, hc, hk]) fun j hj ↦ ?_
  rcases Nat.lt_or_ge j j0 with hj0 | hj0
  · exact h.miss j hj0
  · have := hlow j hj
    rw [h.bits] at this
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and, beq_eq_false_iff_ne] at this
    have hne : t.ctrl (pos + j) ≠ h2 (foldHash k) := by
      rcases this with h' | h'
      · exact absurd (by omega) (h' hj0)
      · exact h'
    simp [RawTable.hit, hne]

/-- **A miss**: the mask with its lowest bit cleared holds the rest. -/
theorem bitInv_next {R j0 b : Nat} (h : BitInv t k pos R j0) (hb : R.testBit b = true)
    (hlow : ∀ j < b, R.testBit j = false) (hk : t.key ((pos + b) &&& t.mask) ≠ k) :
    BitInv t k pos (R &&& (R - 1)) (b + 1) := by
  obtain ⟨h0, h16, hc⟩ := h.lowest_ge hb
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [testBit_and_sub_one hb hlow, h.bits]
    by_cases hjb : j = b
    · subst hjb; simp; omega
    · by_cases hj : j < b
      · have := hlow j hj
        rw [h.bits] at this
        rw [this]
        simp [show ¬ (b + 1 ≤ j) by omega]
      · simp [hjb, show (j0 ≤ j ↔ b + 1 ≤ j) by omega]
  · rcases Nat.lt_or_ge j j0 with hj0 | hj0
    · exact h.miss j hj0
    · rcases Nat.lt_or_ge j b with hjb | hjb
      · have := hlow j hjb
        rw [h.bits] at this
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and,
          beq_eq_false_iff_ne] at this
        have hne : t.ctrl (pos + j) ≠ h2 (foldHash k) := by
          rcases this with h' | h'
          · exact absurd (by omega) (h' hj0)
          · exact h'
        simp [RawTable.hit, hne]
      · have : j = b := by omega
        subst this
        simp [RawTable.hit, hk]

/-- **No byte left**: the group holds no hit. -/
theorem bitInv_none {j0 : Nat} (h : BitInv t k pos 0 j0) :
    (List.range 16).find? (t.hit k pos) = none := by
  refine find?_range_none fun j hj ↦ ?_
  rcases Nat.lt_or_ge j j0 with hj0 | hj0
  · exact h.miss j hj0
  · have := h.bits j
    simp only [Nat.zero_testBit] at this
    have hne : t.ctrl (pos + j) ≠ h2 (foldHash k) := by
      intro he
      simp [he, hj0, hj] at this
    simp [RawTable.hit, hne]

/-- The mask of the whole group. -/
theorem bitInv_start {R : Nat}
    (h : ∀ j, R.testBit j = (decide (j < 16) && t.ctrl (pos + j) == h2 (foldHash k))) :
    BitInv t k pos R 0 :=
  ⟨fun j ↦ by rw [h]; simp, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-! ## A group in `probe` -/

/-- A group holding a hit: the probe's bucket. -/
theorem probe_hit {fuel stride j i : Nat} (hf : (List.range 16).find? (t.hit k pos) = some j)
    (h : t.probe k (fuel + 1) pos stride = some i) : i = (pos + j) &&& t.mask := by
  simp only [RawTable.probe, hf] at h
  exact (Option.some.inj h).symm

/-- A group without a hit: the probe goes on to the next group. -/
theorem probe_next {fuel stride i : Nat} (hf : (List.range 16).find? (t.hit k pos) = none)
    (h : t.probe k (fuel + 1) pos stride = some i) :
    t.probe k fuel ((pos + stride + 16) &&& t.mask) (stride + 16) = some i := by
  simp only [RawTable.probe, hf] at h
  split at h
  · cases h
  · exact h

/-- A word's bits above the mask's do not matter. -/
theorem and_mask_mod {x mask : Nat} (hm : mask < 2 ^ 64) : x % 2 ^ 64 &&& mask = x &&& mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · simp [hi]
  · have : mask.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, this]

end

end ProverX64V3Clmul.Pool.Fixups
