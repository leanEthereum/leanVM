module

public import LeanCircuitFormal.Field

/-!
# Bit and list facts behind the structure columns

Bits of `UInt64` words and of row indices, and sums and products of `0`/`1` indicators in `K`,
as the structure columns' closed forms need them.
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanCircuit

theorem shiftRight_and_one {w : UInt64} {k : Nat} (hk : k < 64) :
    (w >>> k.toUInt64) &&& 1 = if w.toNat.testBit k then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  have hk' : k.toUInt64.toNat % 64 = k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hk', Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ k) with h | h <;> simp [h]

theorem toNat_toUInt64 {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem toNat_stride_mul {stride : UInt64} {bits k : Nat} (hs : stride.toNat * 2 ^ bits ≤ 2 ^ 64)
    (hk : k < bits) : (stride * ((1 : UInt64) <<< k.toUInt64)).toNat = stride.toNat * 2 ^ k := by
  rw [UInt64.toNat_mul]
  by_cases h0 : stride.toNat = 0
  · simp [h0]
  have hb : bits ≤ 64 := by
    have : 2 ^ bits ≤ 2 ^ 64 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hs
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hk' : k.toUInt64.toNat % 64 = k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_shiftLeft, hk', UInt64.toNat_one, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega) : 2 ^ k < 2 ^ 64)]
  apply Nat.mod_eq_of_lt
  have h1 : stride.toNat * 2 ^ (k + 1) ≤ 2 ^ 64 :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)) hs
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h1
  have : 0 < stride.toNat * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  omega

theorem prod_map_ite_one (l : List Nat) (p : Nat → Prop) [DecidablePred p] :
    (l.map fun k ↦ if p k then (1 : K) else 0).prod = if ∀ k ∈ l, p k then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem sum_map_ite_one_unique (p : Nat → Prop) [DecidablePred p] (l : List Nat) (hl : l.Nodup)
    (hu : ∀ a ∈ l, ∀ b ∈ l, p a → p b → a = b) :
    (l.map fun k ↦ if p k then (1 : K) else 0).sum = if ∃ k ∈ l, p k then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ih := ih hl.2 fun x hx y hy ↦ hu x (by simp [hx]) y (by simp [hy])
    by_cases h : p a
    · have hn : ¬∃ k ∈ l, p k := fun ⟨k, hk, hpk⟩ ↦
        hl.1 ((hu a (by simp) k (by simp [hk]) h hpk) ▸ hk)
      simp [h, ih, hn]
    · simp [h, ih]

theorem prod_range_of_ge (f : Nat → K) {m n : Nat} (hmn : m ≤ n) (hf : ∀ k, m ≤ k → f k = 1) :
    ((List.range n).map f).prod = ((List.range m).map f).prod := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [List.range_add, List.map_append, List.prod_append, List.map_map,
    List.prod_eq_one (l := List.map (f ∘ _) _), mul_one]
  intro x hx
  simp only [List.mem_map, List.mem_range, Function.comp_apply] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact hf _ (Nat.le_add_right _ _)

theorem sum_range_mul_ite (f : Nat → K) (r n : Nat) :
    ((List.range n).map fun u ↦ f u * if r = u then 1 else 0).sum = if r < n then f r else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h : r = n
    · subst h; simp
    · by_cases h' : r < n
      · simp [h, h', show r < n + 1 by omega]
      · simp [h, h', show ¬r < n + 1 by omega]

theorem prod_pow_sum (a : K) (f : Nat → Nat) (l : List Nat) :
    (l.map fun k ↦ a ^ f k).prod = a ^ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, pow_add]

theorem sum_mod_map (m : Nat) (f : Nat → Nat) (l : List Nat) :
    (l.map fun k ↦ f k % m).sum % m = (l.map f).sum % m := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Nat.add_mod, ih]

theorem sum_testBit (z : Nat) (bits : Nat) :
    ((List.range bits).map fun k ↦ if z.testBit k then 2 ^ k else 0).sum = z % 2 ^ bits := by
  induction bits with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.mod_pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ b) with h | h <;> simp [h]

theorem sum_filter_of_zero {α : Type} (f : α → K) (p : α → Bool) (hp : ∀ x, p x = false → f x = 0)
    (l : List α) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    split
    · simp [ih]
    · rename_i h; simp [ih, hp x (by simpa using h)]

theorem sum_filterMap_ite {α : Type} (p : Nat → Bool) (t : Nat → α) (f : α → K) (l : List Nat) :
    ((l.filterMap fun k ↦ if p k then some (t k) else none).map f).sum =
      (l.map fun k ↦ if p k then f (t k) else 0).sum := by
  induction l with
  | nil => simp
  | cons k l ih => cases h : p k <;> simp [h, ih]

/-- `z < n` for `z, n < 2^bits`, by the highest bit where they differ. -/
theorem lt_iff_exists_bit {z n bits : Nat} (hz : z < 2 ^ bits) (hn : n < 2 ^ bits) :
    z < n ↔ ∃ k ∈ List.range bits, n.testBit k = true ∧ ∀ j ∈ List.range bits,
      (j = k → z.testBit j = false) ∧ (k < j → z.testBit j = n.testBit j) := by
  have above : ∀ j, bits ≤ j → z.testBit j = false ∧ n.testBit j = false := fun j hj ↦
    ⟨Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hj)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hj))⟩
  constructor
  · intro hlt
    have hex : ∃ j, z.testBit j ≠ n.testBit j := by
      by_contra hne
      exact (Nat.ne_of_lt hlt) (Nat.eq_of_testBit_eq fun i ↦ by_contra fun h ↦ hne ⟨i, h⟩)
    obtain ⟨j, hj⟩ := hex
    have hjb : j ≤ bits := by
      by_contra h
      have := above j (by omega)
      exact hj (by rw [this.1, this.2])
    set k := Nat.findGreatest (fun j ↦ z.testBit j ≠ n.testBit j) bits with hk
    have hdk : z.testBit k ≠ n.testBit k := Nat.findGreatest_spec (P := fun j ↦ z.testBit j ≠ n.testBit j) hjb hj
    have hkb : k < bits := by
      rcases Nat.lt_or_ge k bits with h | h
      · exact h
      · have := above k h; exact absurd (by rw [this.1, this.2]) hdk
    have habove : ∀ j, k < j → z.testBit j = n.testBit j := by
      intro j hkj
      rcases Nat.lt_or_ge bits j with h | h
      · rw [(above j h.le).1, (above j h.le).2]
      · by_contra hne
        exact Nat.findGreatest_is_greatest hkj h hne
    have hzk : z.testBit k = false := by
      cases hzk : z.testBit k
      · rfl
      · have hnk : n.testBit k = false := by
          cases h : n.testBit k
          · rfl
          · exact absurd (hzk.trans h.symm) hdk
        exact absurd (Nat.lt_of_testBit k hnk hzk fun j hj ↦ (habove j hj).symm) (Nat.lt_asymm hlt)
    have hnk : n.testBit k = true := by
      cases h : n.testBit k
      · exact absurd (hzk.trans h.symm) hdk
      · rfl
    refine ⟨k, List.mem_range.mpr hkb, hnk, fun j _ ↦ ⟨fun h ↦ h ▸ hzk, habove j⟩⟩
  · rintro ⟨k, hk, hnk, hP⟩
    refine Nat.lt_of_testBit k ((hP k hk).1 rfl) hnk fun j hkj ↦ ?_
    rcases Nat.lt_or_ge j bits with h | h
    · exact (hP j (List.mem_range.mpr h)).2 hkj
    · rw [(above j h).1, (above j h).2]

end LeanCircuitFormal

end
