module

public import X86.Basic

/-!
# A memory between two: a change split in two

`patch d s p n`: `d` with the `n` bytes from `p` those of `s`. A change of `d1` into `d2` outside `X` and a block is,
through `patch d2 d1 p n` (`d2` with the block's bytes put back), a change outside `X` and then one inside the block
(`splitMid`): a call writing a block and its stack is a call writing its stack, then a write of the block.
-/

namespace X86.Pilot.WitPHead

open X86

@[expose] public section

theorem itT {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

theorem itF {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬c) : (if c then a else b) = b :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

/-- `d` with the `n` bytes from `p` those of `s`. -/
def patch (d s : DataMem) (p : BitVec 64) : Nat → DataMem
  | 0 => d
  | n + 1 =>
    match s.get? (p + BitVec.ofNat 64 n) with
    | some v => (patch d s p n).insert (p + BitVec.ofNat 64 n) v
    | none => (patch d s p n).erase (p + BitVec.ofNat 64 n)

theorem inRange_succ {p q : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) :
    (q - p).toNat < n + 1 ↔ (q - p).toNat < n ∨ p + BitVec.ofNat 64 n = q := by
  have e1 : ∀ x : BitVec 64, p + x - p = x := fun x => by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact .inl h
    · refine .inr ?_
      have : BitVec.ofNat 64 n = q - p := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, h]
      rw [this, BitVec.add_comm, BitVec.sub_add_cancel]
  · rintro (h | h)
    · omega
    · rw [← h, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      omega

theorem patch_get (d s : DataMem) (p : BitVec 64) :
    ∀ n, n ≤ 2 ^ 64 → ∀ q, (patch d s p n).get? q = if (q - p).toNat < n then s.get? q else d.get? q
  | 0, _, q => by
    simp only [patch, Nat.not_lt_zero, ite_false]
  | n + 1, hn, q => by
    have ih := patch_get d s p n (by omega)
    have e := inRange_succ (p := p) (q := q) (n := n) (by omega)
    unfold patch
    split
    · next v hv =>
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]
      by_cases h : p + BitVec.ofNat 64 n = q
      · subst h
        rw [itT rfl, itT (e.mpr (.inr rfl)), ← hv, Std.ExtHashMap.get?_eq_getElem?]
      · rw [itF h, ← Std.ExtHashMap.get?_eq_getElem?, ih q]
        by_cases h2 : (q - p).toNat < n
        · rw [itT h2, itT (e.mpr (.inl h2)), Std.ExtHashMap.get?_eq_getElem?]
        · have h3 : ¬(q - p).toNat < n + 1 := fun h3 => (e.mp h3).elim h2 h
          rw [itF h2, itF h3, Std.ExtHashMap.get?_eq_getElem?]
    · next hv =>
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, beq_iff_eq]
      by_cases h : p + BitVec.ofNat 64 n = q
      · subst h
        rw [itT rfl, itT (e.mpr (.inr rfl)), ← hv, Std.ExtHashMap.get?_eq_getElem?]
      · rw [itF h, ← Std.ExtHashMap.get?_eq_getElem?, ih q]
        by_cases h2 : (q - p).toNat < n
        · rw [itT h2, itT (e.mpr (.inl h2)), Std.ExtHashMap.get?_eq_getElem?]
        · have h3 : ¬(q - p).toNat < n + 1 := fun h3 => (e.mp h3).elim h2 h
          rw [itF h2, itF h3, Std.ExtHashMap.get?_eq_getElem?]

/-- **A change outside `X` and a block, split**: through `d2` with the block's bytes put back. -/
theorem splitMid {d1 d2 : DataMem} {X : BitVec 64 → Prop} {p : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (hf : SameOutside d1 d2 fun q => X q ∨ InRange p n q) (hk : Kept d1 d2) :
    SameOutside d1 (patch d2 d1 p n) X ∧ SameOutside (patch d2 d1 p n) d2 (InRange p n) ∧
      Kept d1 (patch d2 d1 p n) ∧ Kept (patch d2 d1 p n) d2 := by
  have e := patch_get d2 d1 p n hn
  have pos : ∀ q, (q - p).toNat < n → (patch d2 d1 p n).get? q = d1.get? q := fun q h => by
    rw [e q, itT h]
  have neg : ∀ q, ¬(q - p).toNat < n → (patch d2 d1 p n).get? q = d2.get? q := fun q h => by
    rw [e q, itF h]
  refine ⟨fun q hq => ?_, fun q hq => (neg q hq).symm, fun q hq => ?_, fun q hq => ?_⟩
  · by_cases h : (q - p).toNat < n
    · exact pos q h
    · rw [neg q h]; exact hf q fun h' => h'.elim hq h
  · by_cases h : (q - p).toNat < n
    · rw [pos q h]; exact hq
    · rw [neg q h]; exact hk q hq
  · by_cases h : (q - p).toNat < n
    · rw [pos q h] at hq; exact hk q hq
    · rwa [neg q h] at hq

end

end X86.Pilot.WitPHead
