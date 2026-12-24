module

public import ProverAsm.Model.KeccakGkr.Open.StepSums

/-!
# `step_sums`' slot scans and groups, step by step (the model)

The code scans a table's slots one at a time and pushes each weighted one; then it cuts the
weighted slots into groups, the largest power of two up to `8` at a time.

- `slotsUpto w i`: the weighted slots below `i`; `weightedSlots w = slotsUpto w (w.size / 64)`,
  `slotsUpto_succ` the scan's step;
- `slotW_false_iff`: a slot is not weighted when its `64` weights are zero; `e_eq_zero_iff`: a
  weight is zero when its three limbs are;
- `splitGroups_fuel`: `splitGroups` with enough fuel is `splitGroups l.length l`;
  `splitGroups_step`: its first group is the first `grpSize` slots;
- `grpSize_eq`: the code's size, `2^63 >>> clz n` capped at `8`, is `grpSize n`.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters

@[expose] public section

/-- Slot `s` of `w` has a nonzero weight. -/
def slotW (w : Array E) (s : Nat) : Bool :=
  (List.range 64).any fun z ↦ w.getD (64 * s + z) 0 != 0

/-- The weighted slots of `w` below `i`. -/
def slotsUpto (w : Array E) (i : Nat) : List Nat := (List.range i).filter (slotW w)

/-- A group's size for `n` slots left: the largest power of two up to `n`, at most `8`. -/
def grpSize (n : Nat) : Nat := min 8 (2 ^ Nat.log2 n)

end

public section

theorem weightedSlots_eq (w : Array E) : weightedSlots w = slotsUpto w (w.size / 64) := rfl

theorem slotsUpto_zero (w : Array E) : slotsUpto w 0 = [] := rfl

theorem slotsUpto_succ (w : Array E) (i : Nat) :
    slotsUpto w (i + 1) = slotsUpto w i ++ (if slotW w i then [i] else []) := by
  unfold slotsUpto
  rw [List.range_succ, List.filter_append]
  by_cases h : slotW w i <;> simp [h]

theorem slotW_false_iff (w : Array E) (s : Nat) :
    slotW w s = false ↔ ∀ z < 64, w.getD (64 * s + z) 0 = 0 := by
  unfold slotW
  simp only [List.any_eq_false, List.mem_range, bne_iff_ne, ne_eq, Decidable.not_not]

theorem slotW_true_iff (w : Array E) (s : Nat) :
    slotW w s = true ↔ ∃ z < 64, w.getD (64 * s + z) 0 ≠ 0 := by
  unfold slotW
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq]

theorem slotsUpto_length_le (w : Array E) (i : Nat) : (slotsUpto w i).length ≤ i := by
  unfold slotsUpto
  exact (List.length_filter_le _ _).trans (List.length_range).le

theorem lt_of_mem_slotsUpto {w : Array E} {i s : Nat} (h : s ∈ slotsUpto w i) : s < i := by
  unfold slotsUpto at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

/-- A weight is zero exactly when its three limbs are. -/
theorem e_eq_zero_iff (x : E) : x = 0 ↔ x.c0.lane = 0 ∧ x.c1.lane = 0 ∧ x.c2.lane = 0 := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The code's test of a weight's limbs, `(c1 | c0) | c2 = 0`. -/
theorem or3_eq_zero_iff (a b c : BitVec 64) : (a ||| b) ||| c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have ha : a = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or] at this ⊢
      revert this; cases a.getLsbD i <;> simp
    have hb : b = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or] at this ⊢
      revert this; cases b.getLsbD i <;> simp
    have hc : c = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or] at this ⊢
      revert this; cases c.getLsbD i <;> simp
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-! ## Groups -/

theorem splitGroups_fuel : ∀ (fuel : Nat) (l : List Nat), l.length ≤ fuel →
    splitGroups fuel l = splitGroups l.length l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | fuel + 1, [], _ => by simp [splitGroups]
  | fuel + 1, a :: l, h => by
    have hpos : 1 ≤ 2 ^ Nat.log2 (a :: l).length := Nat.one_le_two_pow
    have hp' : 1 ≤ 2 ^ Nat.log2 (l.length + 1) := Nat.one_le_two_pow
    have hd : ((a :: l).drop (min 8 (2 ^ Nat.log2 (a :: l).length))).length ≤ l.length := by
      simp only [List.length_drop, List.length_cons]; omega
    have hf : ((a :: l).drop (min 8 (2 ^ Nat.log2 (a :: l).length))).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at h ⊢; omega
    have e1 := splitGroups_fuel fuel _ hf
    have e2 := splitGroups_fuel l.length _ hd
    show splitGroups (fuel + 1) (a :: l) = splitGroups (l.length + 1) (a :: l)
    simp only [splitGroups]
    rw [e1, e2]

theorem grpSize_pos {n : Nat} : 1 ≤ grpSize n := by
  unfold grpSize
  have : 1 ≤ 2 ^ Nat.log2 n := Nat.one_le_two_pow
  omega

theorem grpSize_le {n : Nat} (hn : n ≠ 0) : grpSize n ≤ n := by
  unfold grpSize
  have := Nat.log2_self_le hn
  omega

/-- **The first group** of `l`: its first `grpSize` slots. -/
theorem splitGroups_step {l : List Nat} (hl : l ≠ []) :
    splitGroups l.length l = l.take (grpSize l.length) ::
      splitGroups (l.drop (grpSize l.length)).length (l.drop (grpSize l.length)) := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hp' : 1 ≤ 2 ^ Nat.log2 (l'.length + 1) := Nat.one_le_two_pow
  have hd : ((a :: l').drop (min 8 (2 ^ Nat.log2 (a :: l').length))).length ≤ l'.length := by
    simp only [List.length_drop, List.length_cons]; omega
  show splitGroups (l'.length + 1) (a :: l') = _
  simp only [splitGroups]
  rw [splitGroups_fuel l'.length _ hd]
  rfl

theorem splitGroups_nil (n : Nat) : splitGroups n [] = [] := by
  cases n <;> rfl

/-- **The code's size**: `2^63 >>> clz n`, capped at `8` (`lzcnt`, `shrx`, `cmp $8`), is
`grpSize n`. -/
theorem shr_clz_eq {x : BitVec 64} (hx : x ≠ 0) :
    ((BitVec.ofNat 64 (2 ^ 63)) >>> x.clz.toNat).toNat = 2 ^ Nat.log2 x.toNat := by
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide : 0 < 64) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have hcn : x.clz.toNat ≤ 63 := by
    have h := BitVec.clz_lt_iff_ne_zero.mpr hx
    rw [BitVec.lt_def] at h
    simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat] at h
    omega
  have hlog : Nat.log2 x.toNat = 63 - x.clz.toNat := by
    have hx0 : x.toNat ≠ 0 := fun h ↦ hx (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [Nat.log2_eq_iff hx0]
    constructor
    · simpa using h1
    · have : 64 - x.clz.toNat = 63 - x.clz.toNat + 1 := by omega
      rw [← this]; exact h2
  rw [hlog, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 63 % 2 ^ 64 = 2 ^ 63 by decide]
  rw [Nat.pow_div (by omega) (by decide)]

end

end ProverAsm.Model.KeccakGkr
