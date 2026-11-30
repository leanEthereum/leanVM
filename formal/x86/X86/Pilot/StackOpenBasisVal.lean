module

public import X86.Pilot.LeafBalanceEqTab
public import X86.Pilot.NC36Model

/-!
# `stack_open::open`'s basis: the claim blocks' values

The claim blocks task (`NC36Model`) states `gamma` as `resA` over the point in memory and its range as `firstNZ` /
`lastE`; the model (`claimBlocks`) as `eqPart` over the point's values and `firstNz` / `endNz`. `eqPart_resA`:
`eqPart` of a point in memory is `resA`'s table (`eqSerial_eqT`); `firstNz_map`, `endNz_map`: the scans agree.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Pilot.StackOpenModel
open X86.Pilot.StackOpenDefs (esAt eAt)
open X86.Pilot.EqTableSerial (El eqT toV toV_lo toV_hi)
open X86.Pilot.BasisEq (midN posN atN)
open X86.Pilot.LeafBalanceEqTab (eqSerial_eqT take_map_range drop_map_range getD_map_range)
open X86.Pilot.NC36Model (resA ptA firstNZ lastE lastE_zero zero_of_lastE)

@[expose] public section

theorem eAt_toV (d : DataMem) (p : BitVec 64) (i : Nat) : eAt d p i = toV (ptA d p i) := by
  unfold eAt ptA toV
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem esAt_toV (d : DataMem) (p : BitVec 64) (n : Nat) : esAt d p n = (List.range n).map (toV ∘ ptA d p) := by
  unfold esAt
  exact List.map_congr_left fun i _ => eAt_toV d p i

theorem toV_zero : toV (0, 0) = 0 := by decide

theorem toV_eq_zero {x : El} : toV x = 0 ↔ x = (0, 0) := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact toV_zero⟩
  have h1 := toV_lo x
  have h2 := toV_hi x
  rw [h] at h1 h2
  exact Prod.ext (by rw [← h1]; decide) (by rw [← h2]; decide)

/-- The point's coordinates from 6 on, as `resA` reads them. -/
theorem ptA_shift (d : DataMem) (p : BitVec 64) (i : Nat) :
    ptA d (p + BitVec.ofNat 64 (16 * 6)) i = ptA d p (i + 6) := by
  unfold ptA
  rw [BitVec.add_assoc p, ← BitVec.ofNat_add, show 16 * 6 + 16 * i = 16 * (i + 6) by omega]

theorem div_eq_iff {i K q : Nat} (hK : 0 < K) : i / K = q ↔ q * K ≤ i ∧ i < q * K + K := by
  constructor
  · rintro rfl
    have h1 := Nat.div_mul_le_self i K
    have h2 := Nat.lt_div_mul_add (a := i) hK
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by rw [Nat.add_mul, Nat.one_mul]; exact h2)

/-- **`eq_part(point, offset, 6..lv)` of a point in memory is `resA`'s table.** -/
theorem eqPart_resA (d : DataMem) (p : BitVec 64) (n o lv : Nat) (h6 : 6 ≤ lv) :
    eqPart (esAt d p n) o 6 lv = (List.range (2 ^ (lv - 6))).map (toV ∘ resA d p n o 6 lv) := by
  have hmid : min (max (esAt d p n).length 6) lv = midN n 6 lv := by
    simp only [esAt, List.length_map, List.length_range]
    unfold midN
    by_cases h1 : n < 6
    · simp only [h1, ite_true]; omega
    · by_cases h2 : n < lv
      · simp only [h1, h2, ite_true, ite_false]; omega
      · simp only [h1, h2, ite_false]; omega
  have hml : 6 ≤ midN n 6 lv ∧ midN n 6 lv ≤ lv ∧ (6 ≤ n → midN n 6 lv ≤ n) := by
    unfold midN
    by_cases h1 : n < 6
    · simp only [h1, ite_true]; omega
    · by_cases h2 : n < lv
      · simp only [h1, h2, ite_true, ite_false]; omega
      · simp only [h1, h2, ite_false]; omega
  have heq : ((esAt d p n).drop 6).take (midN n 6 lv - 6) =
      (List.range (midN n 6 lv - 6)).map (toV ∘ ptA d (p + BitVec.ofNat 64 (16 * 6))) := by
    rw [esAt_toV]
    by_cases hn : 6 ≤ n
    · rw [drop_map_range hn, take_map_range (by omega)]
      exact List.map_congr_left fun i _ => by simp only [Function.comp, ptA_shift]
    · have : midN n 6 lv - 6 = 0 := by
        unfold midN; simp only [show n < 6 by omega, ite_true]
      rw [this]
      rfl
  unfold eqPart
  dsimp only
  rw [hmid, heq, eqSerial_eqT]
  refine List.map_congr_left fun i _ => ?_
  have hK : 0 < 2 ^ (midN n 6 lv - 6) := Nat.two_pow_pos _
  have hpos : posN o 6 (midN n 6 lv) lv = o / 2 ^ midN n 6 lv % 2 ^ (lv - midN n 6 lv) * 2 ^ (midN n 6 lv - 6) := rfl
  simp only [Function.comp, resA, hpos]
  by_cases hc : i / 2 ^ (midN n 6 lv - 6) = o / 2 ^ midN n 6 lv % 2 ^ (lv - midN n 6 lv)
  · have hc' := (div_eq_iff hK).mp hc
    have hm : i % 2 ^ (midN n 6 lv - 6) = i - o / 2 ^ midN n 6 lv % 2 ^ (lv - midN n 6 lv) * 2 ^ (midN n 6 lv - 6) := by
      have := Nat.div_add_mod i (2 ^ (midN n 6 lv - 6))
      rw [hc, Nat.mul_comm] at this
      omega
    simp only [hc, hc', and_self, ite_true]
    rw [getD_map_range (Nat.mod_lt _ hK), hm]
    rfl
  · have hc' : ¬(o / 2 ^ midN n 6 lv % 2 ^ (lv - midN n 6 lv) * 2 ^ (midN n 6 lv - 6) ≤ i ∧
        i < o / 2 ^ midN n 6 lv % 2 ^ (lv - midN n 6 lv) * 2 ^ (midN n 6 lv - 6) + 2 ^ (midN n 6 lv - 6)) :=
      fun h => hc ((div_eq_iff hK).mpr h)
    simp only [hc, hc', ite_false]
    exact toV_zero.symm

/-- **`firstNz` of a table is `firstNZ`.** -/
theorem firstNz_map (f : Nat → El) : ∀ N, firstNz ((List.range N).map (toV ∘ f)) = firstNZ f N
  | 0 => rfl
  | N + 1 => by
    have ih := firstNz_map f N
    unfold firstNz at ih ⊢
    rw [List.range_succ, List.map_append, List.findIdx?_append]
    cases hf : ((List.range N).map (toV ∘ f)).findIdx? (· ≠ 0) with
    | some t =>
      rw [hf] at ih
      have hne : lastE f N ≠ 0 := fun h0 => by
        obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
        simp only [List.getElem_map, List.getElem_range, Function.comp, ne_eq, decide_eq_true_eq] at hp
        simp only [List.length_map, List.length_range] at hlt
        exact hp (toV_eq_zero.mpr (zero_of_lastE h0 t hlt))
      simp only [Option.some_or, Option.getD_some] at ih ⊢
      simp only [firstNZ, hne, ite_false]
      exact ih
    | none =>
      have hz : ∀ j < N, f j = (0, 0) := fun j hj => by
        have := List.findIdx?_eq_none_iff.mp hf (toV (f j)) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        simp only [ne_eq, decide_eq_false_iff_not, Decidable.not_not] at this
        exact toV_eq_zero.mp this
      simp only [Option.none_or, List.map_cons, List.map_nil, List.findIdx?_cons, List.findIdx?_nil,
        Function.comp, firstNZ, lastE_zero hz, ite_true]
      by_cases h0 : f N = (0, 0)
      · simp only [h0, toV_zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
          Option.map_none, Option.getD_none, ite_true]
      · have : toV (f N) ≠ 0 := fun h => h0 (toV_eq_zero.mp h)
        simp only [this, h0, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false, Option.map_some,
          Option.getD_some, List.length_map, List.length_range, Nat.zero_add]

/-- **`endNz` of a table is `lastE`.** -/
theorem endNz_map (f : Nat → El) : ∀ N, endNz ((List.range N).map (toV ∘ f)) = lastE f N
  | 0 => rfl
  | N + 1 => by
    have ih := endNz_map f N
    unfold endNz at ih ⊢
    simp only [ne_eq] at ih ⊢
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.findIdx?_cons, List.length_append, List.length_map, List.length_range,
      List.length_singleton, Function.comp] at ih ⊢
    by_cases h0 : f N = (0, 0)
    · simp only [h0, toV_zero, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, lastE, ite_true]
      rw [← ih]
      cases (List.findIdx? (fun x => decide ¬x = 0) (List.map (toV ∘ f) (List.range N)).reverse) with
      | none => rfl
      | some t => simp only [Option.map_some, Option.getD_some]; omega
    · have : toV (f N) ≠ 0 := fun h => h0 (toV_eq_zero.mp h)
      simp only [this, h0, not_false_eq_true, decide_true, ite_true, ite_false, lastE, Option.map_some,
        Option.getD_some, Nat.sub_zero]

end

end X86.Pilot.StackOpenBasis
