module

public import X86.Pilot.StackOpenBasisVal

/-!
# `stack_open::open`'s basis: `eq_part(point, offset, s..e)` of a point in memory

`eqPart_resAs`: `eqPart` of a point in memory over any `s ≤ e` is `resA`'s table (as `eqPart_resA` for `s = 6`).
`vecE_tbl`: a 64-element vector whose buffer holds a table `f` (`TblAt`) has elements `toV ∘ f`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Pilot.StackOpenModel
open X86.Pilot.StackOpenDefs (esAt eAt vecE)
open X86.Pilot.EqTableSerial (El eqT toV TblAt)
open X86.Pilot.BasisEq (midN posN)
open X86.Pilot.LeafBalanceEqTab (eqSerial_eqT take_map_range drop_map_range getD_map_range)
open X86.Pilot.NC36Model (resA ptA)

@[expose] public section

theorem ptA_shiftS (d : DataMem) (p : BitVec 64) (s i : Nat) :
    ptA d (p + BitVec.ofNat 64 (16 * s)) i = ptA d p (i + s) := by
  unfold ptA
  rw [BitVec.add_assoc p, ← BitVec.ofNat_add, show 16 * s + 16 * i = 16 * (i + s) by omega]

/-- **`eq_part(point, offset, s..e)` of a point in memory is `resA`'s table.** -/
theorem eqPart_resAs (d : DataMem) (p : BitVec 64) (n o s e : Nat) (hse : s ≤ e) :
    eqPart (esAt d p n) o s e = (List.range (2 ^ (e - s))).map (toV ∘ resA d p n o s e) := by
  have hmid : min (max (esAt d p n).length s) e = midN n s e := by
    simp only [esAt, List.length_map, List.length_range]
    unfold midN
    by_cases h1 : n < s
    · simp only [h1, ite_true]; omega
    · by_cases h2 : n < e
      · simp only [h1, h2, ite_true, ite_false]; omega
      · simp only [h1, h2, ite_false]; omega
  have hml : s ≤ midN n s e ∧ midN n s e ≤ e ∧ (s ≤ n → midN n s e ≤ n) := by
    unfold midN
    by_cases h1 : n < s
    · simp only [h1, ite_true]; omega
    · by_cases h2 : n < e
      · simp only [h1, h2, ite_true, ite_false]; omega
      · simp only [h1, h2, ite_false]; omega
  have heq : ((esAt d p n).drop s).take (midN n s e - s) =
      (List.range (midN n s e - s)).map (toV ∘ ptA d (p + BitVec.ofNat 64 (16 * s))) := by
    rw [esAt_toV]
    by_cases hn : s ≤ n
    · rw [drop_map_range hn, take_map_range (by omega)]
      exact List.map_congr_left fun i _ => by simp only [Function.comp, ptA_shiftS]
    · have : midN n s e - s = 0 := by
        unfold midN; simp only [show n < s by omega, ite_true, Nat.sub_self]
      rw [this]
      rfl
  unfold eqPart
  dsimp only
  rw [hmid, heq, eqSerial_eqT]
  refine List.map_congr_left fun i _ => ?_
  have hK : 0 < 2 ^ (midN n s e - s) := Nat.two_pow_pos _
  have hpos : posN o s (midN n s e) e = o / 2 ^ midN n s e % 2 ^ (e - midN n s e) * 2 ^ (midN n s e - s) := rfl
  simp only [Function.comp, resA, hpos]
  by_cases hc : i / 2 ^ (midN n s e - s) = o / 2 ^ midN n s e % 2 ^ (e - midN n s e)
  · have hc' := (div_eq_iff hK).mp hc
    have hm : i % 2 ^ (midN n s e - s) = i - o / 2 ^ midN n s e % 2 ^ (e - midN n s e) * 2 ^ (midN n s e - s) := by
      have := Nat.div_add_mod i (2 ^ (midN n s e - s))
      rw [hc, Nat.mul_comm] at this
      omega
    simp only [hc, hc', and_self, ite_true]
    rw [getD_map_range (Nat.mod_lt _ hK), hm]
    rfl
  · have hc' : ¬(o / 2 ^ midN n s e % 2 ^ (e - midN n s e) * 2 ^ (midN n s e - s) ≤ i ∧
        i < o / 2 ^ midN n s e % 2 ^ (e - midN n s e) * 2 ^ (midN n s e - s) + 2 ^ (midN n s e - s)) :=
      fun h => hc ((div_eq_iff hK).mpr h)
    simp only [hc, hc', ite_false]
    exact toV_zero.symm

/-- **A table in a buffer**, read as elements. -/
theorem esAt_tbl {d : DataMem} {p : BitVec 64} {f : Nat → El} {N : Nat} (h : TblAt d p f N) :
    esAt d p N = (List.range N).map (toV ∘ f) := by
  rw [esAt_toV]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  obtain ⟨h1, h2⟩ := h j hj
  simp only [Function.comp, ptA]
  rw [h1, h2]

end

end X86.Pilot.StackOpenBasis
