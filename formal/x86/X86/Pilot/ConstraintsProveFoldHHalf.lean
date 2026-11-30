module

public import X86.Pilot.ConstraintsProveFoldHDefs
public import X86.Pilot.ConstraintsProveFoldKit

/-!
# `constraints::prove`: the state after `fold_state`'s tasks

`stateAt_half`: a state of `2 ^ a` rows whose first `half` vectors hold `VecOk`'s values and whose others are kept
is `halfSt r` of the state (row `i < 2 ^ a / 2` sits in vector `v < half`, row `i + 2 ^ a / 2` in the same lane of
`v + half`).
-/

namespace X86.Pilot.ConstraintsProveFoldHHalf

open X86 X86.Model X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveCuts
open X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldHDefs X86.Pilot.ConstraintsProveFoldKit
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

theorem ltw {a b c w : Nat} (hc : c < w) : a * w + c < b * w ↔ a < b := by
  constructor
  · intro h
    refine Nat.lt_of_not_le fun hb => ?_
    have := Nat.mul_le_mul_right w hb
    omega
  · intro h
    have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega

theorem halfCol_hi (r : V) {col : List V} {i : Nat} (hi : col.length / 2 ≤ i) :
    (halfCol r col).getD i 0 = col.getD i 0 := by
  unfold halfCol
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [foldCol_len]; exact hi),
    foldCol_len, List.getElem?_drop, show col.length / 2 + (i - col.length / 2) = i by omega]

theorem foldCol_get (r : V) {col : List V} {i : Nat} (hi : i < col.length / 2) :
    (foldCol r col).getD i 0 = col.getD i 0 ^^^ mulE r (col.getD i 0 ^^^ col.getD (i + col.length / 2) 0) := by
  unfold foldCol
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

/-- A row of `halfSt`. -/
theorem stAt_half {r : V} {st0 : State} {c R i : Nat} (hc : c < st0.length) (hl : (st0.getD c []).length = R) :
    stAt (halfSt r st0) c i = if i < R / 2 then stAt st0 c i ^^^ mulE r (stAt st0 c i ^^^ stAt st0 c (i + R / 2))
      else stAt st0 c i := by
  unfold stAt halfSt
  rw [getD_map_lt hc [] []]
  split
  · rename_i h
    rw [halfCol_get r (by omega), foldCol_get r (by omega), hl]
  · rename_i h
    exact halfCol_hi r (by omega)

/-- **The state after the tasks.** -/
theorem stateAt_half {d d2 : DataMem} {p : BitVec 64} {L w a : Nat} {r : V} {st0 : State}
    (hSt : StateAt d p L w (2 ^ a) st0) (ha : 1 ≤ a) (hV : VecOk d d2 p L r)
    (hU : ∀ v, L / 2 ≤ v → v < L → ∀ l < 8,
      word128 d2 (at' p (128 * v + 16 * l)) = word128 d (at' p (128 * v + 16 * l))) :
    StateAt d2 p L w (2 ^ a) (halfSt r st0) := by
  obtain ⟨h1, h2, h3⟩ := hSt
  have hlen : (halfSt r st0).length = w := by unfold halfSt; rw [List.length_map, h1]
  have hcol : ∀ c < w, ((halfSt r st0).getD c []).length = 2 ^ a := fun c hc => by
    unfold halfSt
    rw [getD_map_lt (by omega) [] [], halfCol_len, h2 c hc]
  have hv := fun c (hc : c < w) i => stAt_half (r := r) (st0 := st0) (c := c) (i := i) (by omega) (h2 c hc)
  have e2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  refine ⟨hlen, hcol, ?_⟩
  by_cases h8 : 8 < 2 ^ a
  · simp only [h8, ↓reduceIte] at h3 ⊢
    obtain ⟨hL, hw⟩ := h3
    refine ⟨hL, fun c hc i hi => ?_⟩
    have h4 : 4 ≤ a := by
      refine Nat.le_of_not_lt fun h3 => ?_
      have : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have e16 : 2 ^ a = 16 * 2 ^ (a - 4) := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
    generalize 2 ^ (a - 4) = X at e16
    have hX : 1 ≤ X := by omega
    rw [e16] at hL hi hw
    rw [show 16 * X / 8 = 2 * X by omega] at hL
    have hL2 : L / 2 = X * w := by rw [hL, Nat.mul_assoc]; omega
    rw [hv c hc i, e16, show 16 * X / 2 = 8 * X by omega]
    by_cases hih : i < 8 * X
    · simp only [hih, ↓reduceIte]
      have hvl : i / 8 * w + c < L / 2 := by rw [hL2]; exact (ltw hc).mpr (by omega)
      have hrow := hw c hc (i + 8 * X) (by omega)
      rw [show (i + 8 * X) / 8 = i / 8 + X by omega, show (i + 8 * X) % 8 = i % 8 by omega, Nat.add_mul,
        show i / 8 * w + X * w + c = i / 8 * w + c + L / 2 by rw [hL2]; omega] at hrow
      rw [hV _ hvl _ (Nat.mod_lt _ (by decide)), hw c hc i hi, hrow]
    · simp only [hih, ↓reduceIte]
      have hvl : L / 2 ≤ i / 8 * w + c := by
        rw [hL2]
        refine Nat.le_of_not_lt fun h => ?_
        have := (ltw (a := i / 8) (b := X) hc).mp (by have := Nat.le_add_right (i / 8 * w) c; omega)
        omega
      have hvu : i / 8 * w + c < L := by
        rw [hL, Nat.mul_assoc, show 2 * (X * w) = (2 * X) * w by rw [Nat.mul_assoc]]
        exact (ltw hc).mpr (by omega)
      rw [hU _ hvl hvu _ (Nat.mod_lt _ (by decide)), hw c hc i hi]
  · simp only [h8, ↓reduceIte] at h3 ⊢
    obtain ⟨hL, hw⟩ := h3
    refine ⟨hL, fun c hc i hi => ?_⟩
    generalize 2 ^ (a - 1) = Y at e2
    rw [e2] at hL hi hw
    have hL2 : L / 2 = Y * w := by rw [hL, Nat.mul_assoc]; omega
    rw [hv c hc i, e2, show 2 * Y / 2 = Y by omega]
    by_cases hih : i < Y
    · simp only [hih, ↓reduceIte]
      have hvl : i * w + c < L / 2 := by rw [hL2]; exact (ltw hc).mpr hih
      have hrow := hw c hc (i + Y) (by omega)
      rw [Nat.add_mul, show i * w + Y * w + c = i * w + c + L / 2 by rw [hL2]; omega] at hrow
      have e0 : ∀ v, 128 * v = 128 * v + 16 * 0 := fun v => by omega
      rw [e0 (i * w + c), hV _ hvl 0 (by decide), ← e0, ← e0, hw c hc i hi, hrow]
    · simp only [hih, ↓reduceIte]
      have hvl : L / 2 ≤ i * w + c := by
        rw [hL2]
        refine Nat.le_of_not_lt fun h => ?_
        have := (ltw (a := i) (b := Y) hc).mp (by have := Nat.le_add_right (i * w) c; omega)
        omega
      have hvu : i * w + c < L := by
        rw [hL, Nat.mul_assoc, show 2 * (Y * w) = (2 * Y) * w by rw [Nat.mul_assoc]]
        exact (ltw hc).mpr (by omega)
      have e0 : ∀ v, 128 * v = 128 * v + 16 * 0 := fun v => by omega
      rw [e0 (i * w + c), hU _ hvl hvu 0 (by decide), ← e0, hw c hc i hi]

end

end X86.Pilot.ConstraintsProveFoldHHalf
