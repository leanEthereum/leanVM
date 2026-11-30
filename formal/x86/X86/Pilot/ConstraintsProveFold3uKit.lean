module

public import X86.Pilot.ConstraintsProveFold3Defs

/-!
# `constraints::prove`: `unpack` at eight rows, its values

`unpack_vals`: `unpack`'s elements `i w + c` (`i < 8`) hold row `i` of column `c` of the folded state, read from the
state's low half (`halfSt`) in its first `w` vectors. `wOf_air`: the width from the air's group count.
-/

namespace X86.Pilot.ConstraintsProveFold3uKit

open X86 X86.Model X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldKit X86.Pilot.ConstraintsProveFold3Defs
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The width from the air's group count. -/
theorem wOf_air {m : MachineData} {j : Nat} {s : RS} {t : Nat}
    (h : (tbOf m j s t).air = airAt m.dmem (airA m t)) :
    wOf m j s t = 1 + 2 * (word m.dmem (at' (airA m t) 40)).toNat := by
  unfold wOf
  rw [h]
  simp [airAt, formAt, Form.width]

/-- **`unpack`'s values at eight rows**: element `i w + c` is row `i` of column `c` folded. -/
theorem unpack_vals {d1 : MachineData} {d0 d2 : DataMem} {B : BitVec 64} {L w : Nat} {r : V} {st0 : State}
    (hw : Unpack.wOf d1 = w) (hn : Unpack.nOf d1 = 8 * w)
    (hSt : StateAt d0 (Unpack.sptr d1) L w 16 (halfSt r st0))
    (hk : ∀ c < w, ∀ g < 16, word d1.dmem (Unpack.sptr d1 + BitVec.ofNat 64 (128 * c + 8 * g)) =
      word d0 (Unpack.sptr d1 + BitVec.ofNat 64 (128 * c + 8 * g)))
    (hv : ∀ u < Unpack.nOf d1, ∀ h < 16,
      word d2 (B + BitVec.ofNat 64 (128 * u + 8 * h)) = Unpack.unpackW d1 u h) :
    ∀ c < w, ∀ i < 8, word128 d2 (at' B (128 * (i * w + c))) = stAt (st0.map (foldCol r)) c i := by
  intro c hc i hi
  have e1 : (i + 1) * w ≤ 8 * w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at e1
  have hu : i * w + c < Unpack.nOf d1 := by rw [hn]; omega
  have hmod : (i * w + c) % w = c := by
    rw [show i * w + c = c + i * w by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have hdiv : (i * w + c) / w = i := by
    rw [show i * w + c = c + w * i by rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hc, Nat.zero_add]
  have h0 : word d2 (B + BitVec.ofNat 64 (128 * (i * w + c))) =
      word d1.dmem (Unpack.sptr d1 + BitVec.ofNat 64 (128 * c + 8 * (2 * i))) := by
    have := hv _ hu 0 (by decide)
    simpa [Unpack.unpackW, Unpack.shifted, Unpack.stW, hw, hmod, hdiv] using this
  have h1 : word d2 (B + BitVec.ofNat 64 (128 * (i * w + c) + 8)) =
      word d1.dmem (Unpack.sptr d1 + BitVec.ofNat 64 (128 * c + 8 * (2 * i + 1))) := by
    have := hv _ hu 1 (by decide)
    simpa [Unpack.unpackW, Unpack.shifted, Unpack.stW, hw, hmod, hdiv] using this
  obtain ⟨hl, hcl, h4⟩ := hSt
  simp only [show 8 < 16 by decide, ↓reduceIte] at h4
  have hv0 := h4.2 c hc i (by omega)
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.zero_mul, Nat.zero_add] at hv0
  -- The values: the folded column's row `i`.
  have hl0 : st0.length = w := by unfold halfSt at hl; rwa [List.length_map] at hl
  have hcol := hcl c hc
  unfold halfSt at hcol
  rw [getD_map_lt (by omega) [] [], halfCol_len] at hcol
  have hst : stAt (halfSt r st0) c i = stAt (st0.map (foldCol r)) c i := by
    unfold stAt halfSt
    rw [getD_map_lt (by omega) [] [], getD_map_lt (by omega) [] [], halfCol_get r (by omega)]
  rw [← hst, ← hv0]
  unfold word128
  have a0 : at' B (128 * (i * w + c)) = B + BitVec.ofNat 64 (128 * (i * w + c)) := rfl
  have a1 : at' B (128 * (i * w + c)) + BitVec.ofNat 64 8 = B + BitVec.ofNat 64 (128 * (i * w + c) + 8) := by
    rw [at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have b0 : at' (Unpack.sptr d1) (128 * c + 16 * i) =
      Unpack.sptr d1 + BitVec.ofNat 64 (128 * c + 8 * (2 * i)) := by
    rw [at', show 128 * c + 16 * i = 128 * c + 8 * (2 * i) by omega]
  have b1 : at' (Unpack.sptr d1) (128 * c + 16 * i) + BitVec.ofNat 64 8 =
      Unpack.sptr d1 + BitVec.ofNat 64 (128 * c + 8 * (2 * i + 1)) := by
    rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * c + 16 * i + 8 = 128 * c + 8 * (2 * i + 1) by omega]
  rw [a1, a0, b1, b0, h0, h1, hk c hc _ (by omega), hk c hc _ (by omega)]

end

end X86.Pilot.ConstraintsProveFold3uKit
