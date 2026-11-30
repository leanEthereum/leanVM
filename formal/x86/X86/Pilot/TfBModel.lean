module

public import X86.Pilot.TransformCacheModel

/-!
# `AdditiveNttF64::transform_block`, the model

`transform_block` runs the same layers as `transform_in_cache` (`tic`): on a large block, `layers` runs the top `g`
layers over its `2^g` chunks at once, then each chunk `c` goes on at layer `layer + g`, index `index << g | c`
(`tic_split`: `tic` on `nn * 2^(g + s)` words is `tic` on chunks of `nn * 2^s` words for `g` layers, then `tic` on
each chunk).
-/

namespace X86.Pilot.TfB

open X86.Pilot.TransformCache
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

theorem pow_mul_eq (nn s g : Nat) : nn * 2 ^ s * 2 ^ g = nn * 2 ^ (g + s) := by
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm s g]

theorem idx_succ (x : BitVec 64) (g : Nat) :
    x * BitVec.ofNat 64 (2 ^ (g + 1)) = (x + x) * BitVec.ofNat 64 (2 ^ g) := by
  rw [show 2 ^ (g + 1) = 2 ^ g + 2 ^ g by rw [Nat.pow_succ]; omega, BitVec.ofNat_add, BitVec.mul_add,
    BitVec.add_mul]

theorem idx_succ1 (x : BitVec 64) (g q : Nat) (hq : 2 ^ g ≤ q) :
    x * BitVec.ofNat 64 (2 ^ (g + 1)) + BitVec.ofNat 64 q =
      (x + x + 1) * BitVec.ofNat 64 (2 ^ g) + BitVec.ofNat 64 (q - 2 ^ g) := by
  rw [idx_succ, BitVec.add_mul (x := x + x) (y := 1),
    show (1 : BitVec 64) * BitVec.ofNat 64 (2 ^ g) = BitVec.ofNat 64 (2 ^ g) from BitVec.one_mul _, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.add_sub_cancel' hq]

/-- **`tic` split at depth `g`**: on `nn * 2^(g + s)` words, word `i` is chunk `i / c`'s `tic` at layer `L + g`,
index `x 2^g + i / c`, over the top `g` layers' output (`tic` with `c = nn 2^s` words a leaf). -/
theorem tic_split (tw : Nat → BitVec 64 → BitVec 64) {nn : Nat} (hnn : 1 ≤ nn) (s : Nat) :
    ∀ (g L : Nat) (x : BitVec 64) (f : Nat → BitVec 64) (i : Nat), i < nn * 2 ^ s * 2 ^ g →
      tic tw nn (g + s) L x f i =
        tic tw nn s (L + g) (x * BitVec.ofNat 64 (2 ^ g) + BitVec.ofNat 64 (i / (nn * 2 ^ s)))
          (fun t => tic tw (nn * 2 ^ s) g L x f (i / (nn * 2 ^ s) * (nn * 2 ^ s) + t)) (i % (nn * 2 ^ s))
  | 0, L, x, f, i, hi => by
    have hc : 0 < nn * 2 ^ s := Nat.mul_pos (by omega) (Nat.two_pow_pos s)
    have hq : i / (nn * 2 ^ s) = 0 := Nat.div_eq_of_lt (by simpa using hi)
    have hr : i % (nn * 2 ^ s) = i := Nat.mod_eq_of_lt (by simpa using hi)
    have hx : x * BitVec.ofNat 64 (2 ^ 0) + BitVec.ofNat 64 0 = x := by simp
    rw [hq, hr, Nat.add_zero, hx]
    simp only [Nat.zero_mul, Nat.zero_add, tic]
  | g + 1, L, x, f, i, hi => by
    have hc : 0 < nn * 2 ^ s := Nat.mul_pos (by omega) (Nat.two_pow_pos s)
    have e1 : nn * 2 ^ s * 2 ^ g = nn * 2 ^ (g + s) := pow_mul_eq nn s g
    have e2 : nn * 2 ^ s * 2 ^ (g + 1) = nn * 2 ^ (g + s) + nn * 2 ^ (g + s) := by
      rw [pow_mul_eq, Nat.add_right_comm, pow_succ_mul]
    rw [show g + 1 + s = (g + s) + 1 by omega]
    simp only [tic]
    rw [e1]
    have hdm := Nat.div_add_mod i (nn * 2 ^ s)
    have hml := Nat.mod_lt i hc
    split
    · rename_i hlt
      have hq : i / (nn * 2 ^ s) < 2 ^ g := (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_comm]; omega)
      rw [tic_split tw hnn s g (L + 1) (x + x) _ i (by omega), idx_succ, show L + 1 + g = L + (g + 1) by omega]
      refine tic_congr tw nn s _ _ _ _ (fun t ht => ?_) _ hml
      have : i / (nn * 2 ^ s) * (nn * 2 ^ s) + t < nn * 2 ^ (g + s) := by
        have h1 := Nat.mul_le_mul_left (nn * 2 ^ s) (Nat.succ_le_of_lt hq)
        rw [Nat.mul_succ] at h1
        have h2 : i / (nn * 2 ^ s) * (nn * 2 ^ s) = nn * 2 ^ s * (i / (nn * 2 ^ s)) := Nat.mul_comm _ _
        omega
      simp only [this, ↓reduceIte]
    · rename_i hge
      have hq : 2 ^ g ≤ i / (nn * 2 ^ s) := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm, e1]; omega)
      have hsub : (i - nn * 2 ^ (g + s)) / (nn * 2 ^ s) = i / (nn * 2 ^ s) - 2 ^ g := by
        rw [← e1, Nat.sub_mul_div]
      have hmod : (i - nn * 2 ^ (g + s)) % (nn * 2 ^ s) = i % (nn * 2 ^ s) := by
        rw [← e1, Nat.sub_mul_mod (by omega)]
      rw [tic_split tw hnn s g (L + 1) (x + x + 1) _ _ (by omega), hsub, hmod,
        show L + 1 + g = L + (g + 1) by omega, idx_succ1 x g _ hq]
      refine tic_congr tw nn s _ _ _ _ (fun t ht => ?_) _ hml
      have h3 := Nat.mul_le_mul_left (nn * 2 ^ s) hq
      have h4 : i / (nn * 2 ^ s) * (nn * 2 ^ s) = nn * 2 ^ s * (i / (nn * 2 ^ s)) := Nat.mul_comm _ _
      have h1 : ¬ i / (nn * 2 ^ s) * (nn * 2 ^ s) + t < nn * 2 ^ (g + s) := by omega
      have h2 : i / (nn * 2 ^ s) * (nn * 2 ^ s) + t - nn * 2 ^ (g + s) =
          (i / (nn * 2 ^ s) - 2 ^ g) * (nn * 2 ^ s) + t := by
        rw [Nat.sub_mul, Nat.mul_comm (2 ^ g)]
        omega
      simp only [h1, ↓reduceIte, h2]

end

end X86.Pilot.TfB
