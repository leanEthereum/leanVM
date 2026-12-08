/-
  LeanVM.Guest.B1.Sig.SphByte

  `verify_sig_lean_sphincs`'s byte reads (`sp_from_bytes`) are sound: a mark range checked below
  `256` and read off the byte table is the word of its exponent.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.InterfaceP
import LeanVM.Guest.CoreLemmas
import LeanVM.Parameters.Generator

/-!
# Byte reads

* `sph_range`: a range check against `g^(K-1)`, on a memory image of at most `2^32` words, passes
  only for `x = g^e`, `e < K`;
* `sat_byteRead`: `byte_bits[mark]` with its mark range checked below `256` (`byteRead`) is the word
  of the mark's exponent `e < 256`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value

@[expose] public section

/-- **A range check**: against `g^(K-1)`, on a memory image of at most `2^32` words, the value is
`g^e` for some `e < K`. -/
theorem sph_range {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {x y t1 t2 : E} {K : ℕ}
    (hK : 1 ≤ K) (hK' : K ≤ 2 ^ 32) (h1 : LoadHolds L.read x 0 t1)
    (hk : ofK (addressOfIndex (K - 1)) = x * y) (h2 : LoadHolds L.read y 0 t2) :
    ∃ e < K, x = ofK (addressOfIndex e) := by
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hκ
  obtain ⟨hx, h1⟩ := h1
  obtain ⟨hy, h2⟩ := h2
  rw [addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (read_some_iff hκ64 L _ _).mp h2
  have ex : x = ofK (addressOfIndex i) := by rw [eq_ofK_limb hx, hi]
  have ey : y = ofK (addressOfIndex j) := by rw [eq_ofK_limb hy, hj]
  rw [ex, ey, ← ofK_mul, addressOfIndex, addressOfIndex, ← pow_add] at hk
  have hij := gpow_injOn (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective hk).symm
  exact ⟨i, by omega, ex⟩

/-- The range check's constant below `256`: `g^255`. -/
theorem word_g255 : word 9223372036854810629 0 = ofK (addressOfIndex 255) := by
  rw [word, K.ofBits_zero, ← ofK_eq_ofLimbs]
  exact congrArg ofK (by decide +kernel)

/-- **A byte read**: the mark range checked below `256` and the word read off the byte table at it,
on a memory image of at most `2^32` words holding the table, are `g^e` and the word of `e`. -/
theorem sat_byteRead {κ : ℕ} (hκ : κ ≤ 32) {L : MemoryImage κ} {ρ : SphName → E}
    (hbb : ByteBits L.read (ρ .byteBits)) {mark byte : SphName} {rc : ℕ → SphName}
    (h : Cmd.SatList L.read ρ (byteRead mark rc byte)) :
    ∃ e < 256, ρ mark = ofK (addressOfIndex e) ∧ ρ byte = word e 0 := by
  simp only [byteRead, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, vT] at h
  obtain ⟨⟨r1, r2, r3⟩, hl⟩ := h
  rw [word_g255] at r2
  obtain ⟨e, he, hm⟩ := sph_range hκ L (K := 256) (by norm_num) (by norm_num) r1 r2 r3
  obtain ⟨hbbK, hbbv⟩ := hbb e he
  refine ⟨e, he, hm, ?_⟩
  obtain ⟨-, hl⟩ := hl
  have hp : ρ .byteBits * ρ mark = ofK ((ρ .byteBits).limb 0 * addressOfIndex e) := by
    rw [hm, ofK_mul, ← eq_ofK_limb hbbK]
  have hl0 : (ofK ((ρ .byteBits).limb 0 * addressOfIndex e)).limb 0 =
      (ρ .byteBits).limb 0 * addressOfIndex e := by simp
  rw [hp, hl0] at hl
  simp only [addressOfIndex, pow_zero, mul_one] at hl hbbv
  rw [hbbv] at hl
  exact (Option.some.inj hl).symm

end
end LeanVM.Guest.B1.Sig
