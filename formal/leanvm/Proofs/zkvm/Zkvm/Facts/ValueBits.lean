/-
  Zkvm.Facts.ValueBits

  Words read as numbers and numbers read as field elements: `kToNat`, `K.ofBits`, `eOfNat`.
-/

module

public import Common.FieldBits
public import Spec.Iop.Multilinear

/-!
# Words and numbers

The announced sizes are read from scalars `eOfNat n` and decoded by `kToNat` of their first limb
(`kToNat_eOfNat`); a word is the bits of its number (`ofBits_kToNat`).
-/

namespace LeanVM.Facts

open LeanVM.Parameters Iop Common.Parameters

@[expose] public section

theorem kToNat_ofBits (n : ℕ) : kToNat (K.ofBits n) = n % 2 ^ 64 := by
  simp [kToNat, K.ofBits]

theorem ofBits_kToNat (a : K) : K.ofBits (kToNat a) = a := K.ofBits_toNat a

theorem eOfNat_limb_one (n : ℕ) : (eOfNat n).limb 1 = 0 := by simp [eOfNat]

theorem kToNat_eOfNat {n : ℕ} (h : n < 2 ^ 64) : kToNat ((eOfNat n).limb 0) = n := by
  simp only [eOfNat, limb_ofK, Fin.isValue, Fin.val_zero, ↓reduceIte, kToNat_ofBits,
    Nat.mod_eq_of_lt h]

end

end LeanVM.Facts
