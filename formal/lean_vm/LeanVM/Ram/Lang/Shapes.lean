module

public import EthLib.Cryptography.Hash.Keccak
public import Mathlib.Tactic.NormNum

/-!
# Two lanes as one number, for the compiler

A leanXMSS digest, parameter or randomizer is EthLib's two lanes (`Lanes2`), which the machine
encodes as the number `lo + 2^64 · hi` of their `16` little-endian bytes. A compiled reader builds
them from that number (`lanes2OfFin`, `Rule.lanes2OfFin`) and a compiled encoder reads it back
(`lanes2Nat`, `Rule.lanes2Nat`), each the same machine value.
-/

@[expose] public section

namespace LeanVM.Ram.Lang

open EthLib.Cryptography.Hash.Keccak (Lanes2)

/-- Two lanes from the number they make. -/
def lanes2OfFin (i : Fin (2 ^ 128)) : Lanes2 :=
  ⟨i.val.toUInt64, (i.val / 2 ^ 64).toUInt64⟩

/-- The number two lanes make, `lo + 2^64 · hi`. -/
def lanes2Nat (w : Lanes2) : ℕ := w.lo.toNat + 2 ^ 64 * w.hi.toNat

theorem lanes2Nat_lanes2OfFin (i : Fin (2 ^ 128)) : lanes2Nat (lanes2OfFin i) = i.val := by
  have hi := i.isLt
  have h1 : i.val / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc i.val < 2 ^ 128 := hi
      _ = 2 ^ 64 * 2 ^ 64 := by norm_num
  simp only [lanes2Nat, lanes2OfFin, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1]
  have := Nat.mod_add_div i.val (2 ^ 64)
  omega

end LeanVM.Ram.Lang
