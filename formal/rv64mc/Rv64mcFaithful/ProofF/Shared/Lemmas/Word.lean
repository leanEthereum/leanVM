/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Word

  **Word arithmetic** the code's address computations need, over `BitVec 64` alone.

  ## Main results

  * `shl4_eq`: `n << 4` is `16 n` as a word
-/

namespace Rv64mc.ProofF.Shared

/-- **`n << 4` is `16 n`** as a word. -/
theorem shl4_eq (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

end Rv64mc.ProofF.Shared
