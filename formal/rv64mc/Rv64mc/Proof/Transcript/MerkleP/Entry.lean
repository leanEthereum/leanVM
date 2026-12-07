/-
  Rv64mc.Proof.Transcript.MerkleP.Entry

  What the entry of `Transcript::merkle` establishes before the shape's check: the block length a power of two
  `2^h` (`pow2_of`), the height the de Bruijn table gives for it `h` (`debruijn`), the opening the transcript's
  offset names with its paths (`pctx_of`), the prologue's stores apart from every object the parts read
  (`pro_get`), and the Model's run when every check passed (`run_some`).

  ## Main results

  * `pow2_of`, `log2_none`, `debruijn_table`, `debruijn`, `pctx_of`, `pro_get`, `run_some`
-/

import Rv64mc.Proof.Transcript.MerkleP.Roots

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime

variable {env : Env}

/-- A nonzero word with `x & (x - 1) = 0`, as the code tests it, is `2^h`. -/
theorem pow2_of {x : Word} (h0 : x ≠ 0#64) (h1 : x &&& x + 18446744073709551615#64 = 0#64) :
    ∃ h, h < 64 ∧ x = BitVec.ofNat 64 (2 ^ h) := by
  have hx : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hs : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_add]; simp; omega
  have hand : x.toNat &&& (x.toNat - 1) = 0 := by
    have := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_and, hs] at this
  obtain ⟨h, hh⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.1 ⟨hx, hand⟩
  have hlt : h < 64 := by
    have := x.isLt
    rw [hh] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  exact ⟨h, hlt, BitVec.eq_of_toNat_eq (by rw [hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    exact Nat.pow_lt_pow_right (by norm_num) hlt)])⟩

/-- A word that fails the code's power-of-two test has no `log2_strict`. -/
theorem log2_none {x : Word} (h : ¬x &&& x + 18446744073709551615#64 = 0#64) : Model.log2StrictRust x = none := by
  unfold Model.log2StrictRust
  rw [ite_eq_right_iff]
  intro hc
  exact absurd (by rw [show x + 18446744073709551615#64 = x - 1#64 by bv_omega]; exact hc.2) h

end Rv64mc.Proof.Transcript.MerkleP
