/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Depth

  The depth `sample_queries` reads (labels 64 to 74): `log2_strict(block_length)` by the de Bruijn sequence, its
  multiplier and table in the image's static data (`Ent.hmul`, `Ent.htab`). `eq_two_pow` restates
  `Model/Complete/A3.lean`'s private `eq_two_pow_of_log2Strict`.

  ## Main results

  * `eq_two_pow`, `log2_some`, `depth`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Defs

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Verifier

/-- A strict `log2` is the exponent of a power of two. -/
theorem eq_two_pow {n k : ℕ} (h : log2Strict n = some k) : n = 2 ^ k := by
  unfold log2Strict at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨h0, hand⟩ := hc
    rw [bitLength, ite_eq_right h0.ne', Nat.add_sub_cancel]
    have hlo := Nat.log2_self_le h0.ne'
    have hhi := Nat.lt_log2_self (n := n)
    generalize Nat.log2 n = k at hlo hhi ⊢
    by_contra hne
    obtain ⟨m, hm⟩ : ∃ m, n = 2 ^ k + m := ⟨n - 2 ^ k, by omega⟩
    have hmk : m < 2 ^ k := by rw [pow_succ] at hhi; omega
    have h1 : n.testBit k = true := by
      rw [hm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hmk]; rfl
    have h2 : (n - 1).testBit k = true := by
      rw [show n - 1 = 2 ^ k + (m - 1) by omega, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow (by omega)]
      rfl
    have := congrArg (Nat.testBit · k) hand
    simp [Nat.testBit_and, h1, h2] at this
  · cases h

/-- **A block length that passes the test is `2^d`**, `d < 64`, and `log2_strict` is `d`. -/
theorem log2_some {bl : Word} (h0 : bl ≠ 0) (hp : bl &&& bl + 18446744073709551615#64 = 0#64) :
    ∃ d, d < 64 ∧ bl = BitVec.ofNat 64 (2 ^ d) ∧ Model.log2StrictRust bl = some d := by
  have hs : Model.log2StrictRust bl ≠ none := by
    unfold Model.log2StrictRust
    have hc : bl ≠ 0#64 ∧ bl &&& (bl - 1#64) = 0#64 :=
      ⟨h0, by rw [show bl - 1#64 = bl + 18446744073709551615#64 by bv_omega]; exact hp⟩
    simp [hc]
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hs
  have hn := eq_two_pow (by rw [← Model.log2StrictRust_eq]; exact hd)
  have hlt := bl.isLt
  have hd64 : d < 64 := by
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact ⟨d, hd64, BitVec.eq_of_toNat_eq (by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), hd⟩

/-- **The depth the code reads** for `bl = 2^d`, from a memory holding the static data. -/
theorem depth {env : EnvH} {M M' : MachineState} {bl : Word} {d : Nat} (hst : env.Static M) (hst' : env.Static M')
    (hmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data)
    (htab : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ env.data)
    (hd : d < 64) (hbl : bl = BitVec.ofNat 64 (2 ^ d)) :
    BitVec.zeroExtend 64 (M.getByte (0xa0000643#64 + ((bl &&& 0#64 - bl) * M'.getMem 0xa00003d0#64) >>> 58)) =
      BitVec.ofNat 64 d := by
  rw [env.static_data M' hst' _ hmul, hbl]
  obtain ⟨k, hk, ha, hb⟩ := debruijn_table ⟨d, hd⟩
  simp only [MachineState.getByte]
  rw [ha, env.static_data M hst _ (htab k hk)]
  exact hb

end Rv64mc.ProofF.Whir.SampleQueries
