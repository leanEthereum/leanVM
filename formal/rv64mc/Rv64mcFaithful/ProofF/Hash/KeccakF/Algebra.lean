/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Algebra

  The faithful image's `keccak_f` computes θ's column parities in its own order of XORs (`c_code`): each is the
  legacy proof's `cR` (`Proof/Hash/KeccakF/Round.lean`, Env-free, reused).

  ## Main results

  * `c0_code` to `c4_code`
-/

import Rv64mc.Proof.Hash.KeccakF.Round

namespace Rv64mc.ProofF.Hash.KeccakF

open Rv64mc.Proof.Hash.KeccakF (cR xor_left_comm)

variable (a : List (BitVec 64))

theorem c0_code : a.getD 20 0 ^^^ a.getD 5 0 ^^^ (a.getD 15 0 ^^^ a.getD 10 0) ^^^ a.getD 0 0 = cR a 0 := by
  simp only [cR, Nat.reduceAdd, BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm]

theorem c1_code : a.getD 1 0 ^^^ a.getD 6 0 ^^^ (a.getD 21 0 ^^^ a.getD 16 0) ^^^ a.getD 11 0 = cR a 1 := by
  simp only [cR, Nat.reduceAdd, BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm]

theorem c2_code : a.getD 2 0 ^^^ a.getD 7 0 ^^^ (a.getD 22 0 ^^^ a.getD 17 0) ^^^ a.getD 12 0 = cR a 2 := by
  simp only [cR, Nat.reduceAdd, BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm]

theorem c3_code : a.getD 3 0 ^^^ a.getD 8 0 ^^^ (a.getD 23 0 ^^^ a.getD 18 0) ^^^ a.getD 13 0 = cR a 3 := by
  simp only [cR, Nat.reduceAdd, BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm]

theorem c4_code : a.getD 4 0 ^^^ a.getD 9 0 ^^^ (a.getD 24 0 ^^^ a.getD 19 0) ^^^ a.getD 14 0 = cR a 4 := by
  simp only [cR, Nat.reduceAdd, BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm]

/-- χ's lane as the code computes it, the `and` first. -/
theorem chiA (a b c : BitVec 64) : (c &&& ~~~b) ^^^ a = a ^^^ (~~~b &&& c) := by
  rw [BitVec.xor_comm, BitVec.and_comm]

/-- χ's lane as the code computes it, the lane first. -/
theorem chiB (a b c : BitVec 64) : a ^^^ (c &&& ~~~b) = a ^^^ (~~~b &&& c) := by
  rw [BitVec.and_comm]

/-- χ and ι's lane `0` as the code computes it. -/
theorem chi0 (a b c r : BitVec 64) : (c &&& ~~~b) ^^^ (r ^^^ a) = (a ^^^ (~~~b &&& c)) ^^^ r := by
  rw [BitVec.and_comm, BitVec.xor_comm r a, ← BitVec.xor_assoc, BitVec.xor_comm (~~~b &&& c) a]

end Rv64mc.ProofF.Hash.KeccakF
