/-
  LeanVM.Facts.Lanes

  A 64-bit lane and its eight little-endian bytes (`littleEndianLane`, `wordBytes`), read through
  `Common.Lanes`.
-/

module

import Common.Lanes
public import Statement.Keccak
public import Mathlib.Tactic.ToAdditive

/-!
# A lane and its bytes

Lane `i` of bytes is lane `0` of the bytes from `8 i` (`littleEndianLane_eq_drop`), and the lane
of a word's bytes is the word (`littleEndianLane_wordBytes_append`).
-/

namespace LeanVM.Protocol.KeccakHash

public section

open LeanVM.RpmVcv

theorem littleEndianLane_eq_drop (bs : List UInt8) (i : ℕ) :
    littleEndianLane bs i = littleEndianLane (bs.drop (8 * i)) 0 := by
  rw [leLane_eq_bytesLane, leLane_eq_bytesLane, Nat.mul_zero, List.drop_zero]

theorem littleEndianLane_wordBytes_append (w : UInt64) (rest : List UInt8) :
    littleEndianLane (wordBytes w ++ rest) 0 = w := by
  rw [leLane_eq_bytesLane, Nat.mul_zero, List.drop_zero, bytesLane_wordBytes_append]

end

end LeanVM.Protocol.KeccakHash
