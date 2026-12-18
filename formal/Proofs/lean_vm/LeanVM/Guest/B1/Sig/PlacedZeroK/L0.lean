/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.L0

  `main_loop3`'s placed-write analysis and check over its chunks `0` to `12`, by the kernel: each chunk's step of
  the pass and its check from the pass's returned facts, in one declaration.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroK.LPass

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core

@[expose] public section

theorem l_chunk_0 : lChunk 0 := by decide +kernel

theorem l_chunk_1 : lChunk 1 := by decide +kernel

theorem l_chunk_2 : lChunk 2 := by decide +kernel

theorem l_chunk_3 : lChunk 3 := by decide +kernel

theorem l_chunk_4 : lChunk 4 := by decide +kernel

theorem l_chunk_5 : lChunk 5 := by decide +kernel

theorem l_chunk_6 : lChunk 6 := by decide +kernel

theorem l_chunk_7 : lChunk 7 := by decide +kernel

theorem l_chunk_8 : lChunk 8 := by decide +kernel

theorem l_chunk_9 : lChunk 9 := by decide +kernel

theorem l_chunk_10 : lChunk 10 := by decide +kernel

theorem l_chunk_11 : lChunk 11 := by decide +kernel

theorem l_chunk_12 : lChunk 12 := by decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
