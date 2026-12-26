/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.Placed

  The functions with placed `KECCAK`s, `64` functions a chunk, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

/-!
# The functions with placed `KECCAK`s, checked

Each theorem is one chunk of functions (`placedChunk`).
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core LeanVM.Guest

@[expose] public section

theorem placed_c0 : placedChunk 0 = true := by decide +kernel

theorem placed_c1 : placedChunk 1 = true := by decide +kernel

theorem placed_c2 : placedChunk 2 = true := by decide +kernel

theorem placed_c3 : placedChunk 3 = true := by decide +kernel

theorem placed_c4 : placedChunk 4 = true := by decide +kernel

theorem placed_c5 : placedChunk 5 = true := by decide +kernel

theorem placed_c6 : placedChunk 6 = true := by decide +kernel

theorem placed_c7 : placedChunk 7 = true := by decide +kernel

theorem placed_c8 : placedChunk 8 = true := by decide +kernel

theorem placed_c9 : placedChunk 9 = true := by decide +kernel

theorem placed_c10 : placedChunk 10 = true := by decide +kernel

theorem placed_c11 : placedChunk 11 = true := by decide +kernel

theorem placed_c12 : placedChunk 12 = true := by decide +kernel

theorem placed_c13 : placedChunk 13 = true := by decide +kernel

theorem placed_c14 : placedChunk 14 = true := by decide +kernel

theorem placed_c15 : placedChunk 15 = true := by decide +kernel

theorem placed_c16 : placedChunk 16 = true := by decide +kernel

theorem placed_c17 : placedChunk 17 = true := by decide +kernel

theorem placed_c18 : placedChunk 18 = true := by decide +kernel

theorem placed_c19 : placedChunk 19 = true := by decide +kernel

theorem placed_c20 : placedChunk 20 = true := by decide +kernel

theorem placed_c21 : placedChunk 21 = true := by decide +kernel

theorem placed_c22 : placedChunk 22 = true := by decide +kernel

theorem placed_c23 : placedChunk 23 = true := by decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
