/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.L1

  `main_loop4`'s placed-write analysis and check over its chunks `13` to `17` and its last block, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroK.LPass

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest.Core

@[expose] public section

theorem l_chunk_13 : lChunk 13 := by decide +kernel

theorem l_chunk_14 : lChunk 14 := by decide +kernel

theorem l_chunk_15 : lChunk 15 := by decide +kernel

theorem l_chunk_16 : lChunk 16 := by decide +kernel

theorem l_chunk_17 : lChunk 17 := by decide +kernel

/-- **The last block's claims**: the pass returns `lP`, and the check's from `lP` finds bad values in `lBadIdx`
alone. -/
theorem l_last : (anL l3SmK [] (lS 18) lLast).2.getD 0 = lP ∧
    ∀ p ∈ chkL l3SmK l3Rp [] lP (lNF 18) [] lLast, lOk p := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
