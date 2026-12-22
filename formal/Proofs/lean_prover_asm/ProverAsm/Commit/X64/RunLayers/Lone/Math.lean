module

public import ProverAsm.Field.Reduce

/-!
# The closures' product, lane by lane

`run_layers`' closures multiply four lanes at once (`vpclmulqdq` with immediates `0` and `17`), split
each 128-bit product into its low word `lo` and high word `hi` (`vpunpck{l,h}qdq`), fold `hi` by
`x^4 + x^3 + x + 1` with shifts (`tailLow`) and the at most four bits that spill past `x^63` by a
byte lookup in the shuffle table `.LCPI63{5,6,7}_0` indexed by `hi >> 60` (`spillOf`). That is
`ProverAsm.Field.reduce` (`lane_mul`), so `K`'s product.
-/

namespace ProverAsm.Commit.X64.RunLayers

open LeanVM.Parameters

@[expose] public section

/-- `h · (x^4 + x^3 + x + 1)`'s low word. -/
def tailLow (x : BitVec 64) : BitVec 64 := x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)

/-- The shuffle table's entry at the nibble `c = hi >> 60`: the bits of `hi · (x^4 + x^3 + x + 1)`
past `x^63`, `(c >> 3) ^ (c >> 1) ^ c`, folded once more. -/
def spillOf (c : BitVec 64) : BitVec 64 := tailLow ((c >>> 3) ^^^ (c >>> 1) ^^^ c)

end

public section

/-- The low word of the carry-less product. -/
abbrev clLo (v t : BitVec 64) : BitVec 64 := (BitVec.clmul v t).setWidth 64

/-- The high word of the carry-less product. -/
abbrev clHi (v t : BitVec 64) : BitVec 64 := (BitVec.clmul v t >>> 64).setWidth 64

theorem shr_shr (x : BitVec 64) (a b : Nat) : x >>> a >>> b = x >>> (a + b) := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight]
  congr 1
  omega

/-- **The closures' reduction is `K`'s product**: `lo ^ tailLow hi ^ spillOf (hi >> 60)`. -/
theorem lane_mul (v t : BitVec 64) :
    clLo v t ^^^ tailLow (clHi v t) ^^^ spillOf (clHi v t >>> 60) =
      (K.ofLane (UInt64.ofBitVec v) * K.ofLane (UInt64.ofBitVec t)).lane.toBitVec := by
  rw [← ProverAsm.Field.reduce_clmul]
  simp only [ProverAsm.Field.reduce, ProverAsm.Field.reduceHalves, spillOf,
    tailLow, shr_shr, clLo, clHi]
  simp only [BitVec.shiftLeft_xor_distrib]
  ac_rfl

end

end ProverAsm.Commit.X64.RunLayers
