module

public import Spec.Field

/-!
# What the field fragments' statements share

How a contract reads `K` elements in a vector register, on either architecture.
-/

@[expose] public section

namespace FieldAsm.Statement

open LeanVM.Parameters

/-- The low quadword of a 128-bit value. -/
def low (v : BitVec 128) : BitVec 64 := v.setWidth 64

/-- The bits of a `K` element. -/
def bits (a : K) : BitVec 64 := a.lane.toBitVec

/-- The quadwords `[lo, hi]`, `lo` in the low half. -/
def pair (lo hi : K) : BitVec 128 := bits hi ++ bits lo

/-- The carry-less product of two `K` elements, their product before its reduction, its high word in bits 64 to 127. -/
def clmulK (a b : K) : BitVec 128 :=
  (K.clmul 64 a.lane 0 b.lane 0 0).1.toBitVec ++ (K.clmul 64 a.lane 0 b.lane 0 0).2.toBitVec

/-- `K.reduce` of a 128-bit value, its high word in bits 64 to 127. -/
def reduceK (v : BitVec 128) : K := ⟨K.reduce (.ofBitVec (v.extractLsb' 64 64)) (.ofBitVec (v.setWidth 64))⟩

end FieldAsm.Statement
