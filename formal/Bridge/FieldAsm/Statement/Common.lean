module

public import Spec.Field
public import Kraken.Mem
public import Bridge.FieldAsm.Code.Powers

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

/-- Coefficient `k` of `x * y` with `y^3 = y + 1` folded but before the reductions of `K`. -/
def unreducedE (k : Fin 3) (x y : E) : BitVec 128 :=
  match k with
  | 0 => clmulK x.c0 y.c0 ^^^ clmulK x.c1 y.c2 ^^^ clmulK x.c2 y.c1
  | 1 => clmulK x.c0 y.c1 ^^^ clmulK x.c1 y.c0 ^^^ clmulK x.c1 y.c2 ^^^ clmulK x.c2 y.c1 ^^^ clmulK x.c2 y.c2
  | 2 => clmulK x.c0 y.c2 ^^^ clmulK x.c1 y.c1 ^^^ clmulK x.c2 y.c0 ^^^ clmulK x.c2 y.c2

/-- From `base` in `m`, the `K` inverse's tables: word `w` of `powers.bin` at byte `8 w`. -/
def Powers (m : Mem 64) (base : BitVec 64) : Prop :=
  ∀ w < Code.powers.length, Mem.loadInt m (base + BitVec.ofNat 64 (8 * w)) 8 = some (Code.powers.getD w 0 : Int)

end FieldAsm.Statement
