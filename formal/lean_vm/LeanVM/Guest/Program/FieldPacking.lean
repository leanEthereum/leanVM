/-
  LeanVM.Guest.Program.FieldPacking

  The guest's section "field packing".
-/

module

public import LeanVM.Guest.Program.Support
public import LeanVM.Guest.Program.Config

/-!
# Field packing

A word is a cell, so a value a KECCAK hashes or a transcript absorbs needs no check of its own. Exposing a word's two K limbs is the one thing that does: the tower representation is unique, so proving that the exposed lanes are in K and weight back to the word is the whole check, no equality to make, one less hint to distrust.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- Packs two limbs into one word: `dsts[0] = a + Y·b`, after checking that `a` and `b` are both in K (which makes the packing unique). -/
inline_fn pack64x2 (a b : Word) (dsts : List V) : Unit := do
  assert_in_k a b
  dsts[0] := a + Y_TOWER * b

/-- The two K limbs of `word`, returned as `(lo, hi)`, `word = lo + Y·hi`. Hint the low limb and derive the quotient by Y. Requiring both in K proves `word = lo + Y*hi`, which binds them. -/
inline_fn splitLimbs (word : Word) : Word × Word := do
  let lo ← B.stackBuf 1
  hint_limbs word lo  -- advice, pinned by the K check below
  let hi ← val ((word + lo[0]) * Y_INV)
  assert_in_k lo[0] hi
  return (lo[0], hi)

/-- 1 if the word is zero, else 0: its norm lo^2 + x lo hi + hi^2 is in K and zero only at zero (y^2 + x y + 1 is irreducible over K). -/
guest_fn isZero (word : Word) : Word := do
  let (lo, hi) ← splitLimbs word
  let z ← B.stackBuf 1
  vm_if lo * lo + GEN * lo * hi + hi * hi == 0 then
    z[0] := 1
  else
    z[0] := 0
  return z[0]

/-- A challenge is the sponge's first two lanes, its first cell: `state[0]` of the permutation output `state`. -/
inline_fn challengeFromState (state : List V) : Word := do
  return state[0]

end
end LeanVM.Guest.Program
