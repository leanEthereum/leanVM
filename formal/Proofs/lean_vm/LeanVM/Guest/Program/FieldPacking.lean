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

/-- The two K limbs of a word whose top limb is zero, returned as `(lo, hi)`, `word = lo + Y·hi`. Hint the low limb and derive the quotient by Y. Requiring both in K proves `word = lo + Y*hi`, which binds them and the zero top limb. -/
inline_fn splitLimbs (word : Word) : Word × Word := do
  let lo ← B.stackBuf 1
  hint_limbs word lo  -- advice, pinned by the K check below
  let hi ← val ((word + lo[0]) * Y_INV)
  assert_in_k lo[0] hi
  return (lo[0], hi)

/-- A word's top limb, hinted in K as the low limb of `word * Y = c2 + (c0 + c2) Y + c1 Y^2`, so no hinted cell goes unread. The caller binds it by a KECCAK cell it clears the word's top limb of: `word + Y_SQ * top`. -/
inline_fn topLimb (word : FW) : Word := do
  let top ← B.stackBuf 1
  hint_limbs (← val (word * Y_TOWER)) top  -- advice, pinned by the caller's KECCAK cell
  assert_in_k top[0] top[0]
  return top[0]

/-- The word's conjugate over K that takes Y to `y`: x_0 + y (x_1 + y x_2) for its limbs x, hinted in K and weighed back to it. -/
inline_fn conjugate (word : Word) (y : Nat) : Word := do
  let limbs ← B.stackBuf 2
  hint_limbs word limbs  -- advice, pinned by the K checks below
  let top ← val (((word + limbs[0]) * Y_INV + limbs[1]) * Y_INV)
  assert_in_k limbs[0] limbs[1]
  assert_in_k top top
  val (limbs[0] + y * (limbs[1] + y * top))

/-- 1 if the word is zero, else 0: its three limbs, hinted in K and weighed back to it, tested in turn. -/
guest_fn isZero (word : Word) : Word := do
  let limbs ← B.stackBuf 2
  hint_limbs word limbs
  let top ← val (((word + limbs[0]) * Y_INV + limbs[1]) * Y_INV)
  assert_in_k limbs[0] limbs[1]
  assert_in_k top top
  let z ← B.stackBuf 1
  vm_if limbs[0] == 0 then
    vm_if limbs[1] == 0 then
      vm_if top == 0 then
        z[0] := 1
      else
        z[0] := 0
    else
      z[0] := 0
  else
    z[0] := 0
  return z[0]

/-- A permutation's output as the challenge: its first two cells as words, `state[0] + y^2 state[1]`, the sum of lane `i` times `y^i` for `i < 4`. -/
inline_fn challengeFromState (state : List V) : Word := do
  val (state[0] + Y_SQ * state[1])

/-- The challenge, and the output's fourth lane, where a grind's proof of work is: `state[1]` holds lanes 2 and 3. -/
inline_fn challengeLanes (state : List V) : Word × Word := do
  let (_lane2, lane3) ← splitLimbs state[1]
  return (← challengeFromState state, lane3)

end
end LeanVM.Guest.Program
