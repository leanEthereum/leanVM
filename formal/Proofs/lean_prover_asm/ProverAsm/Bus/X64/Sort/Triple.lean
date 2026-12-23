module

public import ProverAsm.Bus.X64.Sort.IpnKey.Key

/-!
# `(usize, Placement)` elements

The 24-byte elements of `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)` (`TripleAt`), ordered by
their key `index`, the word at `16` (`Le`, `tripleKey`). `ipnsort<(usize, Placement)>` and
`small_sort_general<(usize, Placement)>` sort them.
-/

namespace ProverAsm.Bus.X64.Sort

open ProverAsm.Contract.Sort IpnKey

@[expose] public section

/-- An element: `(usize, (variables, index))`. -/
abbrev T := Nat × Nat × Nat

/-- The order: by `index`. -/
abbrev Le (x y : T) : Prop := x.2.2 ≤ y.2.2

/-- The elements: `(usize, Placement)`, by `index`. -/
def tripleKey : KeyElem T 24 16 where
  dflt := (0, 0, 0)
  At := TripleAt
  key x := x.2.2
  moves := tripleAt_moves
  keyAt _ _ _ h := h.2.2
  mapped := tripleAt_mapped
  hko := by decide

end

end ProverAsm.Bus.X64.Sort
