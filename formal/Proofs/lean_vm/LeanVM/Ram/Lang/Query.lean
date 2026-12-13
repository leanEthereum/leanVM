/-
  LeanVM.Ram.Lang.Query

  How the compiler's language encodes a query to the random permutation.
-/

module

public import LeanVM.Ram.Lang
public import Common.RandomPermutation

namespace LeanVM.Ram.Lang

open Common

@[expose] public section

/-- A query: `forward x` as the constructor with tag `0`, `inverse y` with tag `1`. -/
instance {S : Type} [MachineEncoding S] : MachineEncoding (PermutationQuery S) where
  encodeValue
    | .forward x => .constructor 0 [encodeValue x]
    | .inverse y => .constructor 1 [encodeValue y]

end

end LeanVM.Ram.Lang
