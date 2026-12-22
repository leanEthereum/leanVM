/-
  LeanVM.Compiler.Check.Complete.Fast.Tab

  The packed tables of a function's defining instructions.
-/

module

/-! # The tables of the fast check -/

namespace LeanVM.Compiler.CheckC.Fast

@[expose] public section

/-- A table of numbers: a tree on the low bits of an index divided by 256, each leaf 256 entries packed. -/
inductive T where
  | leaf (n : Nat)
  | node (l r : T)
  deriving Inhabited

/-- The tables of the instructions: the code of each cell's instruction, the constants of several limbs by number. -/
structure Tabs where
  c : T
  w : T
  deriving Inhabited

end
end LeanVM.Compiler.CheckC.Fast
