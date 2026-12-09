module

public import Elf.Arm.Sym

/-!
# The bytes a sum adds up
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym

@[expose] public section

/-- The bytes a tree of additions of one-byte loads adds up. -/
def sumLoads : Sym → Option (List (Nat × Nat))
  | .bin .add .W64 a b => match sumLoads a, sumLoads b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | .load r o 1 => some [(r, o)]
  | _ => none

end

end NativeRustcArm.WotsLeaf
