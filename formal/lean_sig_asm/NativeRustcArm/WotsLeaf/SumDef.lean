module

public import Elf.Arm.Sym

/-!
# The nibbles a sum adds up
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym

@[expose] public section

/-- A nibble of a byte of memory: the region, the offset, whether it is the high nibble. -/
abbrev Nib := Nat × Nat × Bool

/-- The nibbles a tree of additions of nibbles of one-byte loads adds up, as the code computes
them (a shift or a mask of a load; a sum of at most 17 nibbles through an extended byte). A sum
of more than 1000 nibbles is rejected: the sums' bounds need it. -/
def sumNib : Sym → Option (List Nib)
  | .bin op w a b => match op, a, b with
    | .add, a, b => match sumNib a, sumNib b with
      | some x, some y => if (w = .W64 ∨ w = .W32) ∧ (x ++ y).length ≤ 1000 then some (x ++ y) else none
      | _, _ => none
    | .and, .load r o 1, .lit 15 => if w = .W64 ∨ w = .W32 then some [(r, o, false)] else none
    | _, _, _ => none
  | .un op w a => match op, a with
    | .ubfm 4 63, .load r o 1 => if w = .W64 then some [(r, o, true)] else none
    | .ubfm 4 31, .load r o 1 => if w = .W32 then some [(r, o, true)] else none
    | .shift .LSR 4, .load r o 1 => if w = .W64 then some [(r, o, true)] else none
    | .extend ⟨.UXTB, .E0⟩, e => match sumNib e with
      | some l => if w = .W64 ∧ l.length ≤ 17 then some l else none
      | none => none
    | _, _ => none
  | _ => none

end

end NativeRustcArm.WotsLeaf
