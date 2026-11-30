module

public import X86.Auto.Cuts
public import X86.Code.F.New_call_390ccfe5
public meta import X86.Code.F.New_call_390ccfe5
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `g_powers`' pool task (`New_call_40`): the skeleton

The Rust's named values with their values at the entry and the cuts by what they are; `auto_cuts` infers every
template from the binary. Named values: `i` (18) from `s`, the slots' base (19) read through the closure, slot `i`
(20), `g_pow`'s result (21), the slots' range (22, 23), `8 (e - s)` bytes from `base + 8 s`.
-/

namespace X86.Auto.GPow

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_390ccfe5

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 4), (19, .load 1 0 8),
  (22, .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.var 4) (.lit 8))),
  (23, .bin .mul .W64 (.bin .sub .W64 (.var 3) (.var 4)) (.lit 8))]

/-- Slot `i`, `base + 8 i`. -/
def slotX : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.var 18) (.lit 8))

/-- The entry: the contract's stack (152 bytes below the return address), the closure's word. -/
def cE : Cut2H := { toCut2 := Cut2.entry 152 [(5, 8)] [] [] }

/-- The loop's head, back from `g_pow`, slot `i` carved from the slots. -/
def sk : Skel where
  code := code
  jumps := jumps
  fsz := 152
  entry := cE
  named := named
  heap := [(.var 22, .var 23)]
  cuts := [.head 0, .call 1 [(.rax, 21)], .carve 2 20 slotX 8 0]

auto_cuts [cH, cC, cS] := sk

end

end X86.Auto.GPow
