module

public import X86.Auto.Leaf
public import X86.Auto.Cuts
public import X86.Auto.BornInfer
public import X86.Code.F.Program_encode_2f991b8e
public import X86.Code.F.Program_g_pow_e150fc98
public meta import X86.Code.F.Program_encode_2f991b8e
public meta import X86.Sym
public meta import X86.Auto.Leaf
public meta import X86.Auto.Cuts
public meta import X86.Auto.BornInfer

/-!
# `isa::program::encode` (`Program_encode_2f991b8e`): the entry cuts, one per tag

`encode(op)` (RSI the `Op`, RDI the 13-word result) dispatches on the tag byte through a jump table, stages the
exponents in a frame array and calls `g_pow` for each of the first `n`. Case `t` knows the tag and sends the indirect
jump (directive 11) to the table's entry `t`.
-/

namespace X86.Auto.ApEnc

open X86 X86.Sym X86.Cfg X86.Code.F.Program_encode_2f991b8e

@[expose] public section

def jtL : Label := ".LJTI.Program_encode_2f991b8e.0"

/-- Where the jump table sends tag `t`. -/
def tgtL (t : Nat) : Label :=
  match t with
  | 0 => ".LProgram_encode_2f991b8e_1"
  | 1 => ".LProgram_encode_2f991b8e_2"
  | 2 => ".LProgram_encode_2f991b8e_6"
  | 3 => ".LProgram_encode_2f991b8e_7"
  | 4 => ".LProgram_encode_2f991b8e_8"
  | _ => ".LProgram_encode_2f991b8e_9"

/-- The directives of the table's targets, by tag. -/
def tgtI (t : Nat) : Nat :=
  match t with
  | 0 => 12
  | 1 => 64
  | 2 => 28
  | 3 => 44
  | 4 => 23
  | _ => 131

/-- The jumps of case `t`. -/
def jt (t : Nat) : List (Nat × Nat) := if t < 6 then (11, tgtI t) :: jumps else jumps

/-- The entry in case `t`: the frame (224 bytes with the call's return slot), the `Op` (40), the result (104). -/
def cE (t : Nat) : Cut2H :=
  { toCut2 := Cut2.entry 328 [(4, 40), (5, 104)] [(jtL, 48)]
      ((List.range 6).map (fun j => ⟨3, 8 * j, 8, .label (tgtL j)⟩) ++ [⟨1, 0, 1, .lit t⟩]) }

/-- Tag 0 (`Xor`): the loop head, the counter `r13` (18) born at 0. -/
def sk0 : Skel where
  code := code
  jumps := jt 0
  fsz := 328
  entry := cE 0
  named := [(19, .var 4), (20, .var 5)]
  regions := [(4, 40), (5, 104)]
  stopList := some [98]
  locs := [(0, [(.r13, .var 18)], [])]
  unlocs := [(0, [.r15, .rdx, .rdi, .r8, .r9, .r10, .r11])]
  bounds := [(98, .var 18, 9), (103, .var 18, 9)]
  cuts := [.stop 98 (init := [(18, .lit 0)]), .call 1 [(.rax, 21)]]

auto_cuts [c0h, c0c] := sk0

end

end X86.Auto.ApEnc
