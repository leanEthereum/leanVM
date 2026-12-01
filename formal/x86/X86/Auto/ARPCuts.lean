module

public import X86.Auto.Cuts
public import X86.Auto.RulesHD
public import X86.Code.F.Add_round_poly_7884dce4
public import X86.Code.Loc.Add_round_poly_7884dce4
public import X86.Code.F.Add_scalar_364b598d
public meta import X86.Code.F.Add_round_poly_7884dce4
public meta import X86.Code.Loc.Add_round_poly_7884dce4
public meta import X86.Code.F.Add_scalar_364b598d
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `ProverState::add_round_poly` (`Add_round_poly_7884dce4`): the skeleton

`add_scalar(c)` for each coefficient but the fixed one, then the tail call of `grind(0)`. The frame: five pushes and
the call's return slot (48 bytes below the return address); `add_scalar`'s window is the allocator's below it. Named
values: `16 n` (18, RBX), `16 fixed` (19, R12). Heap range: the coefficients (`16 n` bytes at RSI). The loop's head
(turn `16 i` = ghost 20), element `i` carved there (21), back from `add_scalar`.
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Code.F.Add_round_poly_7884dce4

@[expose] public section

/-- `16 fixed` as the binary computes it from `eq` (CL): `((CL xor 1) as a byte) << 4`. -/
def fixT : Sym := .bin .shl .W32 (.un (.zext .W8) .W32 (.bin .merge .W8 (.var 2) (.bin .xor .W8 (.var 2) (.lit 1))))
  (.lit 4)

def named : List (Nat × Sym) := [(18, .bin .shl .W64 (.var 3) (.lit 4)), (19, fixT)]

def coef : Sym × Sym := (.var 4, .var 18)
def heapE : List (Sym × Sym) := [(.var 4, Skel.substV named (.var 18))]

def cE : Cut2H := { toCut2 := Cut2.entry 48 [] [] [], heap := heapE }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 48
  entry := cE
  named := named
  heap := [coef]
  cuts := [.head 0 (init := [(20, .lit 0)]) (stepped := some [20]),
    .carve 1 21 (.bin .add .W64 (.var 4) (.var 20)) 16 0,
    .callRet (callAt code locFiles locs X86.Code.F.Add_scalar_364b598d.sym) []]

auto_cuts [c1, c2, c3] := sk

end

end X86.Auto.ARP
