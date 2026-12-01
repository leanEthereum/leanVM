module

public import X86.Auto.RoundCuts
public import X86.Auto.Leaf
public import X86.Auto.Outer
public import X86.Auto.Why
public meta import X86.Auto.RoundCuts
public meta import X86.Sym

/-!
# `Sumcheck::round`: the walks and every edge, decided
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Code.F.Round_2cec2052

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk w1 := run code jumps sk.stops c1.i c1.toCut2.S
auto_walk w2 := run code jumps sk.stops c2.i (wSA c2.toCut2.S)
auto_walk w3 := run code jumps sk.stops c3.i c3.toCut2.S
auto_walk w4 := run code jumps sk.stops c4.i c4.toCut2.S
auto_walk w5 := run code jumps sk.stops c5.i c5.toCut2.S
auto_walk w6 := run code jumps sk.stops c6.i c6.toCut2.S
auto_walk w7 := run code jumps sk.stops c7.i c7.toCut2.S
auto_walk w8 := run code jumps sk.stops c8.i c8.toCut2.S
auto_walk w11 := run code jumps sk.stops c11.i c11.toCut2.S

/-- `value ^ zero` as the binary computes it (RBP, R14 across `inv`). -/
def b1 : List (Nat × Sym) := [(28, .bin .xor .W64 (.load 1 24 8) (.var 3)), (29, .bin .xor .W64 (.load 1 32 8)
    (.var 2))]

theorem okE1 : callOkO b1 112 [(.rax, 20), (.rdx, 21)] [] cE c1 wE.S0 [(0, 0, 8)] = true := by decide +kernel
theorem ok12 : callOkO [] 112 [(.rax, 22), (.rdx, 23)] [] c1 c2 w1.S0 [(0, 0, 8)] = true := by decide +kernel

/-- The join's values: `c1`'s numerator, the stack argument, `c1`'s high numerator (the `Some` path). -/
def bS : List (Nat × Sym) := [(30, .bin .xor .W64 (.load 3 8 8) (.var 3)), (31, .load 2 0 8),
  (32, .bin .xor .W64 (.load 3 16 8) (.var 2))]
/-- The same from `mul`'s result. -/
def bN : List (Nat × Sym) := [(30, .var 22), (31, .load 2 0 8), (32, .var 23)]

theorem okE3 : nextOkHD bS cE c3 wE.S1 = true := by decide +kernel
theorem ok34 : callOkO [] 112 [] [] c3 c4 w3.S0 [(0, 0, 8)] = true := by decide +kernel
theorem ok45 : callOkO [] 112 [(.rax, 24), (.rdx, 25)] [] c4 c5 w4.S0 [(0, 0, 8)] = true := by
  decide +kernel
theorem ok56 : callOkO [] 112 [(.rax, 26), (.rdx, 27)] [] c5 c6 w5.S0 [(0, 0, 8)] = true := by decide +kernel
theorem ok67 : nextOkHD [(33, .load 1 16 8)] c6 c7 w6.S0 = true := by decide +kernel
theorem ok23 : nextOkHD bN c2 c3 w2.S0 = true := by decide +kernel
theorem ok68 : callOkO [(34, .load 1 16 8)] 112 [] [(1, 0, 41), (1, 8, 42)] c6 c8 w6.S1 [(0, 0, 8), (1, 0, 24)] =
    true := by decide +kernel

theorem ok79 : nextOkHD ((36, .load 1 8 8) :: (37, .load 1 0 8) :: Skel.idσ [33]) c7 c9 w7.S0 = true := by
  decide +kernel
theorem ok89 : nextOkHD [(33, .var 34), (36, .var 42), (37, .var 41)] c8 c9 w8.S0 = true := by decide +kernel
theorem okC : carveOk c10 c11 38 16 0 elX = true := by decide +kernel
theorem retOk11 : retOkW 112 c11 w11.S0 (.var 16) [1] = true := by decide +kernel

end

end X86.Auto.Rnd
