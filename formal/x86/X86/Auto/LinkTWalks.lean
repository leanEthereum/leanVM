module

public import X86.Auto.LinkTCuts
public import X86.Auto.Outer
public import X86.Auto.Leaf
public meta import X86.Auto.LinkTCuts
public meta import X86.Sym

namespace X86.Auto.LinkT

open X86 X86.Sym X86.Cfg X86.Code.F.Link_365d34c1

@[expose] public section

def stops : List Nat := stopsOf code jumps extra

auto_walk wE := run code jumps stops 0 cE.toCut2.S
auto_walk wH0 := run code jumps stops cH0.i cH0.toCut2.S
auto_walk wC0 := run code jumps stops cC0.i cC0.toCut2.S
auto_walk wD0 := run code jumps stops cD0.i cD0.toCut2.S
auto_walk wG0 := run code jumps stops cG0.i cG0.toCut2.S
auto_walk wR0 := run code jumps stops cR0.i cR0.toCut2.S
auto_walk wQ0 := run code jumps stops cQ0.i cQ0.toCut2.S
auto_walk wT0 := run code jumps stops cT0.i cT0.toCut2.S
auto_walk wRe0 := run code jumps stops cRe0.i cRe0.toCut2.S
auto_walk wV0 := run code jumps stops cV0.i cV0.toCut2.S
auto_walk wX0 := run code jumps stops cX0.i cX0.toCut2.S
auto_walk wZ0 := run code jumps stops cZ0.i cZ0.toCut2.S
auto_walk wK0 := run code jumps stops cK0.i cK0.toCut2.S
auto_walk wDb0 := run code jumps stops cDb0.i cDb0.toCut2.S
auto_walk wH1 := run code jumps stops cH1.i cH1.toCut2.S
auto_walk wC1 := run code jumps stops cC1.i cC1.toCut2.S
auto_walk wD1 := run code jumps stops cD1.i cD1.toCut2.S
auto_walk wG1 := run code jumps stops cG1.i cG1.toCut2.S
auto_walk wR1 := run code jumps stops cR1.i cR1.toCut2.S
auto_walk wQ1 := run code jumps stops cQ1.i cQ1.toCut2.S
auto_walk wT1 := run code jumps stops cT1.i cT1.toCut2.S
auto_walk wRe1 := run code jumps stops cRe1.i cRe1.toCut2.S
auto_walk wV1 := run code jumps stops cV1.i cV1.toCut2.S
auto_walk wX1 := run code jumps stops cX1.i cX1.toCut2.S
auto_walk wZ1 := run code jumps stops cZ1.i cZ1.toCut2.S
auto_walk wK1 := run code jumps stops cK1.i cK1.toCut2.S
auto_walk wDb1 := run code jumps stops cDb1.i cDb1.toCut2.S


theorem headOk0 : nextOkH named cE cH0 wE.S0 = true := by decide +kernel
theorem atOk0 : callOkO [] 96 [(.rax, 21)] [] cH0 cA0 wH0.S0 [(0, 0, 8), (1, 0, 144)] = true := by decide +kernel
theorem cellOk0 : carveOk cO0 cC0 22 24 0 (.var 21) = true := by decide +kernel
theorem joinOk0a : nextOkH [] cC0 cJ0 wC0.S0 = true := by decide +kernel
theorem joinOk0b : nextOkH [] cC0 cJ0 wC0.S1 = true := by decide +kernel
theorem goiOk0 : callOkO [(24, .load 1 72 4)] 96 [(.rax, 23)] [] cD0 cG0 wD0.S0 [(0, 0, 8), (1, 0, 144)] =
  true := by decide +kernel
theorem gtOk0 : nextOkH [] cG0 cT0 wG0.S0 = true := by decide +kernel
theorem gsOk0 : nextOkH [] cG0 cS0 wG0.S1 = true := by decide +kernel
theorem grOk0 : callOkO [(25, .load 1 72 8)] 96 [] [] cG0 cR0 wG0.S2 [(0, 0, 8), (1, 0, 144)] = true :=
  by decide +kernel
theorem rsOk0 : nextOkH [] cR0 cS0 wR0.S0 = true := by decide +kernel
theorem chOk0 : carveOk cP0 cQ0 26 8 0 (chS 0) = true := by decide +kernel
theorem qfOk0 : nextOkH [] cQ0 cF0 wQ0.S0 = true := by decide +kernel
theorem teOk0 : nextOkH [] cT0 cE0 wT0.S0 = true := by decide +kernel
theorem trOk0 : callOkO [(27, .load 1 96 8)] 96 [] [] cT0 cRe0 wT0.S1 [(0, 0, 8), (1, 0, 144)] = true :=
  by decide +kernel
theorem reOk0 : nextOkH [] cRe0 cE0 wRe0.S0 = true := by decide +kernel
theorem edOk0 : carveOk cU0 cV0 28 8 0 (edS 0) = true := by decide +kernel
theorem viOk0 : nextOkH [] cV0 cI0 wV0.S1 = true := by decide +kernel
theorem ciOk0 : carveOk cW0 cX0 29 8 1 (ciS 0) = true := by decide +kernel
theorem xmOk0 : nextOkH [] cX0 cM0 wX0.S0 = true := by decide +kernel
theorem xlOk0 : nextOkH [] cX0 cL0 wX0.S1 = true := by decide +kernel
theorem lsOk0 : carveOk cY0 cZ0 31 8 2 (lsS 0) = true := by decide +kernel
theorem znOk0 : nextOkH [] cZ0 cN0 wZ0.S0 = true := by decide +kernel
theorem tlOk0 : carveOk cM0 cK0 35 8 1 (ciS 0) = true := by decide +kernel
theorem kbOk0 : nextOkH [] cK0 cB0 wK0.S0 = true := by decide +kernel
theorem headOk1 : nextOkH [] cDb0 cH1 wDb0.S0 = true := by decide +kernel
theorem atOk1 : callOkO [] 96 [(.rax, 41)] [] cH1 cA1 wH1.S0 [(0, 0, 8), (1, 0, 144)] = true := by decide +kernel
theorem cellOk1 : carveOk cO1 cC1 42 24 0 (.var 41) = true := by decide +kernel
theorem joinOk1a : nextOkH [] cC1 cJ1 wC1.S0 = true := by decide +kernel
theorem joinOk1b : nextOkH [] cC1 cJ1 wC1.S1 = true := by decide +kernel
theorem goiOk1 : callOkO [(44, .load 1 72 4)] 96 [(.rax, 43)] [] cD1 cG1 wD1.S0 [(0, 0, 8), (1, 0, 144)] =
  true := by decide +kernel
theorem gtOk1 : nextOkH [] cG1 cT1 wG1.S0 = true := by decide +kernel
theorem gsOk1 : nextOkH [] cG1 cS1 wG1.S1 = true := by decide +kernel
theorem grOk1 : callOkO [(45, .load 1 72 8)] 96 [] [] cG1 cR1 wG1.S2 [(0, 0, 8), (1, 0, 144)] = true :=
  by decide +kernel
theorem rsOk1 : nextOkH [] cR1 cS1 wR1.S0 = true := by decide +kernel
theorem chOk1 : carveOk cP1 cQ1 46 8 0 (chS 1) = true := by decide +kernel
theorem qfOk1 : nextOkH [] cQ1 cF1 wQ1.S0 = true := by decide +kernel
theorem teOk1 : nextOkH [] cT1 cE1 wT1.S0 = true := by decide +kernel
theorem trOk1 : callOkO [(47, .load 1 96 8)] 96 [] [] cT1 cRe1 wT1.S1 [(0, 0, 8), (1, 0, 144)] = true :=
  by decide +kernel
theorem reOk1 : nextOkH [] cRe1 cE1 wRe1.S0 = true := by decide +kernel
theorem edOk1 : carveOk cU1 cV1 48 8 0 (edS 1) = true := by decide +kernel
theorem viOk1 : nextOkH [] cV1 cI1 wV1.S1 = true := by decide +kernel
theorem ciOk1 : carveOk cW1 cX1 49 8 1 (ciS 1) = true := by decide +kernel
theorem xmOk1 : nextOkH [] cX1 cM1 wX1.S0 = true := by decide +kernel
theorem xlOk1 : nextOkH [] cX1 cL1 wX1.S1 = true := by decide +kernel
theorem lsOk1 : carveOk cY1 cZ1 51 8 2 (lsS 1) = true := by decide +kernel
theorem znOk1 : nextOkH [] cZ1 cN1 wZ1.S0 = true := by decide +kernel
theorem tlOk1 : carveOk cM1 cK1 55 8 1 (ciS 1) = true := by decide +kernel
theorem kbOk1 : nextOkH [] cK1 cB1 wK1.S0 = true := by decide +kernel

end

end X86.Auto.LinkT
