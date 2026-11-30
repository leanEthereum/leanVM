module

public import X86.Auto.ETSCuts
public import X86.Auto.ETSRules
public import X86.Auto.Leaf
public meta import X86.Auto.ETSCuts
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: the walks and every edge, decided
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_eq_table_serial_5b3c2f89

@[expose] public section

auto_walk wE := run code jumps stops 0 cE.toCut2.S
auto_walk wZ := run code jumps stops cZ.i cZ.toCut2.S
auto_walk wR := run code jumps stops cR.i cR.toCut2.S
auto_walk wS := run code jumps stops cS.i cS.toCut2.S
auto_walk wH := run code jumps stops cH.i cH.toCut2.S
auto_walk wL := run code jumps stops cL.i cL.toCut2.S

/-- Every named value but `l` kept as it is (`keepσ`, as a literal list the kernel reduces). -/
def kσ (l : List Nat) : List (Nat × Sym) :=
  ((List.range 21).map (· + 18)).filterMap fun v => if l.contains v || v == 30 then none else some (v, .var v)

/-- The defining edges' ghosts: the head's born values, every other named value kept. -/
def σO : List (Nat × Sym) := [(25, .lit 0), (37, .bin .add .W64 (.lit 8) (.var 23)),
  (38, .bin .add .W64 (.var 19) (x16 (.var 20)))] ++ kσ [25]
def σI : List (Nat × Sym) := [(27, .load 2 0 8), (28, .load 2 8 8), (29, cT), (31, .lit 0)] ++ kσ [31]

theorem callocOk : callOk2H named [(.rax, 23)] [] cE cA (relinE named cE.toCut cA.toCut wE.S0) (limOf wE.S0) [] =
    true := by decide +kernel
theorem callocFc : frameCall cE.toCut (relinE named cE.toCut cA.toCut wE.S0) 96 = true := by decide +kernel
theorem e0Ok : carveOk cA cZ 24 16 1 (.var 23) = true := by decide +kernel
theorem zRet : retOkW 96 cZ wZ.S1 (.var 16) [1] = true := by decide +kernel
theorem zOk : nextOkH σO cZ cO wZ.S2 = true := by decide +kernel
theorem riOk : carveOk cO cR 26 16 0 riX = true := by decide +kernel
theorem innerOk : nextOkH σI cR cI wR.S4 = true := by decide +kernel
theorem etOk : carveOk cI cS 32 16 1 etX = true := by decide +kernel
theorem mulOk : callOkSV 96 0 [(.rax, 33), (.rdx, 34)] cS cK wS.S0 = true := by decide +kernel
theorem ehOk : carveOk cK cH 35 16 1 ehX = true := by decide +kernel
theorem xOk : nextOkH (kσ []) cH cX wH.S0 = true := by decide +kernel
theorem et2Ok : carveOk cX cL 36 16 1 etX = true := by decide +kernel
theorem backIOk : nextOkH (kσ [31]) cL cI wL.S0 = true := by decide +kernel
theorem lRet : retOkW 96 cL wL.S1 (.var 16) [1] = true := by decide +kernel
theorem backOOk : nextOkH (kσ [25]) cL cO wL.S2 = true := by decide +kernel

end

end X86.Auto.ETS
