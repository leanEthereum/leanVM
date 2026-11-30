module

public import X86.Auto.MlFCuts
public import X86.Auto.MlFRules
public meta import X86.Auto.MlFCuts
public meta import X86.Auto.MlFRules
public meta import X86.Sym

/-!
# `multilinear::fold`: every edge decided

One check per cut over all the leaves of its walk (`walkOk`), by their kind of stop: traps and the infeasible paths
(`width` zero or past `2 ^ 63`, the reserve call, a null block) are left to the proof (`true` here); every other leaf
is the edge into the next cut, decided. The two `DIV`s: from `c42`, the walk after `divq` (`w43`) into the join
`c48`; from `c47`, `divl`'s state at the join.
-/

namespace X86.Auto.MlF

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_fold_85cb3a14

@[expose] public section

/-- Back from `mul`: the low element's words. -/
def bornC : List (Nat × Sym) := [(35, .load 2 0 8), (36, .load 2 8 8)]
/-- The pairs' head's values at the join: `len = 0`, the low row the table, the rows left `n - n % 2 width`. -/
def init65 : List (Nat × Sym) := [(26, .lit 0), (27, .var 18), (28, .bin .sub .W64 (.var 19) (.var 25))]
/-- The pairs' back edge: `len + width`, the next pair's low row, two rows fewer. -/
def step65 : List (Nat × Sym) := [(26, .bin .add .W64 (.var 26) (.var 20)),
  (27, .bin .add .W64 (.var 27) (.bin .mul .W64 (.var 20) (.lit 32))),
  (28, .bin .sub .W64 (.var 28) (.bin .mul .W64 (.var 20) (.lit 2)))]

/-- The state after each `DIV`. -/
def S43 : SState := (divState .W64 .r15 c42.toCut2.S).getD c42.toCut2.S
def S48 : SState := (divState .W32 .r15 c47.toCut2.S).getD c47.toCut2.S

theorem div42 : divState .W64 .r15 c42.toCut2.S = some S43 := by decide +kernel
theorem div47 : divState .W32 .r15 c47.toCut2.S = some S48 := by decide +kernel

auto_walk w43 := run code jumps [48] 43 S43

def tLeaf (lf : Leaf) : Bool := match lf.stop with
  | .call _ _ => callOk2H named [(.rax, 24)] [] cT cA (relinE named cT.toCut cA.toCut lf.S) (limOf lf.S) []
  | .at 42 => addOkH [(24, .lit 8)] cT c42 lf.S
  | .at 47 => addOkH [(24, .lit 8)] cT c47 lf.S
  | .stuck _ => true
  | _ => false
def aLeaf (lf : Leaf) : Bool := match lf.stop with
  | .at 42 => nextOkH [] cA c42 lf.S
  | .at 47 => nextOkH [] cA c47 lf.S
  | .stuck _ => true
  | _ => false
def jLeaf (lf : Leaf) : Bool := match lf.stop with
  | .at 65 => nextOkH init65 c48 c65 lf.S
  | .ret a => retOkW 176 c48 lf.S a [1]
  | .stuck _ => true
  | .at 135 => true
  | _ => false
def pLeaf (lf : Leaf) : Bool := match lf.stop with
  | .at 72 => nextOkH [] c65 c72 lf.S
  | .call _ _ => true
  | _ => false
def qLeaf (lf : Leaf) : Bool := match lf.stop with
  | .at 85 => nextOkH [(29, .lit 0)] c72 c85 lf.S
  | _ => false
def hLeaf (lf : Leaf) : Bool := match lf.stop with
  | .call _ _ => callOkP bornC [(.rax, 32), (.rdx, 33)] cH cC lf.S
  | _ => false
def oLeaf (lf : Leaf) : Bool := match lf.stop with
  | .at 85 => nextOkH [(29, .bin .add .W64 (.var 29) (.lit 1))] cO c85 lf.S
  | .at 65 => nextOkH step65 cO c65 lf.S
  | .ret a => retOkW 176 cO lf.S a [1]
  | _ => false

theorem tOk : walkOk code jumps sk.stops cT tLeaf = true := by decide +kernel
theorem aOk : walkOk code jumps sk.stops cA aLeaf = true := by decide +kernel
theorem j43 : w43.lv.all (fun lf => lf.stop == .at 48 && nextOkH [] c42 c48 lf.S) = true := by decide +kernel
theorem j48 : nextOkH [] c47 c48 S48 = true := by decide +kernel
theorem jOk : walkOk code jumps sk2.stops c48 jLeaf = true := by decide +kernel
theorem pOk : walkOk code jumps sk2.stops c65 pLeaf = true := by decide +kernel
theorem qOk : walkOk code jumps sk2.stops c72 qLeaf = true := by decide +kernel
theorem cvOk : carveOk2 c85 cH 30 31 16 0 loX hiX = true := by decide +kernel
theorem hOk : walkOk code jumps sk2.stops cH hLeaf = true := by decide +kernel
theorem cvOOk : carveOk cC cO 34 16 1 outX = true := by decide +kernel
theorem oOk : walkOk code jumps sk2.stops cO oLeaf = true := by decide +kernel

end

end X86.Auto.MlF
