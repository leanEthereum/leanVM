module

public import X86.Auto.Jump
public import X86.Code.F.Hint_ff2c07b7

/-!
# `Reader::hint`'s dispatch by `Jump.lean` (a demo)

`hint` (`Hint_ff2c07b7`) dispatches on the record's word `w[1]` (RDX + 4) through a 16-entry table after a bound
check. One decision (`allOk`) walks the 17 cases (the 16 tags and one past the table, `cE 16`): twelve tags end in
`ret` leaves that write only the result (`retOkW`), tags 4, 6, 7 and 15 reach `Reader::fill` or `Reader::string`
(their walks' call returns set by `caseEntry`), and past the table the walk's stuck jump is refuted by the bound
check (`asm`). A proof of `hint` takes the state at case `t`'s entry, `At2H.jumpCase`, and continues the leaves:
the returns by `leafRetOrNo`, the four calls by X86/Auto's call rules.
-/

namespace X86.Auto.JumpHintDemo

open X86 X86.Sym X86.Cfg X86.Code.F.Hint_ff2c07b7

@[expose] public section

def jtL : Label := ".LJTI.Hint_ff2c07b7.0"

/-- The table's targets, in order. -/
def tgts : List Label := [".LHint_ff2c07b7_12", ".LHint_ff2c07b7_13", ".LHint_ff2c07b7_2", ".LHint_ff2c07b7_2",
  ".LHint_ff2c07b7_18", ".LHint_ff2c07b7_2", ".LHint_ff2c07b7_16", ".LHint_ff2c07b7_25", ".LHint_ff2c07b7_7",
  ".LHint_ff2c07b7_3", ".LHint_ff2c07b7_3", ".LHint_ff2c07b7_9", ".LHint_ff2c07b7_27", ".LHint_ff2c07b7_6",
  ".LHint_ff2c07b7_2", ".LHint_ff2c07b7_14"]

def jtOf (t : Nat) : List (Nat × Nat) := jumpTo code jumps (indJmpAt code) tgts t

/-- Case `t`'s entry: the frame, the result (RDI, region 1), the reader (RSI, 2), the record (RDX, 3), the table
(4); the tag known when below 16. -/
def cE (t : Nat) : Cut2H :=
  caseEntry code (jtOf t) [] 112 [(5, 40), (4, 24), (3, 48)] [(jtL, 128)]
    (tableWords 4 tgts ++ if t < 16 then [⟨3, 4, 4, .lit t⟩] else [])

/-- Past the table: the bound check's `ja`. -/
def asm (t : Nat) : List (SBool × Bool) := if t < 16 then [] else [(gtLit .W64 (.load 3 4 4) 15, true)]

def callTo (l : Label) (lf : Leaf) : Bool := match lf.stop with
  | .call l' _ => l' == l
  | _ => false

/-- A return writing only the result, a call of `Reader::fill` or `Reader::string`, or refuted. -/
def leafOk (t : Nat) (lf : Leaf) : Bool :=
  retOrNo 112 (cE t) [1] (asm t) (fun _ => true) lf ||
    callTo "_RNvMs_NtCsbGroKH0PH6o_3isa5bytesNtB4_6Reader4fill" lf ||
    callTo "_RNvMs_NtCsbGroKH0PH6o_3isa5bytesNtB4_6Reader6string" lf

/-- **The 17 cases' walks, decided at once.** -/
theorem allOk : jumpAll code [] (List.range 17) jtOf cE leafOk = true := by decide +kernel

end

end X86.Auto.JumpHintDemo
