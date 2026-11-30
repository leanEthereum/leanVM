module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Sym.Div
public import X86.Code.F.New_call_f142c997
public meta import X86.Code.F.New_call_f142c997
public meta import X86.Sym

/-!
# The stage walks of `New_call_10` outside a row

From `scripts/walkgen.py New_call_10 --cuts 86,116,393,404,414,440,464`: the stage head to the rows loop (`w86`),
the rows' end to the column loop (`w404`), the column head to the division (`w414`), after it (`w428`), the column's
rows loop (`w440`). Region 0 is the frame `G`, RSP at offset 8.
-/

namespace X86.Pilot.NC10StageWalks

open X86.Sym X86.Code.F.New_call_f142c997

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w86` from directive 86, `.LNew_call_f142c997_7:`; regions 1 at `.load 0 24 8`, 2 at `.reg .r13`. -/
def S86 : SState := ((init [392, 16, 8] [(.rsp, .ptr 0 8)]).withAlias (.load 0 24 8) 1 0).withAlias (.reg .r13) 2 0
/-- Walk `w404` from directive 404, `.LNew_call_f142c997_18:`. -/
def S404 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w414` from directive 414, `.LNew_call_f142c997_20:`; regions 1 at `.reg .r8`, 2 at `.reg .r13`. -/
def S414 : SState := ((init [392, 16, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r8) 1 0).withAlias (.reg .r13) 2 0
/-- Walk `w428` from directive 428, `cmpq $1, %rdx`. -/
def S428 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w440` from directive 440, `.LNew_call_f142c997_26:`; regions 1 at `.reg .rbx`, 2 at `.bin .add .W64 (.reg
.r10) (.bin .mul .W64 (.reg .r14) (.lit 8))`. -/
def S440 : SState := ((init [392, 8, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0).withAlias (.bin .add .W64 (.reg
    .r10) (.bin .mul .W64 (.reg .r14) (.lit 8))) 2 0

sym_walk w86 := run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 86 S86
/-- The chunk count `w428` computes from the quotient and the remainder. -/
def qS : Sym := .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))

end

end X86.Pilot.NC10StageWalks
