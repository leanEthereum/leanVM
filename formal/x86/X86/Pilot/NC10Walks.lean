module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Code.F.New_call_f142c997
public meta import X86.Code.F.New_call_f142c997
public meta import X86.Sym

/-!
# The outer walks of `New_call_10` (`FillCtx::fill`'s pool task)

From `scripts/walkgen.py New_call_10 --cuts 86,464`, the walks outside the stage loop: the entry (`w0`), the task
head to `vec!` (`w39`), after it to the stage head or the tail (`w56`), the tail to `free`, the next task or the
return (`w464`), after `free` (`w469`). Region 0 is the stack: 392 bytes up to the return address's end.
-/

namespace X86.Pilot.NC10Walks

open X86.Sym X86.Code.F.New_call_f142c997

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := (init [392, 96] [(.rsp, .ptr 0 384)]).withAlias (.reg .rdi) 1 0
/-- Walk `w39` from directive 39, `.LNew_call_f142c997_2:`; regions 1 at `.reg .r13`. -/
def S39 : SState := (init [392, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0
/-- Walk `w56` from directive 56, `movq 16(%rbx), %rbp`; regions 1 at `.reg .rbx`, 2 at `.load 1 8 8`. -/
def S56 : SState := ((init [392, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0).withAlias (.load 1 8 8) 2 0
/-- Walk `w464` from directive 464, `.LNew_call_f142c997_76:`. -/
def S464 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w469` from directive 469, `.LNew_call_f142c997_78:`. -/
def S469 : SState := init [392] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 0 S0
sym_walk w39 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 39 S39
sym_walk w56 := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 56 S56
end

end X86.Pilot.NC10Walks
