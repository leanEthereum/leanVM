module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the outer walks

Region 0 is the stack: 3392 bytes up to the return address's end (`NewCall0Model.R`), RSP at offset 16 inside the
body. `w0`: the prologue, to the first head (42) or, with no index, the return. `wJ`: the store of `out[i]` (1628,
region 1 the slot), to the next head or the return.
-/

namespace X86.Pilot.NewCall0Walks

open X86.Sym X86.Code.F.New_call_8b9d0ddb

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The entry: region 1 the closure at RDI. -/
def S0 : SState := ((init [3392, 88] [(.rsp, .ptr 0 3384)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w0 := run code jumps [42] 0 S0

/-- The store: region 1 the slot at `out + 48 i`. -/
def SJ : SState := ((init [3392, 48] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.load 0 1152 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 1176 8) (.bin .mul .W64
    (.load 0 1176 8) (.lit 2))) (.lit 4))) 1 0

/-- The slot's address, as the binary computes it. -/
def oS : Sym := .bin .add .W64 (.load 0 1152 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 1176 8) (.bin .mul .W64
  (.load 0 1176 8) (.lit 2))) (.lit 4))

/-- The exit's pops, at their slots in region 0. -/
def pops : List (Reg64 × Nat) := [(.rbx, 3336), (.r12, 3344), (.r13, 3352), (.r14, 3360), (.r15, 3368), (.rbp, 3376)]

end

end X86.Pilot.NewCall0Walks
