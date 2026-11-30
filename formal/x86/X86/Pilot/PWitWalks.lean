module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Execute_put_witness_80a08d3f
public meta import X86.Code.F.Execute_put_witness_80a08d3f
public meta import X86.Sym

/-!
# `cpu::execute::put_witness`: the walks

Written by `scripts/walkgen.py Execute_put_witness --cuts 42,80`. Walk `wI` starts at directive `I`; the cuts are
the search's two loop heads (22, 27), the match (42), the `put` loop's head (65) and the misfit path (80), which the
precondition excludes (its walks are left out). Region 0 is the stack: 136 bytes up to the return address's end
(`put`'s return slot at 0, the pushes at 80..128), RSP at its offset in each walk.
-/

namespace X86.Pilot.PWitWalks

open X86.Sym X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rsi`. -/
def S0 : SState := (init [136, 40] [(.rsp, .ptr 0 128)]).withAlias (.reg .rsi) 1 0
/-- Walk `w22` from directive 22, `.LExecute_put_witness_80a08d3f_6:`; regions 1 at `.reg .rcx`. -/
def S22 : SState := (init [136, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0
/-- Walk `w27` from directive 27, `.LExecute_put_witness_80a08d3f_8:`; regions 1 at `.bin .add .W64 (.reg .rdx) (.reg
.rsi)`, 2 at `.bin .add .W64 (.reg .r15) (.reg .rsi)`. -/
def S27 : SState := ((init [136, 1, 1] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rdx) (.reg .rsi)) 1
    0).withAlias (.bin .add .W64 (.reg .r15) (.reg .rsi)) 2 0
/-- Walk `w42` from directive 42, `.LExecute_put_witness_80a08d3f_19:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64
(.load 1 8 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))`, 3 at `.bin .add .W64 (.reg .r8) (.bin .shl .W64 (.bin
.add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 4))`, 4 at `.bin .add .W64 (.load 3 32 8)
(.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 2))) (.lit 3))`. -/
def S42 : SState := ((((init [136, 24, 8, 48, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add
    .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 2 0).withAlias (.bin .add .W64 (.reg .r8) (.bin .shl
    .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 4))) 3 0).withAlias (.bin .add .W64
    (.load 3 32 8) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 2))) (.lit 3))) 4
    0
/-- Walk `w65` from directive 65, `.LExecute_put_witness_80a08d3f_23:`; regions 1 at `.reg .rcx`. -/
def S65 : SState := (init [136, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0
/-- Walk `w74` from directive 74, `addq $-16, %r14`. -/
def S74 : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w0 := run code jumps [22, 27, 42, 65, 80] 0 S0
sym_walk w22 := run code jumps [22, 27, 42, 65, 80] 22 S22
sym_walk w27 := run code jumps [22, 27, 42, 65, 80] 27 S27
/-- Walk `w27e` from directive 27 with no alias: the comparison's end (`j` = the name's length), where no byte is
read. -/
def S27e : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w27e := run code jumps [22, 27, 42, 65, 80] 27 S27e
sym_walk w42 := run code jumps [22, 27, 42, 65, 80] 42 S42
sym_walk w65 := run code jumps [22, 27, 42, 65, 80] 65 S65
/-- Walk `w65e` from directive 65 with no alias: the loop's end, where no value is read. -/
def S65e : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w65e := run code jumps [22, 27, 42, 65, 80] 65 S65e
sym_walk w74 := run code jumps [22, 27, 42, 65, 80] 74 S74
theorem w27e_ok : (keeps w27e.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w27e.S0.reg .rsp == some (.ptr 0 8) && w27e.S0.mem == []) = true := by
  decide +kernel

/-- The pops of every return. -/
def pops : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

end

end X86.Pilot.PWitWalks
