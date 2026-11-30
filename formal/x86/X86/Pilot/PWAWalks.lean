module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Execute_put_witness_80a08d3f
public meta import X86.Code.F.Execute_put_witness_80a08d3f
public meta import X86.Sym

/-!
# `cpu::execute::put_witness`: the walks

Written by `scripts/walkgen.py Execute_put_witness_80a08d3f --cuts 38,88`. Walk `wI` starts at directive `I`; the
cuts are the search's two loop heads (20, 25), the match (38), the `put` loop's head (60) and the misfit path (88),
which the precondition excludes (its walk is left out). Region 0 is the stack: 72 bytes up to the return address's
end (`put`'s return slot at 0, the pushes at 8..56), RSP at its offset in each walk. `w25e`, `w60e`: the loops' ends,
where no element is read.
-/

namespace X86.Pilot.PWAWalks

open X86.Sym X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rsi`. -/
def S0 : SState := (init [72, 40] [(.rsp, .ptr 0 64)]).withAlias (.reg .rsi) 1 0
/-- Walk `w20` from directive 20, `.LExecute_put_witness_80a08d3f_3:`; regions 1 at `.reg .r11`. -/
def S20 : SState := (init [72, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r11) 1 0
/-- Walk `w25` from directive 25, `.LExecute_put_witness_80a08d3f_5:`; regions 1 at `.bin .add .W64 (.reg .r15)
(.reg .r12)`, 2 at `.bin .add .W64 (.reg .rdx) (.reg .r12)`. -/
def S25 : SState := ((init [72, 1, 1] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r15) (.reg .r12)) 1
    0).withAlias (.bin .add .W64 (.reg .rdx) (.reg .r12)) 2 0
/-- Walk `w38` from directive 38, `.LExecute_put_witness_80a08d3f_10:`; regions 1 at `.reg .rsi`, 2 at `.bin .add
.W64 (.load 1 8 8) (.bin .mul .W64 (.reg .r8) (.lit 8))`, 3 at `.bin .add .W64 (.reg .rdi) (.bin .shl .W64
(.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit 4))`, 4 at `.bin .add .W64 (.load 3 32
8) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 2))) (.lit 3))`. -/
def S38 : SState := ((((init [72, 24, 8, 48, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rsi) 1 0).withAlias (.bin .add
    .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .r8) (.lit 8))) 2 0).withAlias (.bin .add .W64 (.reg .rdi) (.bin .shl
    .W64 (.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit 4))) 3 0).withAlias (.bin .add .W64
    (.load 3 32 8) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 2))) (.lit 3))) 4
    0
/-- Walk `w60` from directive 60, `.LExecute_put_witness_80a08d3f_14:`; regions 1 at `.reg .rcx`. -/
def S60 : SState := (init [72, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0
/-- Walk `w69` from directive 69, `addq $-16, %r12`. -/
def S69 : SState := init [72] [(.rsp, .ptr 0 8)]
/-- Walk `w25e` from directive 25 with no alias: the comparison's end (`j` = the name's length), where no byte is
read. -/
def S25e : SState := init [72] [(.rsp, .ptr 0 8)]
/-- Walk `w60e` from directive 60 with no alias: the loop's end, where no value is read. -/
def S60e : SState := init [72] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [20, 25, 38, 60, 88] 0 S0
sym_walk w20 := run code jumps [20, 25, 38, 60, 88] 20 S20
sym_walk w25 := run code jumps [20, 25, 38, 60, 88] 25 S25
sym_walk w38 := run code jumps [20, 25, 38, 60, 88] 38 S38
sym_walk w60 := run code jumps [20, 25, 38, 60, 88] 60 S60
sym_walk w69 := run code jumps [20, 25, 38, 60, 88] 69 S69
sym_walk w25e := run code jumps [20, 25, 38, 60, 88] 25 S25e
sym_walk w60e := run code jumps [20, 25, 38, 60, 88] 60 S60e

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rax == some (.lit 0) && w0.S0.reg .rsp == some (.ptr 0 8) && loadSym w0.S0.mem 0 8 8 == .reg .rax &&
    loadSym w0.S0.mem 0 16 8 == .reg .rbx && loadSym w0.S0.mem 0 24 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 32 8 == .reg .r13 && loadSym w0.S0.mem 0 40 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 48 8 == .reg .r15 && loadSym w0.S0.mem 0 56 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 8, 64)] && w0.S0.regions == [72, 40] &&
    keeps w0.S1 [.rcx, .rdx, .rsi, .rbp, .r9, .r12, .r13, .r15] && w0.S1.reg .rax == some (.lit 0) &&
    w0.S1.reg .rbx == some (.un .trunc .W32 (.reg .r8)) && w0.S1.reg .rdi == some (.load 1 24 8) &&
    w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .r8 == some (.lit 0) &&
w0.S1.reg .r10 == some (.bin .add .W64 (.load 1 24 8) (.bin .shl .W64 (.bin .add .W64 (.load 1 32 8) (.bin .mul .W64
      (.load 1 32 8) (.lit 2))) (.lit 4))) && w0.S1.reg .r11 == some (.load 1 24 8) &&
    w0.S1.reg .r14 == some (.reg .rdi) && loadSym w0.S1.mem 0 8 8 == .reg .rax &&
    loadSym w0.S1.mem 0 16 8 == .reg .rbx && loadSym w0.S1.mem 0 24 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 32 8 == .reg .r13 && loadSym w0.S1.mem 0 40 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 48 8 == .reg .r15 && loadSym w0.S1.mem 0 56 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 8, 64)] && w0.S1.regions == [72, 40]) = true := by
  decide +kernel

theorem w20_ok : (csOk w20.S0 && keeps w20.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10] &&
    w20.S0.reg .rsp == some (.ptr 0 8) && w20.S0.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) &&
    w20.S0.reg .r11 == some (.bin .add .W64 (.lit 48) (.reg .r11)) && w20.S0.mem == [] &&
    w20.S0.regions == [72, 24] &&
    keeps w20.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w20.S1.reg .rsp == some (.ptr 0 8) && w20.S1.reg .r12 == some (.lit 0) &&
    w20.S1.reg .r15 == some (.load 1 8 8) && w20.S1.mem == [] && w20.S1.regions == [72, 24]) = true := by
  decide +kernel

theorem w25_ok : (csOk w25.S0 && keeps w25.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w25.S0.reg .rsp == some (.ptr 0 8) && w25.S0.mem == [] && w25.S0.regions == [72, 1, 1] &&
    keeps w25.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w25.S1.reg .rbp == some (.bin .merge .W8 (.reg .rbp) (.un .trunc .W8 (.load 1 0 1))) &&
    w25.S1.reg .rsp == some (.ptr 0 8) && w25.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w25.S1.mem == [] && w25.S1.regions == [72, 1, 1] &&
    keeps w25.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r13, .r14, .r15] &&
    w25.S2.reg .rbp == some (.bin .merge .W8 (.reg .rbp) (.un .trunc .W8 (.load 1 0 1))) &&
    w25.S2.reg .rsp == some (.ptr 0 8) && w25.S2.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) &&
    w25.S2.reg .r11 == some (.bin .add .W64 (.lit 48) (.reg .r11)) &&
    w25.S2.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w25.S2.mem == [] &&
    w25.S2.regions == [72, 1, 1]) = true := by
  decide +kernel

theorem w38_ok : (csOk w38.S0 && keeps w38.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w38.S0.reg .rsp == some (.ptr 0 8) && w38.S0.mem == [] && w38.S0.regions == [72, 24, 8, 48, 24] &&
    keeps w38.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r13, .r14, .r15] &&
    w38.S1.reg .rax == some (.lit 1) && w38.S1.reg .rsp == some (.ptr 0 8) &&
    w38.S1.reg .r10 == some (.load 1 8 8) && w38.S1.reg .r11 == some (.load 2 0 8) &&
w38.S1.reg .r12 == some (.bin .shl .W64 (.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit 4)) &&
    w38.S1.mem == [] && w38.S1.regions == [72, 24, 8, 48, 24] &&
    keeps w38.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r13, .r14] && w38.S2.reg .rax == some (.lit 1) &&
    w38.S2.reg .rdi == some (.un .trunc .W32 (.reg .r9)) && w38.S2.reg .rsp == some (.ptr 0 8) &&
    w38.S2.reg .r10 == some (.load 1 8 8) && w38.S2.reg .r11 == some (.load 2 0 8) &&
w38.S2.reg .r12 == some (.bin .shl .W64 (.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit 4)) &&
w38.S2.reg .r15 == some (.bin .add .W64 (.load 3 32 8) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64
      (.load 2 0 8) (.lit 2))) (.lit 3))) && w38.S2.mem == [] && w38.S2.regions == [72, 24, 8, 48, 24] &&
    keeps w38.S3 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r13, .r14] && w38.S3.reg .rax == some (.lit 1) &&
    w38.S3.reg .rcx == some (.load 4 8 8) && w38.S3.reg .rdi == some (.un .trunc .W32 (.reg .r9)) &&
    w38.S3.reg .rsp == some (.ptr 0 8) && w38.S3.reg .r10 == some (.load 1 8 8) &&
    w38.S3.reg .r11 == some (.bin .add .W64 (.load 2 0 8) (.lit 1)) &&
    w38.S3.reg .r12 == some (.bin .shl .W64 (.load 4 16 8) (.lit 4)) && w38.S3.reg .r15 == some (.lit 0) &&
    loadSym w38.S3.mem 2 0 8 == .bin .add .W64 (.load 2 0 8) (.lit 1) && writesWithin w38.S3 [(2, 0, 8)] &&
    w38.S3.regions == [72, 24, 8, 48, 24]) = true := by
  decide +kernel

theorem w60_ok : (keeps w60.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w60.S0.reg .rax == some (.reg .r15) && w60.S0.reg .rbx == some (.load 0 16 8) &&
    w60.S0.reg .rbp == some (.load 0 56 8) && w60.S0.reg .rsp == some (.ptr 0 72) &&
    w60.S0.reg .r12 == some (.load 0 24 8) && w60.S0.reg .r13 == some (.load 0 32 8) &&
    w60.S0.reg .r14 == some (.load 0 40 8) && w60.S0.reg .r15 == some (.load 0 48 8) && w60.S0.mem == [] &&
    w60.S0.regions == [72, 16] && keeps w60.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w60.S1.reg .rcx == some (.load 1 8 8) && w60.S1.reg .rdx == some (.load 1 0 8) &&
    w60.S1.reg .rsi == some (.un .trunc .W32 (.reg .rbx)) && w60.S1.reg .rdi == some (.reg .r14) &&
    w60.S1.reg .rsp == some (.ptr 0 0) && w60.S1.reg .r13 == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    loadSym w60.S1.mem 0 0 8 == .retAddr && writesWithin w60.S1 [(0, 0, 8)] &&
    w60.S1.regions == [72, 16]) = true := by
  decide +kernel

theorem w69_ok : (keeps w69.S0 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w69.S0.reg .rbx == some (.bin .add .W32 (.reg .rbx) (.lit 1)) && w69.S0.reg .rcx == some (.reg .r13) &&
    w69.S0.reg .rsp == some (.ptr 0 8) &&
    w69.S0.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r12)) && w69.S0.mem == [] &&
    w69.S0.regions == [72] && keeps w69.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w69.S1.reg .rbx == some (.load 0 16 8) && w69.S1.reg .rcx == some (.reg .r13) &&
    w69.S1.reg .rbp == some (.load 0 56 8) && w69.S1.reg .rsp == some (.ptr 0 72) &&
    w69.S1.reg .r12 == some (.load 0 24 8) && w69.S1.reg .r13 == some (.load 0 32 8) &&
    w69.S1.reg .r14 == some (.load 0 40 8) && w69.S1.reg .r15 == some (.load 0 48 8) && w69.S1.mem == [] &&
    w69.S1.regions == [72]) = true := by
  decide +kernel

theorem w25e_ok : (keeps w25e.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w25e.S0.reg .rsp == some (.ptr 0 8) && w25e.S0.mem == []) = true := by
  decide +kernel

theorem w60e_ok : (keeps w60e.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w60e.S0.reg .rax == some (.reg .r15) && w60e.S0.reg .rsp == some (.ptr 0 72) && w60e.S0.mem == []) = true := by
  decide +kernel

/-- The pops of every return. -/
def pops : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

theorem rets_ok : (popsOk w60.S0 0 pops && popsOk w69.S1 0 pops && popsOk w60e.S0 0 pops) = true := by
  decide +kernel

end

end X86.Pilot.PWAWalks
