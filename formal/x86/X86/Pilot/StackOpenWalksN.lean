module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym
public import X86.Pilot.StackOpenWalksK
public meta import X86.Pilot.StackOpenWalksK

/-!
# `stack_open::open`: a new pattern (415 to 442)

`w415`: `malloc(8)`, R12 `c + 1`. `w419c` (the block at RAX, region 1): null (the panic), or its word `c`, R15 the
block, to 423. `w423`: room (427) or `grow_one(&frame 328)`. `w427` (pattern `L`'s header at frame 336's pointer plus
R13, region 1): the header `{1, R15, 1}`, `memcpy(header + 24, &frame 1264, 1024)`. `w438`: the count `R14 + 1` to
frame 344, RDI `c + 1`, R12 the patterns' pointer.
-/

namespace X86.Pilot.StackOpenWalksN

open X86.Sym X86.Code.F.Stack_open_open X86.Pilot.StackOpenWalksK

@[expose] public section

def S419 : SState := ((init [5456, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0
def S427 : SState := ((init [5456, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 368 8) (.reg .r13))) 1 24

sym_walk w415 := run code jumps [400, 407, 409, 415, 419, 427, 438, 442] 415 SF
sym_walk w427 := run code jumps [400, 407, 409, 415, 419, 427, 438, 442] 427 S427
sym_walk w438 := run code jumps [400, 407, 409, 415, 419, 427, 438, 442] 438 SF

theorem w415_ok : (keeps w415.S0 [.rbx, .rbp, .r13, .r14, .r15] && w415.S0.reg .rdi == some (.lit 8) &&
    w415.S0.reg .r12 == some (.reg .rdi) && w415.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w415.S0.mem 0 24 8 == .retAddr && writesWithin w415.S0 [(0, 24, 32)] &&
    w415.S0.regions == [5456]) = true := by
  decide +kernel

sym_walk w419c := run code jumps [400, 407, 409, 415, 419, 423, 427, 438, 442] 419 S419
sym_walk w423 := run code jumps [400, 407, 409, 415, 419, 423, 427, 438, 442] 423 SF

theorem w419c_ok : (keeps w419c.S1 [.rbx, .rbp, .r12, .r13, .r14] && w419c.S1.reg .r15 == some (.reg .rax) &&
    w419c.S1.reg .rsp == some (.ptr 0 32) && loadSym w419c.S1.mem 1 0 8 == .reg .rbx &&
    writesWithin w419c.S1 [(1, 0, 8)] && w419c.S1.regions == [5456, 8]) = true := by
  decide +kernel

theorem w423_ok : (keeps w423.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && w423.S0.reg .rsp == some (.ptr 0 32) && w423.S0.mem == [] &&
    keeps w423.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w423.S1.reg .rdi == some (.ptr 0 360) &&
    w423.S1.reg .rsp == some (.ptr 0 24) && loadSym w423.S1.mem 0 24 8 == .retAddr &&
    writesWithin w423.S1 [(0, 24, 32)] && w423.S1.regions == [5456]) = true := by
  decide +kernel

theorem w427_ok : (keeps w427.S0 [.rbp, .r12, .r13, .r14, .r15] && w427.S0.reg .rbx == some (.load 0 368 8) &&
    w427.S0.reg .rdx == some (.lit 1024) && w427.S0.reg .rsi == some (.ptr 0 1296) &&
    w427.S0.reg .rdi == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 368 8) (.reg .r13))) &&
    w427.S0.reg .rsp == some (.ptr 0 24) && loadSym w427.S0.mem 0 24 8 == .retAddr &&
    loadSym w427.S0.mem 1 0 8 == .lit 1 && loadSym w427.S0.mem 1 8 8 == .reg .r15 &&
    loadSym w427.S0.mem 1 16 8 == .lit 1 && writesWithin w427.S0 [(0, 24, 32), (1, 0, 24)] &&
    w427.S0.regions == [5456, 24]) = true := by
  decide +kernel

theorem w438_ok : (keeps w438.S0 [.rbx, .rbp, .r13, .r15] && w438.S0.reg .rdi == some (.reg .r12) &&
    w438.S0.reg .r12 == some (.reg .rbx) && w438.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w438.S0.reg .rsp == some (.ptr 0 32) && loadSym w438.S0.mem 0 376 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w438.S0 [(0, 376, 384)] && w438.S0.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksN
