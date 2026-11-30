module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym
public import X86.Pilot.StackOpenWalksK
public meta import X86.Pilot.StackOpenWalksK

/-!
# `stack_open::open`: the push on a matching pattern's claims (400 to 442)

Cuts 400, 407 (back from `grow_one`), 409 (the store), 415, 419, 427, 438, 442. `w400`: pattern `j`'s claims' header
at R15 (region 1); room (409) or `grow_one(R15)`. `w407`: back to 409. `w409`: the slot at the header's pointer plus
`8 R14` (region 2), the length `R14 + 1`.
-/

namespace X86.Pilot.StackOpenWalksM

open X86.Sym X86.Code.F.Stack_open_open X86.Pilot.StackOpenWalksK

@[expose] public section

def S400 : SState := ((init [5456, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
def S409 : SState := (((init [5456, 24, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0).withAlias
  (.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .r14) (.lit 8))) 2 0

sym_walk w400 := run code jumps [400, 407, 409, 415, 419, 427, 438, 442] 400 S400
sym_walk w407 := run code jumps [400, 407, 409, 415, 419, 427, 438, 442] 407 SF
sym_walk w409 := run code jumps [400, 407, 409, 415, 419, 427, 438, 442] 409 S409

theorem w400_ok : (keeps w400.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w400.S0.reg .r14 == some (.load 1 16 8) && w400.S0.reg .rsp == some (.ptr 0 32) && w400.S0.mem == [] &&
    keeps w400.S1 [.rbx, .rbp, .r15] && w400.S1.reg .rdi == some (.reg .r15) &&
    w400.S1.reg .r12 == some (.reg .rdi) && w400.S1.reg .r13 == some (.reg .r12) &&
    w400.S1.reg .r14 == some (.load 1 16 8) && w400.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w400.S1.mem 0 24 8 == .retAddr && writesWithin w400.S1 [(0, 24, 32)] &&
    w400.S1.regions == [5456, 24]) = true := by
  decide +kernel

theorem w407_ok : (keeps w407.S0 [.rbx, .rbp, .r13, .r14, .r15] && w407.S0.reg .rdi == some (.reg .r12) &&
    w407.S0.reg .r12 == some (.reg .r13) && w407.S0.reg .rsp == some (.ptr 0 32) && w407.S0.mem == []) = true := by
  decide +kernel

theorem w409_ok : (keeps w409.S0 [.rbx, .rbp, .rdi, .r12, .r13, .r15] &&
    w409.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w409.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w409.S0.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym w409.S0.mem 2 0 8 == .reg .rbx &&
    writesWithin w409.S0 [(1, 16, 24), (2, 0, 8)] && w409.S0.regions == [5456, 24, 8]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksM
