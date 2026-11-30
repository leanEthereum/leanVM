module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XCopy2
public import X86.Pilot.NewCall0XW1367
public meta import X86.Code.F.New_call
public meta import X86.Sym
public meta import X86.Pilot.NewCall0XW1367

/-!
# `New_call`'s path loop's end (1393)

The generated `w1393` aliases R13 (frame 1247) as its own region; `w1393x` starts from R13 a frame pointer. Leaf 0:
the next level (back at 1367, no writes). Leaf 1: the root copied to frame 1003, the bottom digits' copies (800, RBX,
1024, 976), the stack argument 16, the call of `message_digest`.
-/

namespace X86.Pilot.NewCall0XW1393

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0XCopy2

@[expose] public section

def S1393 : SState := (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1393x := run code jumps NewCall0XW1367.cuts 1393 S1393

theorem w1393x_ok0 : (keeps w1393x.S0 [.rbp, .r12, .r15] &&
    w1393x.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w1393x.S0.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) &&
    w1393x.S0.reg .rdi == some (.ptr 0 394) && w1393x.S0.reg .rsp == some (.ptr 0 16) &&
    w1393x.S0.reg .r13 == some (.ptr 0 1247) && w1393x.S0.mem == [] && w1393x.S0.regions == [3392]) = true := by
  decide +kernel

theorem w1393x_ok1 : (keeps w1393x.S1 [.rbp, .r12] && w1393x.S1.reg .rbx == some (.load 0 343 8) &&
    w1393x.S1.reg .rcx == some (.bin .shr .W32 (.reg .r15) (.lit 16)) && w1393x.S1.reg .rdx == some (.lit 1) &&
    w1393x.S1.reg .rsi == some (.reg .rbp) && w1393x.S1.reg .rdi == some (.ptr 0 592) &&
    w1393x.S1.reg .rsp == some (.ptr 0 8) && w1393x.S1.reg .r8 == some (.bin .add .W64 (.lit 2448) (.load 0 32 8)) &&
    w1393x.S1.reg .r9 == some (.ptr 0 1003) && w1393x.S1.reg .r13 == some (.ptr 0 1247) &&
    loadSym w1393x.S1.mem 0 8 8 == .retAddr && loadSym w1393x.S1.mem 0 16 8 == .lit 16 &&
    copyY w1393x.S1.mem 0 1003 0 394 16 && copyY w1393x.S1.mem 0 800 0 336 7 &&
    copyY w1393x.S1.mem 0 1024 0 351 16 && copyY w1393x.S1.mem 0 976 0 367 27 &&
    writesWithin w1393x.S1 [(0, 8, 24), (0, 800, 807), (0, 976, 1040), (0, 1232, 1275)] &&
    w1393x.S1.regions == [3392]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0XW1393
