module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym
public import X86.Pilot.StackOpenWalksK
public meta import X86.Pilot.StackOpenWalksK

/-!
# `stack_open::open`: the patterns' loop's exit (442 to 479)

Cuts 353, 442, 460 (back from `from_elem`), 479, 537 (`.LStack_open_open_67`, the empty-terms branch). `w442`: the next
claim (353) or `from_elem` of `A`; `w460`: the rows' loop's frame words.
-/

namespace X86.Pilot.StackOpenWalksL

open X86.Sym X86.Code.F.Stack_open_open X86.Pilot.StackOpenWalksK

@[expose] public section

sym_walk w442 := run code jumps [353, 442, 460, 479, 537] 442 SF
sym_walk w460 := run code jumps [353, 442, 460, 479, 537] 460 SF

theorem w442_ok : (keeps w442.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w442.S0.reg .rbx == some (.reg .rdi) && w442.S0.reg .rsp == some (.ptr 0 32) && w442.S0.mem == [] &&
    keeps w442.S1 [.rbp, .r13, .r14, .r15] &&
    w442.S1.reg .rbx == some (.bin .shl .W64 (.load 0 144 8) (.lit 7)) &&
    w442.S1.reg .rcx == some (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8)) &&
    w442.S1.reg .rdx == some (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1))
      (.bin .shl .W64 (.load 0 144 8) (.lit 7))) &&
    w442.S1.reg .rsi == some (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1))
      (.bin .shl .W64 (.load 0 144 8) (.lit 7))) (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8))) &&
    w442.S1.reg .rdi == some (.ptr 0 592) && w442.S1.reg .rsp == some (.ptr 0 24) &&
    w442.S1.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    loadSym w442.S1.mem 0 24 8 == .retAddr &&
    loadSym w442.S1.mem 0 112 8 == .bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1))
      (.bin .shl .W64 (.load 0 144 8) (.lit 7)) &&
    writesWithin w442.S1 [(0, 24, 32), (0, 112, 120)] && w442.S1.regions == [5456]) = true := by
  decide +kernel

theorem w460_ok : (keeps w460.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && w460.S0.reg .rsp == some (.ptr 0 32) && w460.S0.mem == [] &&
    keeps w460.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w460.S1.reg .rdx == some (.lit 0) && w460.S1.reg .rsp == some (.ptr 0 32) &&
    loadSym w460.S1.mem 0 80 8 == .un .not .W64 (.bin .add .W64 (.load 0 128 8) (.reg .rbx)) &&
    loadSym w460.S1.mem 0 48 8 == .bin .shl .W64 (.load 0 112 8) (.lit 4) &&
    loadSym w460.S1.mem 0 96 8 == .bin .add .W64 (.lit 8) (.load 0 600 8) &&
    loadSym w460.S1.mem 0 56 8 == .load 0 608 8 &&
    loadSym w460.S1.mem 0 160 8 == .bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    writesWithin w460.S1 [(0, 48, 64), (0, 80, 88), (0, 96, 104), (0, 160, 168)] &&
    w460.S1.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksL
