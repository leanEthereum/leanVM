module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the patterns' loop's walks (353 to 479)

Cuts 353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479. `w353c`/`w353o`: claim `c`'s slot at RBP
(region 1) and its `StackClaim` (region 2, or for the OOD claim frame 1056, aliased in region 0). `w385`: element `e`
of pattern `j` (region 2 at `R15 + RCX - 8`) against frame `1264 + 16 e` (region 1 at `RSP + RCX + 1232`), region 0
the 64 bytes around the return slot.
-/

namespace X86.Pilot.StackOpenWalksK

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def SF : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
def S353c : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
  (.load 1 0 8) 2 0
def S353o : SState := (((init [5456, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
  (.load 1 0 8) 0 1088
def S385 : SState := (((init [64, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.ptr 0 32) (.reg .rcx)) 1 (-1232)).withAlias (.bin .add .W64 (.reg .r15) (.reg .rcx)) 2 8

sym_walk w353c := run code jumps [353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479] 353 S353c
sym_walk w353o := run code jumps [353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479] 353 S353o
sym_walk w362 := run code jumps [353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479] 362 SF
sym_walk w369 := run code jumps [353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479] 369 SF
sym_walk w373 := run code jumps [353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479] 373 SF
sym_walk w380 := run code jumps [353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479] 380 SF
sym_walk w385 := run code jumps [353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479] 385 S385

theorem w353c_ok : (keeps w353c.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w353c.S0.reg .rdi == some (.ptr 0 720) && w353c.S0.reg .rsi == some (.load 2 8 8) &&
    w353c.S0.reg .rdx == some (.load 2 16 8) && w353c.S0.reg .rcx == some (.load 2 24 8) &&
    w353c.S0.reg .r8 == some (.lit 0) && w353c.S0.reg .r9 == some (.lit 6) &&
    w353c.S0.reg .rsp == some (.ptr 0 24) && loadSym w353c.S0.mem 0 24 8 == .retAddr &&
    writesWithin w353c.S0 [(0, 24, 32)]) = true := by
  decide +kernel

theorem w353o_ok : (keeps w353o.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w353o.S0.reg .rdi == some (.ptr 0 720) && w353o.S0.reg .rsi == some (.load 0 1096 8) &&
    w353o.S0.reg .rdx == some (.load 0 1104 8) && w353o.S0.reg .rcx == some (.load 0 1112 8) &&
    w353o.S0.reg .r8 == some (.lit 0) && w353o.S0.reg .r9 == some (.lit 6) &&
    w353o.S0.reg .rsp == some (.ptr 0 24) && loadSym w353o.S0.mem 0 24 8 == .retAddr &&
    writesWithin w353o.S0 [(0, 24, 32)]) = true := by
  decide +kernel

theorem w369_ok : (keeps w369.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && w369.S0.reg .rsp == some (.ptr 0 32) && w369.S0.mem == [] &&
    keeps w369.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w369.S1.reg .rdi == some (.reg .r15) &&
    w369.S1.reg .rsp == some (.ptr 0 24) && loadSym w369.S1.mem 0 24 8 == .retAddr &&
    writesWithin w369.S1 [(0, 24, 32)]) = true := by
  decide +kernel

theorem w373_ok : (keeps w373.S0 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w373.S0.reg .rax == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.load 0 376 8) (.lit 1048))) &&
    w373.S0.reg .rcx == some (.reg .r12) && w373.S0.reg .rdi == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w373.S0.reg .rsp == some (.ptr 0 32) && w373.S0.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) &&
    w373.S0.reg .r13 == some (.bin .mul .W64 (.load 0 376 8) (.lit 1048)) &&
    w373.S0.reg .r14 == some (.load 0 376 8) && w373.S0.mem == [] && w373.S0.regions == [5456]) = true := by
  decide +kernel

theorem w380_ok : (keeps w380.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && w380.S0.reg .rsp == some (.ptr 0 32) && w380.S0.mem == [] &&
    keeps w380.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w380.S1.reg .rcx == some (.lit 32) && w380.S1.reg .r15 == some (.reg .rcx) &&
    w380.S1.reg .rsp == some (.ptr 0 32) && w380.S1.mem == []) = true := by
  decide +kernel

theorem w385_ok : (keeps w385.S0 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w385.S0.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 1048)) && w385.S0.reg .rsp == some (.ptr 0 32) &&
    w385.S0.mem == [] &&
    keeps w385.S1 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w385.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) && w385.S1.reg .rsp == some (.ptr 0 32) &&
    w385.S1.mem == []) = true := by
  decide +kernel

theorem w362_ok : (keeps w362.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w362.S1.reg .rdx == some (.lit 1024) && w362.S1.reg .rsi == some (.load 0 728 8) &&
    w362.S1.reg .rdi == some (.ptr 0 1296) && w362.S1.reg .rsp == some (.ptr 0 24) &&
    w362.S1.reg .r15 == some (.load 0 728 8) && loadSym w362.S1.mem 0 24 8 == .retAddr &&
    writesWithin w362.S1 [(0, 24, 32)] && w362.S1.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksK
