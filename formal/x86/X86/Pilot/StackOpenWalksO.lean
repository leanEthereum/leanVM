module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym
public import X86.Pilot.StackOpenWalksK
public meta import X86.Pilot.StackOpenWalksK

/-!
# `stack_open::open`: the claims' rows' walks (479 to 547)

Cuts 479, 486 (after `lambda_c`'s load), 496, 508, 519, 525, 530, 547, 733. `w479`: `lambda_c` (region 1, the powers'
element at `frame 128 + 16 c`); `w486c`/`w486o`: claim `c`'s slot (region 1) and its `StackClaim` (region 2, or for the
OOD claim frame 1056, aliased in region 0), to `eq_part`; `w508`: lane `l` (region 1 at RBP) and `a[c + l n_terms]`
(region 2 at `R13 - 8`), to `field::mul`; `w519`: the product stored (region 1 at `R13 - 8`).
-/

namespace X86.Pilot.StackOpenWalksO

open X86.Sym X86.Code.F.Stack_open_open X86.Pilot.StackOpenWalksK

@[expose] public section

def S479 : SState := ((init [5456, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .rdx) (.lit 4))) 1 0
def S486c : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 1 0).withAlias (.load 1 0 8) 2 0
def S486o : SState := (((init [5456, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 1 0).withAlias (.load 1 0 8) 0 1088
def S508 : SState := (((init [5456, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
  (.reg .r13) 2 8
def S519 : SState := ((init [5456, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r13) 1 8

sym_walk w479 := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 479 S479
sym_walk w486c := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 486 S486c
sym_walk w486o := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 486 S486o
sym_walk w496 := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 496 SF
sym_walk w508 := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 508 S508
sym_walk w519 := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 519 S519
sym_walk w525 := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 525 SF
sym_walk w530 := run code jumps [479, 486, 496, 508, 519, 525, 530, 547, 733] 530 SF

theorem w479_ok : (keeps w479.S0 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w479.S0.reg .rax == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) && w479.S0.reg .rcx == some (.load 0 160 8) &&
    w479.S0.reg .rsi == some (.load 1 0 8) && w479.S0.reg .r15 == some (.load 1 8 8) &&
    w479.S0.reg .rsp == some (.ptr 0 32) && loadSym w479.S0.mem 0 40 8 == .load 1 0 8 &&
    writesWithin w479.S0 [(0, 40, 48)] && w479.S0.regions == [5456, 16]) = true := by
  decide +kernel

theorem w486c_ok : (keeps w486c.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w486c.S0.reg .rdi == some (.ptr 0 720) && w486c.S0.reg .rsi == some (.load 2 8 8) &&
    w486c.S0.reg .rdx == some (.load 2 16 8) && w486c.S0.reg .rcx == some (.load 2 24 8) &&
    w486c.S0.reg .r8 == some (.load 0 656 8) && w486c.S0.reg .r9 == some (.load 0 120 8) &&
    w486c.S0.reg .rsp == some (.ptr 0 24) && loadSym w486c.S0.mem 0 24 8 == .retAddr &&
    loadSym w486c.S0.mem 0 88 8 == .reg .rdx &&
    writesWithin w486c.S0 [(0, 24, 32), (0, 88, 96)] && w486c.S0.regions == [5456, 8, 32]) = true := by
  decide +kernel

theorem w486o_ok : (keeps w486o.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w486o.S0.reg .rdi == some (.ptr 0 720) && w486o.S0.reg .rsi == some (.load 0 1096 8) &&
    w486o.S0.reg .rdx == some (.load 0 1104 8) && w486o.S0.reg .rcx == some (.load 0 1112 8) &&
    w486o.S0.reg .r8 == some (.load 0 656 8) && w486o.S0.reg .r9 == some (.load 0 120 8) &&
    w486o.S0.reg .rsp == some (.ptr 0 24) && loadSym w486o.S0.mem 0 24 8 == .retAddr &&
    loadSym w486o.S0.mem 0 88 8 == .reg .rdx &&
    writesWithin w486o.S0 [(0, 24, 32), (0, 88, 96)] && w486o.S0.regions == [5456, 8]) = true := by
  decide +kernel

theorem w496_ok : (keeps w496.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w496.S1.reg .rax == some (.load 0 728 8) &&
    w496.S1.reg .rbx == some (.bin .add .W64 (.load 0 728 8) (.bin .shl .W64 (.load 0 736 8) (.lit 4))) &&
    w496.S1.reg .rbp == some (.load 0 728 8) && w496.S1.reg .r12 == some (.load 0 80 8) &&
    w496.S1.reg .r13 == some (.load 0 96 8) && w496.S1.reg .rsp == some (.ptr 0 32) &&
    loadSym w496.S1.mem 0 72 8 == .load 0 728 8 && loadSym w496.S1.mem 0 104 8 == .load 0 720 8 &&
    writesWithin w496.S1 [(0, 72, 80), (0, 104, 112)] && w496.S1.regions == [5456]) = true := by
  decide +kernel

theorem w508_ok : (keeps w508.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w508.S1.reg .rcx == some (.load 1 8 8) && w508.S1.reg .rdx == some (.load 1 0 8) &&
    w508.S1.reg .rsi == some (.reg .r15) && w508.S1.reg .rdi == some (.load 0 40 8) &&
    w508.S1.reg .r12 == some (.bin .add .W64 (.load 0 112 8) (.reg .r12)) &&
    w508.S1.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.reg .r13)) &&
    w508.S1.reg .rsp == some (.ptr 0 24) && loadSym w508.S1.mem 0 24 8 == .retAddr &&
    writesWithin w508.S1 [(0, 24, 32)] && w508.S1.regions == [5456, 16, 16]) = true := by
  decide +kernel

theorem w519_ok : (keeps w519.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w519.S0.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w519.S0.reg .r13 == some (.reg .r14) &&
    w519.S0.reg .rsp == some (.ptr 0 32) && loadSym w519.S0.mem 1 0 8 == .reg .rax &&
    loadSym w519.S0.mem 1 8 8 == .reg .rdx && writesWithin w519.S0 [(1, 0, 16)] &&
    w519.S0.regions == [5456, 16]) = true := by
  decide +kernel

theorem w525_ok : (keeps w525.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && w525.S0.reg .rsp == some (.ptr 0 32) && w525.S0.mem == [] &&
    keeps w525.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w525.S1.reg .rdi == some (.load 0 72 8) &&
    w525.S1.reg .rsp == some (.ptr 0 24) && loadSym w525.S1.mem 0 24 8 == .retAddr &&
    writesWithin w525.S1 [(0, 24, 32)] && w525.S1.regions == [5456]) = true := by
  decide +kernel

theorem w530_ok : (keeps w530.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w530.S0.reg .rax == some (.load 0 88 8) && w530.S0.reg .rdx == some (.bin .add .W64 (.load 0 88 8) (.lit 1)) &&
    w530.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w530.S0.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) &&
    loadSym w530.S0.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) &&
    writesWithin w530.S0 [(0, 80, 88), (0, 96, 104)] && w530.S0.regions == [5456] &&
    keeps w530.S1 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r15] &&
    w530.S1.reg .r9 == some (.load 0 608 8) && w530.S1.reg .r14 == some (.load 0 400 8) &&
    w530.S1.reg .rsp == some (.ptr 0 32) &&
    writesWithin w530.S1 [(0, 80, 88), (0, 96, 104)] && w530.S1.regions == [5456] &&
    keeps w530.S2 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w530.S2.reg .rdx == some (.lit 0) && w530.S2.reg .r13 == some (.ptr 0 720) &&
    w530.S2.reg .r15 == some (.load 0 152 8) && w530.S2.reg .rsp == some (.ptr 0 32) &&
    loadSym w530.S2.mem 0 80 8 == .load 0 608 8 && loadSym w530.S2.mem 0 96 8 == .load 0 600 8 &&
    writesWithin w530.S2 [(0, 80, 88), (0, 96, 104)] && w530.S2.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksO
