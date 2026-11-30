module

public import X86.Spec.Kit
public import X86.Pilot.ExecScalarsSetupWalks
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the entry's walks from 50

Region 0 is the frame from its return slot (`F8`, 1752 bytes, RSP at 8). Each walk starts at a call's return or a
cut and ends at the next call or cut: `w50` (to `malloc`), `w58` (region 1 the powers' buffer at RAX; to
`get_or_insert`), `w79` (to `GPow::extend`), `w84` (region 1 the `Program` through frame word 24; to `Mem::grow`),
`w118` and `w123` (region 1 the public input at R15; to the two `put`s), `w131` (the `Program`; to `vec![0; n]`),
`w142` (the `Program` at R12; to `__rust_alloc`), `w153` (to the table's loop, 157), `w157` (region 1 the table's
entry at RBP + RAX; to 157 or 198), `w198` (the `Program` at RSI; to 205 or 215), `w205` (regions 1 the hint entry at
RCX, 2 the table's entry at its `pc`; to 205 or 215), `w215` (the `Program` at RSI; to `__rust_alloc_zeroed`),
`w224` (to the head, 261, or the end, 1058).
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

def cutsT : List Nat := [157, 198, 205, 215, 261, 1058]

def SF : SState := init [1752] [(.rsp, .ptr 0 8)]
def SP (a : Sym) : SState := (init [1752, 100] [(.rsp, .ptr 0 8)]).withAlias a 1 0
def S58 : SState := (init [1752, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
def S79 : SState := init [1752] [(.rsp, .ptr 0 8), (.r13, .ptr 0 128)]
def S118 : SState := (init [1752, 32] [(.rsp, .ptr 0 8), (.r12, .ptr 0 280)]).withAlias (.reg .r15) 1 0
def S142 : SState := (init [1752, 100] [(.rsp, .ptr 0 8), (.r15, .ptr 0 920)]).withAlias (.reg .r12) 1 0
def S157 : SState := (init [1752, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbp) (.reg .rax)) 1 0
def tE : Sym := .bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.load 1 0 4) (.lit 4))
def S205 : SState := ((init [1752, 32, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0).withAlias tE 2 0

sym_walk w50 := run code jumps cutsT 50 SF
sym_walk w58 := run code jumps cutsT 58 S58
sym_walk w79 := run code jumps cutsT 79 S79
sym_walk w84 := run code jumps cutsT 84 (SP (.load 0 32 8))
sym_walk w118 := run code jumps cutsT 118 S118
sym_walk w123 := run code jumps cutsT 123 S118
sym_walk w131 := run code jumps cutsT 131 (SP (.load 0 32 8))
sym_walk w142 := run code jumps cutsT 142 S142
sym_walk w153 := run code jumps cutsT 153 SF
sym_walk w157 := run code jumps cutsT 157 S157
sym_walk w198 := run code jumps cutsT 198 (SP (.reg .rsi))
sym_walk w205 := run code jumps cutsT 205 S205
sym_walk w215 := run code jumps cutsT 215 (SP (.reg .rsi))
sym_walk w224 := run code jumps cutsT 224 SF

/-- `max(B + 2, main_frame)` as `w50` computes it (`cmova`). -/
def aS : Sym := .bin .add .W64 (.lit 2) (.load 0 48 8)
def r12S : Sym :=
  .ite (.and (.not (.cmp .ult .W64 aS (.reg .r12))) (.not (.cmp .eq .W64 aS (.reg .r12)))) aS (.reg .r12)

theorem w50_f : (w50.S0.reg .rsp == some (.ptr 0 0) && writesWithin w50.S0 [(0, 0, 8)] &&
    w50.S0.regions == [1752] && w50.S0.reg .rdi == some (.lit 8) && w50.S0.reg .rbp == some (.lit 8) &&
    w50.S0.reg .r12 == some r12S && keepS w50.S0 [.r15, .rbx, .r14]) = true := by decide +kernel

/-- Frame words (offsets from `F8`) a leaf holds. -/
def wordsS (S : SState) (ws : List (Nat × Sym)) : Bool := ws.all fun p => loadSym S.mem 0 p.1 8 == p.2

/-- The inline `GPow`'s header (frame 64 to 160) as `w58` writes it. -/
def hdrW : List (Nat × Sym) :=
  [(72, .lit 1), (80, .reg .rax), (88, .lit 1), (96, .lit 0), (104, .reg .rbp), (112, .lit 0), (120, .lit 0),
    (128, .lit 0), (136, .reg .rbp), (144, .lit 0), (152, .lit 0), (160, .lit 0)]

theorem w58_f : (w58.S1.reg .rsp == some (.ptr 0 0) && w58.S1.regions == [1752, 8] &&
    writesWithin w58.S1 [(0, 0, 8), (0, 72, 168), (1, 0, 8)] && w58.S1.reg .rdi == some (.ptr 0 128) &&
    w58.S1.reg .rsi == some (.lit 1) && w58.S1.reg .rdx == some (.lit 0) && w58.S1.reg .r13 == some (.ptr 0 128) &&
    keepS w58.S1 [.r15, .rbx, .r14, .r12, .rbp] && loadSym w58.S1.mem 1 0 8 == .lit 1 && wordsS w58.S1 hdrW) =
    true := by decide +kernel

theorem w79_f : (w79.S1.reg .rsp == some (.ptr 0 0) && w79.S1.regions == [1752] &&
    writesWithin w79.S1 [(0, 0, 8)] && w79.S1.reg .rdi == some (.ptr 0 72) && w79.S1.reg .rsi == some (.reg .r12) &&
    keepS w79.S1 [.r15, .rbx, .r14]) = true := by decide +kernel

/-- `max(main_frame, 2) - 1`, `Mem::grow`'s cell. -/
def idxS : Sym :=
  .bin .sub .W64 (.ite (.not (.cmp .ult .W32 (.load 1 96 4) (.lit 3))) (.load 1 96 4) (.lit 2)) (.lit 1)

/-- The `Mem`'s header (frame 272 to 416) as `w84` writes it. -/
def hdrM : List (Nat × Sym) :=
  [(280, .lit 0), (288, .lit 8), (296, .lit 0), (304, .lit 0), (312, .lit 8), (320, .lit 0), (328, .lit 0),
    (336, .lit 0), (344, .lit 4), (352, .lit 0), (360, .lit 0), (368, .lit 4), (376, .lit 0), (384, .lit 0),
    (392, .lit 4), (400, .lit 0), (408, .lit 0)]

/-- The `GPow`'s twelve words moved from frame 64 to 640. -/
def mvW : List (Nat × Sym) := (List.range 12).map fun j => (648 + 8 * j, .load 0 (72 + 8 * j) 8)

theorem w84_f : (w84.S0.reg .rsp == some (.ptr 0 0) && w84.S0.regions == [1752, 100] &&
    writesWithin w84.S0 [(0, 0, 8), (0, 280, 424), (0, 648, 744)] && w84.S0.reg .rdi == some (.ptr 0 280) &&
    w84.S0.reg .rsi == some idxS && w84.S0.reg .r12 == some (.ptr 0 280) && keepS w84.S0 [.r15, .rbx, .r14] &&
    wordsS w84.S0 hdrM && loadSym w84.S0.mem 0 416 4 == .lit 0 && wordsS w84.S0 mvW) = true := by decide +kernel

end

end X86.Pilot.ExecScalarsSetup
