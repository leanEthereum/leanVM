module

public import X86.Pilot.ExecScalarsSetupWalks2
public meta import X86.Pilot.ExecScalarsSetupWalks2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the entry's walks from 118

As `ExecScalarsSetupWalks2` (region 0 the frame from `F8`): `w118` and `w123` (region 1 the public input at R15; to
the two `put`s), `w131` (the `Program`; to `vec![0; n]`), `w142` (the `Program` at R12; to `__rust_alloc`), `w153`
(to the table's loop, 157), `w157` (region 1 the table's entry at RBP + RAX; to 157 or 198), `w198` (the `Program` at
RSI; to 205 or 215), `w205` (regions 1 the hint entry at RCX, 2 the table's entry at its `pc`; to 205 or 215),
`w215` (the `Program` at RSI; to `__rust_alloc_zeroed`), `w224` (to the head, 261, or the end, 1058); their leaves'
facts, decided.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The cuts with the `put`s' error exits (`_184`, `_185`), so no walk reaches the error closure's call. -/
def cutsE : List Nat := cutsT ++ [1151, 1161]

def S118 : SState := (init [1752, 32] [(.rsp, .ptr 0 8), (.r12, .ptr 0 280)]).withAlias (.reg .r15) 1 0
def S123 : SState := (init [1752, 32] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
def S142 : SState := (init [1752, 100] [(.rsp, .ptr 0 8), (.r15, .ptr 0 920)]).withAlias (.reg .r12) 1 0
def S157 : SState := (init [1752, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbp) (.reg .rax)) 1 0
def tE : Sym := .bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.load 1 0 4) (.lit 4))
def S205 : SState := ((init [1752, 32, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0).withAlias tE 2 0

sym_walk w118 := run code jumps cutsT 118 S118
sym_walk w123 := run code jumps cutsE 123 S123
sym_walk w131 := run code jumps cutsE 131 (SP (.load 0 32 8))
sym_walk w142 := run code jumps cutsT 142 S142
sym_walk w153 := run code jumps cutsT 153 SF
sym_walk w157 := run code jumps cutsT 157 S157
sym_walk w198 := run code jumps cutsT 198 (SP (.reg .rsi))
sym_walk w205 := run code jumps cutsT 205 S205
sym_walk w215 := run code jumps cutsT 215 (SP (.reg .rsi))
sym_walk w224 := run code jumps cutsT 224 SF

/-- A `put` call leaf: the return slot written, RDI the `Mem` (frame 272), ESI the cell, RDX:RCX the value. -/
def putS (S : SState) (c : Nat) (lo hi : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752, 32] && writesWithin S [(0, 0, 8)] &&
    S.reg .rdi == some (.ptr 0 280) && S.reg .rsi == some (.lit c) && S.reg .rdx == some lo &&
    S.reg .rcx == some hi && keepS S [.r15, .rbx, .r14]

theorem w118_f : putS w118.S0 0 (.load 1 0 8) (.load 1 8 8) = true := by decide +kernel
theorem w123_f : putS w123.S1 1 (.load 1 16 8) (.load 1 24 8) = true := by decide +kernel

/-- `w131`'s call of `vec![0; n]` with `out` at frame 912. -/
theorem w131_f : (w131.S1.reg .rsp == some (.ptr 0 0) && w131.S1.regions == [1752, 100] &&
    writesWithin w131.S1 [(0, 0, 8)] && w131.S1.reg .rdi == some (.ptr 0 920) && w131.S1.reg .rsi == some (.lit 0) &&
    w131.S1.reg .rdx == some (.reg .rbx) && w131.S1.reg .rbp == some (.load 1 96 4) &&
    w131.S1.reg .r12 == some (.load 0 32 8) && w131.S1.reg .r13 == some (.lit 0) &&
    w131.S1.reg .r15 == some (.ptr 0 920) && keepS w131.S1 [.rbx, .r14]) = true := by decide +kernel

/-- `B`, as `w142` reads it from the `Program`. -/
def nS : Sym := .load 1 16 8

/-- `w142`'s call of `__rust_alloc(16 B, 8)`, the `Advice`'s fields written. -/
theorem w142_f : (w142.S1.reg .rsp == some (.ptr 0 0) && w142.S1.regions == [1752, 100] &&
    writesWithin w142.S1 [(0, 0, 8), (0, 944, 964)] && w142.S1.reg .rdi == some (.bin .shl .W64 nS (.lit 4)) &&
    w142.S1.reg .rsi == some (.lit 8) && w142.S1.reg .rbx == some (.bin .shl .W64 nS (.lit 4)) &&
    w142.S1.reg .r14 == some nS && w142.S1.reg .r15 == some (.ptr 0 920) && keepS w142.S1 [.r12, .r13, .rbp] &&
    loadSym w142.S1.mem 0 944 8 == .reg .r14 && loadSym w142.S1.mem 0 952 8 == .reg .rbx &&
    loadSym w142.S1.mem 0 960 4 == .un .trunc .W32 (.reg .rbp)) = true := by decide +kernel

/-- `w215`'s call of `__rust_alloc_zeroed(4 B, 4)`, frame 448 (`Fr + 440`) written `B`. -/
theorem w215_f : (w215.S2.reg .rsp == some (.ptr 0 0) && w215.S2.regions == [1752, 100] &&
    writesWithin w215.S2 [(0, 0, 8), (0, 448, 456)] && w215.S2.reg .rdi == some (.bin .mul .W64 nS (.lit 4)) &&
    w215.S2.reg .rsi == some (.lit 4) && w215.S2.reg .rbx == some nS && keepS w215.S2 [.rbp, .r13, .r12, .r15] &&
    loadSym w215.S2.mem 0 448 8 == .reg .r14) = true := by decide +kernel

end

end X86.Pilot.ExecScalarsSetup
