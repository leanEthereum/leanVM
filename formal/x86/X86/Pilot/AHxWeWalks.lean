module

public import X86.Pilot.AHxBdWalks

/-!
# `cpu::execute::apply_hint`, arm 12 (`WindowsExp`): the walks

`w180` (`.L_63`) reads the hint (region 1: `value` 4, `at` 8, `start` 12, `width` 16, `count` 20, `dest`'s tag 24 and
offset 28) and the `Mem`'s pages (region 2): `ud2` when `start + width * count` (32-bit) passes 128, else `word_at`
into the frame at 72, the offset, the `Mem`, the tag, the `GPow` and `count` kept at 16, 24, 32, 40, 56. `w205`:
`word_at`'s box returned, else `bits_base(out = R 240 + 104, .., fp, dest, at.saturating_add(count), what)`. `w225`:
`bits_base`'s box returned, else the loop's head 232 with `r15 = 0` and the cell base `K + at` at 16. The loop (on
`R 208`): `w232` returns `Ok` at `i = count`, else runs the window's loop (`w240`, from 240) or, for `width = 0`,
calls `g_pow(0)`; `w259` calls `put(m, cell, (g_pow(window), 0))`; `w264` returns `put`'s `Err` or goes back to 232.
-/

namespace X86.Pilot.AHxWe

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint X86.Pilot.AHxBd

@[expose] public section

def S180 : SState := init [216, 32, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S205 : SState := init [248] [(.rsp, .ptr 0 40)]
def S225 : SState := init [248] [(.rsp, .ptr 0 8)]
def SL : SState := init [216] [(.rsp, .ptr 0 8)]

sym_walk w180 := run code jumps [] 180 S180
sym_walk w205 := run code jumps [] 205 S205
sym_walk w225 := run code jumps [232] 225 S225
sym_walk w232 := run code jumps [240] 232 SL
sym_walk w240 := run code jumps [240] 240 SL
sym_walk w259 := run code jumps [] 259 SL
sym_walk w264 := run code jumps [232] 264 SL

/-- The window's bit index, `start + i * width + j` as a `u32`. -/
def ixS : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .rbx) (.reg .rax))
/-- Bit `ixS` of the word `r14 * 2^64 + r13`. -/
def bitS : Sym := .bin .and .W32 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 ixS (.lit 64)) (.lit 0)))
  (.bin .shr .W64 (.reg .r14) ixS) (.bin .shr .W64 (.reg .r13) ixS)) (.lit 1)
/-- The window after one more bit. -/
def winS : Sym := .bin .or .W64 (.reg .rdi) (.bin .shl .W64 bitS (.reg .rax))
/-- `at.saturating_add(count)`. -/
def satS : Sym := .ite (.not (.cmp .addC .W32 (.load 0 88 4) (.un .trunc .W32 (.reg .rbp))))
  (.bin .add .W32 (.load 0 88 4) (.un .trunc .W32 (.reg .rbp))) (.lit 4294967295)

theorem w180_ok : (w180.S1.reg .rbx == some (.load 1 12 4) && w180.S1.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w180.S1.reg .rdx == some (.load 2 16 8) && w180.S1.reg .rsi == some (.load 2 8 8) &&
    w180.S1.reg .rdi == some (.ptr 0 72) && w180.S1.reg .rsp == some (.ptr 0 0) &&
    w180.S1.reg .r8 == some (.load 1 4 4) && w180.S1.reg .r14 == some (.reg .r14) &&
    w180.S1.reg .r15 == some (.load 2 8 8) && w180.S1.reg .r12 == some (.load 1 16 4) &&
    w180.S1.reg .rbp == some (.load 1 8 4) && w180.S1.reg .r13 == some (.load 2 16 8) &&
    loadSym w180.S1.mem 0 0 8 == .retAddr && loadSym w180.S1.mem 0 16 8 == .load 1 28 4 &&
    loadSym w180.S1.mem 0 24 8 == .ptr 2 0 && loadSym w180.S1.mem 0 32 4 == .load 1 24 4 &&
    loadSym w180.S1.mem 0 40 8 == .reg .rcx && loadSym w180.S1.mem 0 56 4 == .load 1 20 4 &&
    writesWithin w180.S1 [(0, 0, 8), (0, 16, 48), (0, 56, 64)] && w180.S1.regions == [216, 32, 24]) = true := by
  decide +kernel

theorem w205_ok : (w205.S0.reg .rax == some (.load 0 112 8) && w205.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w205.S0 0 pushes32 && writesWithin w205.S0 [] && w205.S0.regions == [248] &&
    w205.S1.reg .rcx == some (.load 0 72 8) && w205.S1.reg .rdx == some (.reg .r13) &&
    w205.S1.reg .rsi == some (.reg .r15) && w205.S1.reg .rdi == some (.ptr 0 104) &&
    w205.S1.reg .rsp == some (.ptr 0 0) && w205.S1.reg .r8 == some (.un .trunc .W32 (.reg .r14)) &&
    w205.S1.reg .r9 == some (.load 0 64 4) && w205.S1.reg .r13 == some (.load 0 112 8) &&
    w205.S1.reg .r14 == some (.load 0 120 8) && w205.S1.reg .rbx == some (.reg .rbx) &&
    w205.S1.reg .rbp == some (.reg .rbp) && w205.S1.reg .r12 == some (.reg .r12) &&
    w205.S1.reg .r15 == some (.reg .r15) &&
    loadSym w205.S1.mem 0 0 8 == .retAddr && loadSym w205.S1.mem 0 8 8 == .load 0 48 8 &&
    loadSym w205.S1.mem 0 16 8 == satS &&
    writesWithin w205.S1 [(0, 0, 40)] && w205.S1.regions == [248]) = true := by
  decide +kernel

theorem w225_ok : (w225.S0.reg .rax == some (.load 0 112 8) && w225.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w225.S0 0 pushes32 && writesWithin w225.S0 [] && w225.S0.regions == [248] &&
    w225.S1.reg .rsp == some (.ptr 0 40) && w225.S1.reg .r15 == some (.lit 0) &&
    w225.S1.reg .rbp == some (.bin .add .W32 (.load 0 108 4) (.reg .rbp)) &&
    w225.S1.reg .rbx == some (.reg .rbx) && w225.S1.reg .r12 == some (.reg .r12) &&
    w225.S1.reg .r13 == some (.reg .r13) && w225.S1.reg .r14 == some (.reg .r14) &&
    loadSym w225.S1.mem 0 48 8 == .bin .add .W32 (.load 0 108 4) (.reg .rbp) &&
    writesWithin w225.S1 [(0, 48, 56)] && w225.S1.regions == [248]) = true := by
  decide +kernel

theorem w232_ok : (w232.S0.reg .rax == some (.lit 0) && w232.S0.reg .rsp == some (.ptr 0 216) &&
    popsOk w232.S0 0 pushes && writesWithin w232.S0 [] && w232.S0.regions == [216] &&
    w232.S1.reg .rdi == some (.lit 0) && w232.S1.reg .rsp == some (.ptr 0 0) &&
    w232.S1.reg .rbp == some (.un .trunc .W32 (.bin .add .W64 (.load 0 16 8) (.reg .r15))) &&
    w232.S1.reg .r15 == some (.bin .add .W32 (.reg .r15) (.lit 1)) &&
    w232.S1.reg .rbx == some (.reg .rbx) && w232.S1.reg .r12 == some (.reg .r12) &&
    w232.S1.reg .r13 == some (.reg .r13) && w232.S1.reg .r14 == some (.reg .r14) &&
    loadSym w232.S1.mem 0 0 8 == .retAddr && writesWithin w232.S1 [(0, 0, 8)] && w232.S1.regions == [216] &&
    w232.S2.reg .rax == some (.lit 0) && w232.S2.reg .rdi == some (.lit 0) &&
    w232.S2.reg .rsp == some (.ptr 0 8) && w232.S2.reg .r8 == some (.load 0 16 8) &&
    w232.S2.reg .rbx == some (.reg .rbx) && w232.S2.reg .r12 == some (.reg .r12) &&
    w232.S2.reg .r13 == some (.reg .r13) && w232.S2.reg .r14 == some (.reg .r14) &&
    w232.S2.reg .r15 == some (.reg .r15) && w232.S2.reg .rbp == some (.reg .rbp) &&
    writesWithin w232.S2 [] && w232.S2.regions == [216]) = true := by
  decide +kernel

theorem w240_ok : (w240.S0.reg .rax == some (.bin .add .W32 (.reg .rax) (.lit 1)) &&
    w240.S0.reg .rdi == some winS && w240.S0.reg .rsp == some (.ptr 0 8) &&
    w240.S0.reg .rbx == some (.reg .rbx) && w240.S0.reg .r8 == some (.reg .r8) &&
    w240.S0.reg .r12 == some (.reg .r12) && w240.S0.reg .r13 == some (.reg .r13) &&
    w240.S0.reg .r14 == some (.reg .r14) && w240.S0.reg .r15 == some (.reg .r15) &&
    w240.S0.reg .rbp == some (.reg .rbp) && writesWithin w240.S0 [] && w240.S0.regions == [216] &&
    w240.S1.reg .rdi == some winS && w240.S1.reg .rsp == some (.ptr 0 0) &&
    w240.S1.reg .rbp == some (.un .trunc .W32 (.bin .add .W64 (.reg .r8) (.reg .r15))) &&
    w240.S1.reg .r15 == some (.bin .add .W32 (.reg .r15) (.lit 1)) &&
    w240.S1.reg .rbx == some (.reg .rbx) && w240.S1.reg .r12 == some (.reg .r12) &&
    w240.S1.reg .r13 == some (.reg .r13) && w240.S1.reg .r14 == some (.reg .r14) &&
    loadSym w240.S1.mem 0 0 8 == .retAddr && writesWithin w240.S1 [(0, 0, 8)] &&
    w240.S1.regions == [216]) = true := by
  decide +kernel

theorem w259_ok : (w259.S0.reg .rdi == some (.load 0 24 8) && w259.S0.reg .rsi == some (.un .trunc .W32 (.reg .rbp)) &&
    w259.S0.reg .rdx == some (.reg .rax) && w259.S0.reg .rcx == some (.lit 0) &&
    w259.S0.reg .rsp == some (.ptr 0 0) && w259.S0.reg .rbx == some (.reg .rbx) &&
    w259.S0.reg .rbp == some (.reg .rbp) && w259.S0.reg .r12 == some (.reg .r12) &&
    w259.S0.reg .r13 == some (.reg .r13) && w259.S0.reg .r14 == some (.reg .r14) &&
    w259.S0.reg .r15 == some (.reg .r15) && loadSym w259.S0.mem 0 0 8 == .retAddr &&
    writesWithin w259.S0 [(0, 0, 8)] && w259.S0.regions == [216]) = true := by
  decide +kernel

theorem w264_ok : (w264.S0.reg .rsp == some (.ptr 0 216) && popsOk w264.S0 0 pushes &&
    writesWithin w264.S0 [] && w264.S0.regions == [216] &&
    w264.S1.reg .rbx == some (.bin .add .W32 (.reg .r12) (.reg .rbx)) && w264.S1.reg .rsp == some (.ptr 0 8) &&
    w264.S1.reg .rbp == some (.reg .rbp) && w264.S1.reg .r12 == some (.reg .r12) &&
    w264.S1.reg .r13 == some (.reg .r13) && w264.S1.reg .r14 == some (.reg .r14) &&
    w264.S1.reg .r15 == some (.reg .r15) && writesWithin w264.S1 [] && w264.S1.regions == [216]) = true := by
  decide +kernel

end

end X86.Pilot.AHxWe
