module

public import X86.Pilot.AHxBdWalks

/-!
# `cpu::execute::apply_hint`, arm 11 (`DigitDecomposeExp`): the walks

`w47` (`.L_54`) reads the hint (region 1: `value` 4, `nbits` 8, `ndigits` 12, `digit_bits` 16, `start` 20, `dst`'s
tag 24 and offset 28, `start_cell`'s tag 32 and value 36) and the `Mem` (region 2) into the frame and calls
`dlog_at(out = R 240 + 104, pages, len, g, fp, value, nbits, what)`. `w76`: its box returned, else the `u128` kept (low
at 48, high in R13) and, for `start_cell = None`, the point 101 (`bits_base`'s arguments), else the second
`dlog_at(.., start_cell, 7, ..)`; `w97`: its box returned, else 101 with `start` its low word. `w101` calls
`bits_base(.., dst, ndigits, ..)`; `w114`: its box returned, else the loop's head 125 (the base in RBP, the mask's
complement in R14). The loop (on `R 208`): `w125` returns `Ok` after `ndigits` digits, else calls `g_pow(digit)`;
`w138` calls `put(m, cell, (g, 0))`; `w143` goes back to 125 (cell + 1, `at + digit_bits`) or returns `put`'s `Err`.
-/

namespace X86.Pilot.AHxDg

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint X86.Pilot.AHxBd

@[expose] public section

def S47 : SState := init [248, 40, 24] [(.rsp, .ptr 0 40), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S76 : SState := init [248] [(.rsp, .ptr 0 8), (.r15, .ptr 0 104)]
def S97 : SState := init [248] [(.rsp, .ptr 0 8), (.r12, .ptr 0 104)]
def S101 : SState := init [248] [(.rsp, .ptr 0 40)]
def S114 : SState := init [248] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104)]
def SL : SState := init [216] [(.rsp, .ptr 0 8)]

sym_walk w47 := run code jumps [] 47 S47
sym_walk w76 := run code jumps [101] 76 S76
sym_walk w97 := run code jumps [101] 97 S97
sym_walk w101 := run code jumps [] 101 S101
sym_walk w114 := run code jumps [125] 114 S114
sym_walk w125 := run code jumps [125] 125 SL
sym_walk w138 := run code jumps [] 138 SL
sym_walk w143 := run code jumps [125] 143 SL

/-- The mask's complement: `!0 << digit_bits`, zero when bit 6 of `digit_bits` is set. -/
def mkS : Sym := .ite (.cmp .eq .W8 (.bin .and .W8 (.load 0 88 8) (.lit 64)) (.lit 0))
  (.bin .shl .W64 (.lit 18446744073709551615) (.load 0 88 8)) (.lit 0)

/-- The digit: the low 64 bits of the word shifted right by `at` (R12), masked; zero past bit 127. -/
def digS : Sym :=
  .ite (.and (.not (.cmp .ult .W32 (.reg .r12) (.lit 127))) (.not (.cmp .eq .W32 (.reg .r12) (.lit 127)))) (.reg .r15)
    (.bin .and .W64 (.un .not .W64 (.reg .r14))
    (.ite (.cmp .eq .W8 (.bin .and .W8 (.reg .r12) (.lit 64)) (.lit 0))
      (.tern .shrd .W64 (.load 0 16 8) (.reg .r13) (.un .trunc .W32 (.reg .r12)))
      (.bin .shr .W64 (.reg .r13) (.reg .r12))))

theorem w47_ok : (w47.S0.reg .rdi == some (.ptr 0 104) && w47.S0.reg .rsi == some (.load 2 8 8) &&
    w47.S0.reg .rdx == some (.load 2 16 8) && w47.S0.reg .rcx == some (.reg .rcx) &&
    w47.S0.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w47.S0.reg .r9 == some (.load 1 4 4) &&
    w47.S0.reg .rsp == some (.ptr 0 0) && w47.S0.reg .rbx == some (.load 1 12 4) &&
    w47.S0.reg .rbp == some (.load 1 32 4) && w47.S0.reg .r12 == some (.load 1 20 4) &&
    w47.S0.reg .r13 == some (.load 2 8 8) && w47.S0.reg .r14 == some (.reg .r14) &&
    w47.S0.reg .r15 == some (.ptr 0 104) &&
    loadSym w47.S0.mem 0 0 8 == .retAddr && loadSym w47.S0.mem 0 8 8 == .load 1 8 4 &&
    loadSym w47.S0.mem 0 56 8 == .ptr 2 0 && loadSym w47.S0.mem 0 64 8 == .load 2 16 8 &&
    loadSym w47.S0.mem 0 72 8 == .reg .rcx && loadSym w47.S0.mem 0 84 4 == .load 1 24 4 &&
    loadSym w47.S0.mem 0 88 8 == .load 1 16 4 && loadSym w47.S0.mem 0 160 8 == .load 1 28 4 &&
    loadSym w47.S0.mem 0 172 4 == .load 1 36 4 &&
    writesWithin w47.S0 [(0, 0, 32), (0, 56, 96), (0, 160, 176)] && w47.S0.regions == [248, 40, 24]) = true := by
  decide +kernel

theorem w76_ok : (w76.S0.reg .rax == some (.load 0 112 8) && w76.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w76.S0 0 pushes32 && writesWithin w76.S0 [] && w76.S0.regions == [248] &&
    w76.S1.reg .rsp == some (.ptr 0 40) && w76.S1.reg .r15 == some (.reg .r13) &&
    w76.S1.reg .r13 == some (.load 0 128 8) && w76.S1.reg .rbx == some (.reg .rbx) &&
    w76.S1.reg .rbp == some (.reg .rbp) && w76.S1.reg .r12 == some (.reg .r12) &&
    w76.S1.reg .r14 == some (.reg .r14) && loadSym w76.S1.mem 0 48 8 == .load 0 120 8 &&
    writesWithin w76.S1 [(0, 48, 56)] && w76.S1.regions == [248] &&
    w76.S2.reg .rdi == some (.ptr 0 104) && w76.S2.reg .rsi == some (.reg .r13) &&
    w76.S2.reg .rdx == some (.load 0 64 8) && w76.S2.reg .rcx == some (.load 0 72 8) &&
    w76.S2.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w76.S2.reg .r9 == some (.load 0 172 4) &&
    w76.S2.reg .rsp == some (.ptr 0 0) && w76.S2.reg .r12 == some (.ptr 0 104) &&
    w76.S2.reg .r13 == some (.load 0 128 8) && w76.S2.reg .r15 == some (.reg .r13) &&
    w76.S2.reg .rbx == some (.reg .rbx) && w76.S2.reg .rbp == some (.reg .rbp) &&
    w76.S2.reg .r14 == some (.reg .r14) &&
    loadSym w76.S2.mem 0 0 8 == .retAddr && loadSym w76.S2.mem 0 8 8 == .lit 7 &&
    loadSym w76.S2.mem 0 48 8 == .load 0 120 8 &&
    writesWithin w76.S2 [(0, 0, 32), (0, 48, 56)] && w76.S2.regions == [248]) = true := by
  decide +kernel

theorem w97_ok : (w97.S0.reg .rax == some (.load 0 112 8) && w97.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w97.S0 0 pushes32 && writesWithin w97.S0 [] && w97.S0.regions == [248] &&
    w97.S1.reg .rsp == some (.ptr 0 40) && w97.S1.reg .r12 == some (.load 0 120 4) &&
    w97.S1.reg .rbx == some (.reg .rbx) && w97.S1.reg .rbp == some (.reg .rbp) &&
    w97.S1.reg .r13 == some (.reg .r13) && w97.S1.reg .r14 == some (.reg .r14) &&
    w97.S1.reg .r15 == some (.reg .r15) &&
    writesWithin w97.S1 [] && w97.S1.regions == [248]) = true := by
  decide +kernel

theorem w101_ok : (w101.S0.reg .rdi == some (.ptr 0 104) && w101.S0.reg .rsi == some (.reg .r15) &&
    w101.S0.reg .rdx == some (.load 0 64 8) && w101.S0.reg .rcx == some (.load 0 72 8) &&
    w101.S0.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w101.S0.reg .r9 == some (.load 0 84 4) &&
    w101.S0.reg .rsp == some (.ptr 0 0) && w101.S0.reg .rbp == some (.ptr 0 104) &&
    w101.S0.reg .rbx == some (.reg .rbx) && w101.S0.reg .r12 == some (.reg .r12) &&
    w101.S0.reg .r13 == some (.reg .r13) && w101.S0.reg .r14 == some (.reg .r14) &&
    loadSym w101.S0.mem 0 0 8 == .retAddr && loadSym w101.S0.mem 0 8 8 == .load 0 160 8 &&
    loadSym w101.S0.mem 0 16 8 == .reg .rbx &&
    writesWithin w101.S0 [(0, 0, 40)] && w101.S0.regions == [248]) = true := by
  decide +kernel

theorem w114_ok : (w114.S0.reg .rax == some (.load 0 112 8) && w114.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w114.S0 0 pushes32 && writesWithin w114.S0 [] && w114.S0.regions == [248] &&
    w114.S1.reg .rsp == some (.ptr 0 40) && w114.S1.reg .rbp == some (.load 0 108 4) &&
    w114.S1.reg .r14 == some mkS && w114.S1.reg .r15 == some (.lit 0) &&
    w114.S1.reg .rbx == some (.reg .rbx) && w114.S1.reg .r12 == some (.reg .r12) &&
    w114.S1.reg .r13 == some (.reg .r13) &&
    writesWithin w114.S1 [] && w114.S1.regions == [248]) = true := by
  decide +kernel

theorem w125_ok : (w125.S0.reg .rax == some (.reg .r15) && w125.S0.reg .rsp == some (.ptr 0 216) &&
    popsOk w125.S0 0 pushes && writesWithin w125.S0 [] && w125.S0.regions == [216] &&
    w125.S1.reg .rdi == some digS && w125.S1.reg .rbx == some (.bin .sub .W32 (.reg .rbx) (.lit 1)) &&
    w125.S1.reg .rsp == some (.ptr 0 0) && w125.S1.reg .rbp == some (.reg .rbp) &&
    w125.S1.reg .r12 == some (.reg .r12) && w125.S1.reg .r13 == some (.reg .r13) &&
    w125.S1.reg .r14 == some (.reg .r14) && w125.S1.reg .r15 == some (.reg .r15) &&
    loadSym w125.S1.mem 0 0 8 == .retAddr && writesWithin w125.S1 [(0, 0, 8)] &&
    w125.S1.regions == [216]) = true := by
  decide +kernel

theorem w138_ok : (w138.S0.reg .rdi == some (.load 0 24 8) && w138.S0.reg .rsi == some (.un .trunc .W32 (.reg .rbp)) &&
    w138.S0.reg .rdx == some (.reg .rax) && w138.S0.reg .rcx == some (.lit 0) &&
    w138.S0.reg .rsp == some (.ptr 0 0) && w138.S0.reg .rbx == some (.reg .rbx) &&
    w138.S0.reg .rbp == some (.reg .rbp) && w138.S0.reg .r12 == some (.reg .r12) &&
    w138.S0.reg .r13 == some (.reg .r13) && w138.S0.reg .r14 == some (.reg .r14) &&
    w138.S0.reg .r15 == some (.reg .r15) && loadSym w138.S0.mem 0 0 8 == .retAddr &&
    writesWithin w138.S0 [(0, 0, 8)] && w138.S0.regions == [216]) = true := by
  decide +kernel

theorem w143_ok : (w143.S0.reg .rsp == some (.ptr 0 8) &&
    w143.S0.reg .rbp == some (.bin .add .W32 (.reg .rbp) (.lit 1)) &&
    w143.S0.reg .r12 == some (.bin .add .W32 (.load 0 56 4) (.reg .r12)) &&
    w143.S0.reg .rbx == some (.reg .rbx) && w143.S0.reg .r13 == some (.reg .r13) &&
    w143.S0.reg .r14 == some (.reg .r14) && w143.S0.reg .r15 == some (.reg .r15) &&
    writesWithin w143.S0 [] && w143.S0.regions == [216] &&
    w143.S1.reg .rsp == some (.ptr 0 216) && popsOk w143.S1 0 pushes && writesWithin w143.S1 [] &&
    w143.S1.regions == [216]) = true := by
  decide +kernel

end

end X86.Pilot.AHxDg
