module

public import X86.Pilot.AHxBdWalks

/-!
# `cpu::execute::apply_hint`, arm 8 (`Log2Ceil`): the walks

`w585` (`.L_38`) reads the hint (region 1: `dst` 4, `nbits` 8, `floor` 12, `bits`' tag 16 and offset 20) and the
`Mem` (region 2) and calls `bits_base(out = R 240 + 104, pages, len, g, fp, bits, nbits, what)`, the pages' pointer and
length kept in the frame. `w603`: `bits_base`'s box returned; for `nbits = 0` the point 690; else the loop's head 624
(the base at 16, the `Mem` at 24, `fp` at 32, `floor` at 52, `dst` at 128; `nbits` in RAX, the length in RBX, `j`, the
word's low and high halves in R15, R14, RBP). The loop (on `R 208`): `w624` calls `Mem::cell(out = R 208 + 72, pages,
len, base + j)`; `w633` sets bit `j` of the word when the cell is not zero (`loS`, `hiS`), back at 624 or, after the
last bit, at 651. `w651`: the point 690 with `floor` for a word below 2, else with `max(log, floor)` (`lgS`). `w690`:
the `Fault::OutOfMemory` tail at 695 when `dst + fp` passes `MAX_CELLS`, else `g_pow(log)`; `w715`: the tail jump to
`put(m, dst + fp, (g, 0))`.
-/

namespace X86.Pilot.AHxLc

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint X86.Pilot.AHxBd

@[expose] public section

def S585 : SState := init [248, 24, 24] [(.rsp, .ptr 0 40), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S603 : SState := init [248] [(.rsp, .ptr 0 8), (.r15, .ptr 0 104)]
def SL : SState := init [216] [(.rsp, .ptr 0 8)]

sym_walk w585 := run code jumps [] 585 S585
sym_walk w603 := run code jumps [624, 690] 603 S603
sym_walk w624 := run code jumps [] 624 SL
sym_walk w633 := run code jumps [624, 651] 633 SL
sym_walk w651 := run code jumps [690] 651 SL
sym_walk w690 := run code jumps [695] 690 SL
sym_walk w715 := run code jumps [] 715 SL

/-- The cell's bit: 1 when its word (at 72, 80) is not zero. -/
def bitM : Sym := .bin .merge .W8 (.lit 0)
  (.ite (.not (.cmp .eq .W64 (.bin .or .W64 (.load 0 80 8) (.load 0 72 8)) (.lit 0))) (.lit 1) (.lit 0))
/-- Bit 6 of `j` (R15): the bit goes to the high half. -/
def t64 : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.lit 64)) (.lit 0))
def shlS : Sym := .bin .shl .W64 bitM (.reg .r15)
def cxS : Sym := .ite t64 (.lit 0) shlS
/-- The word's low half after bit `j`. -/
def loS : Sym := .bin .or .W64 (.reg .r14) cxS
/-- The word's high half after bit `j`. -/
def hiS : Sym := .bin .or .W64 (.reg .rbp)
  (.ite t64 shlS (.tern .shld .W64 (.lit 0) bitM (.un .trunc .W32 (.reg .r15))))

/-- The high and low halves of `word - 1`. -/
def mH : Sym := .bin .add .W64 (.bin .add .W64 (.lit 18446744073709551615) (.reg .rbp))
  (.ite (.cmp .addC .W64 (.lit 18446744073709551615) (.reg .r14)) (.lit 1) (.lit 0))
def mL : Sym := .bin .add .W64 (.lit 18446744073709551615) (.reg .r14)
/-- `(word - 1).leading_zeros()`. -/
def lzS : Sym := .ite (.not (.cmp .eq .W64 (.bin .and .W64 mH mH) (.lit 0))) (.un .trunc .W32 (.un .lzcnt .W64 mH))
  (.bin .add .W32 (.lit 64) (.un .lzcnt .W64 mL))
/-- `128 - lz`. -/
def l0S : Sym := .bin .sub .W32 (.lit 128) lzS
/-- `max(128 - lz, floor)`, `floor` at 52. -/
def lgS : Sym := .ite (.and (.not (.cmp .ult .W32 l0S (.load 0 52 4))) (.not (.cmp .eq .W32 l0S (.load 0 52 4)))) l0S
  (.load 0 52 4)
/-- The word below 2. -/
def ltS : SBool := .ite (.cmp .ult .W64 (.reg .r14) (.lit 2)) (.cmp (.sbbC true) .W64 (.reg .rbp) (.lit 0))
  (.cmp (.sbbC false) .W64 (.reg .rbp) (.lit 0))

theorem w585_ok : (w585.S0.reg .rax == some (.load 1 20 4) && w585.S0.reg .rbx == some (.load 1 8 4) &&
    w585.S0.reg .rcx == some (.reg .rcx) && w585.S0.reg .rdx == some (.load 2 16 8) &&
    w585.S0.reg .rsi == some (.load 2 8 8) && w585.S0.reg .rdi == some (.ptr 0 104) &&
    w585.S0.reg .rbp == some (.ptr 2 0) && w585.S0.reg .rsp == some (.ptr 0 0) &&
    w585.S0.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w585.S0.reg .r9 == some (.load 1 16 4) &&
    w585.S0.reg .r12 == some (.load 1 4 4) && w585.S0.reg .r13 == some (.load 1 12 4) &&
    w585.S0.reg .r14 == some (.reg .r14) && w585.S0.reg .r15 == some (.ptr 0 104) &&
    loadSym w585.S0.mem 0 0 8 == .retAddr && loadSym w585.S0.mem 0 8 8 == .load 1 20 4 &&
    loadSym w585.S0.mem 0 16 8 == .load 1 8 4 && loadSym w585.S0.mem 0 72 8 == .load 2 16 8 &&
    loadSym w585.S0.mem 0 88 8 == .load 2 8 8 &&
    writesWithin w585.S0 [(0, 0, 40), (0, 72, 96)] && w585.S0.regions == [248, 24, 24]) = true := by
  decide +kernel

theorem w603_ok : (w603.S0.reg .rsp == some (.ptr 0 40) && w603.S0.reg .rbx == some (.reg .rbx) &&
    w603.S0.reg .rbp == some (.reg .rbp) && w603.S0.reg .r12 == some (.reg .r12) &&
    w603.S0.reg .r13 == some (.reg .r13) && w603.S0.reg .r14 == some (.reg .r14) &&
    writesWithin w603.S0 [] && w603.S0.regions == [248] &&
    w603.S1.reg .rax == some (.reg .rbx) && w603.S1.reg .rbx == some (.load 0 72 8) &&
    w603.S1.reg .rbp == some (.lit 0) && w603.S1.reg .rsp == some (.ptr 0 40) &&
    w603.S1.reg .r14 == some (.lit 0) && w603.S1.reg .r15 == some (.lit 0) &&
    loadSym w603.S1.mem 0 48 8 == .load 0 108 4 && loadSym w603.S1.mem 0 56 8 == .reg .rbp &&
    loadSym w603.S1.mem 0 64 4 == .un .trunc .W32 (.reg .r14) && loadSym w603.S1.mem 0 84 4 ==
      .un .trunc .W32 (.reg .r13) && loadSym w603.S1.mem 0 160 8 == .reg .r12 &&
    writesWithin w603.S1 [(0, 48, 72), (0, 84, 88), (0, 160, 168)] && w603.S1.regions == [248] &&
    w603.S2.reg .rax == some (.load 0 112 8) && w603.S2.reg .rsp == some (.ptr 0 248) &&
    popsOk w603.S2 0 pushes32 && writesWithin w603.S2 [] && w603.S2.regions == [248]) = true := by
  decide +kernel

theorem w624_ok : (w624.S0.reg .rcx == some (.bin .add .W32 (.reg .r15) (.load 0 16 8)) &&
    w624.S0.reg .rdx == some (.reg .rbx) && w624.S0.reg .rsi == some (.load 0 56 8) &&
    w624.S0.reg .rdi == some (.ptr 0 72) && w624.S0.reg .rsp == some (.ptr 0 0) &&
    w624.S0.reg .r12 == some (.reg .rax) &&
    w624.S0.reg .r13 == some (.un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 1))) &&
    w624.S0.reg .rbx == some (.reg .rbx) && w624.S0.reg .rbp == some (.reg .rbp) &&
    w624.S0.reg .r14 == some (.reg .r14) && w624.S0.reg .r15 == some (.reg .r15) &&
    loadSym w624.S0.mem 0 0 8 == .retAddr && writesWithin w624.S0 [(0, 0, 8)] &&
    w624.S0.regions == [216]) = true := by
  decide +kernel

theorem w633_ok : (w633.S0.reg .rax == some (.reg .r12) && w633.S0.reg .rbp == some hiS &&
    w633.S0.reg .rsp == some (.ptr 0 8) && w633.S0.reg .r14 == some loS &&
    w633.S0.reg .r15 == some (.un .trunc .W32 (.reg .r13)) && w633.S0.reg .rbx == some (.reg .rbx) &&
    w633.S0.reg .r12 == some (.reg .r12) && w633.S0.reg .r13 == some (.reg .r13) &&
    writesWithin w633.S0 [] && w633.S0.regions == [216]) = true := by
  decide +kernel

theorem w651_ok : (w651.S0.reg .rbp == some (.load 0 24 8) && w651.S0.reg .rsp == some (.ptr 0 8) &&
    w651.S0.reg .r12 == some (.load 0 128 8) && w651.S0.reg .r13 == some lgS &&
    w651.S0.reg .r14 == some (.load 0 32 4) && writesWithin w651.S0 [] && w651.S0.regions == [216] &&
    w651.S1.reg .rbp == some (.load 0 24 8) && w651.S1.reg .rsp == some (.ptr 0 8) &&
    w651.S1.reg .r12 == some (.load 0 128 8) && w651.S1.reg .r13 == some (.load 0 52 4) &&
    w651.S1.reg .r14 == some (.load 0 32 4) && writesWithin w651.S1 [] && w651.S1.regions == [216]) = true := by
  decide +kernel

theorem w690_ok : (w690.S0.reg .rdi == some (.un .trunc .W32 (.reg .r13)) && w690.S0.reg .rsp == some (.ptr 0 0) &&
    w690.S0.reg .r12 == some (.bin .add .W64 (.un .trunc .W32 (.reg .r14)) (.reg .r12)) &&
    w690.S0.reg .rbp == some (.reg .rbp) && w690.S0.reg .rbx == some (.reg .rbx) &&
    w690.S0.reg .r13 == some (.reg .r13) && w690.S0.reg .r14 == some (.reg .r14) &&
    w690.S0.reg .r15 == some (.reg .r15) && loadSym w690.S0.mem 0 0 8 == .retAddr &&
    writesWithin w690.S0 [(0, 0, 8)] && w690.S0.regions == [216] &&
    w690.S1.reg .rsp == some (.ptr 0 8) && writesWithin w690.S1 [] && w690.S1.regions == [216]) = true := by
  decide +kernel

theorem w715_ok : (w715.S0.reg .rdi == some (.reg .rbp) && w715.S0.reg .rsi == some (.un .trunc .W32 (.reg .r12)) &&
    w715.S0.reg .rdx == some (.reg .rax) && w715.S0.reg .rcx == some (.lit 0) &&
    w715.S0.reg .rsp == some (.ptr 0 208) && popsOk w715.S0 0 pushes && writesWithin w715.S0 [] &&
    w715.S0.regions == [216]) = true := by
  decide +kernel

end

end X86.Pilot.AHxLc
