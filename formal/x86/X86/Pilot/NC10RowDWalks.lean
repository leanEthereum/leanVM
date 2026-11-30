module

public import X86.Pilot.NC10RowLoopWalks
public import X86.Pilot.NC10RowPre
public meta import X86.Pilot.NC10RowLoopWalks
public meta import X86.Pilot.NC10RowPre

/-!
# `New_call_10`'s row: the dispatch's, `KECCAK`'s and the reads loop's walks

The dispatch (`w217`: region 1 `program`, 2 `self`, 3 `prog[pc]`); `KECCAK` (`w232`: 1 `prog[pc]`, 2 and 3
`FREE_LIMB[in_odd]`'s words, 4 and 5 `KECCAK_CELLS[cell]`'s; `w248` and `w255`, `mem.word`'s page lookup: 1 `mem`, 2
the page; `w264`: 1 the cell, 2 the free limb's slot, to 272; `w272`, to `memcpy`); one read (`w335`: 1 the read's
entry, 2 `mem`; `w348`: the page; `w357`: 1 the cell, 2 the read's slots; `w357j`, `JUMP`'s last, also 3
`v[V_COND]`, to `F64::inv`; `w380`: 1 `w` and `b`'s slots). Region 0 is the frame `G`, RSP at offset 8.
-/

namespace X86.Pilot.NC10RowDWalks

open X86.Sym X86.Code.F.New_call_10 X86.Pilot.NC10StageWalks X86.Pilot.NC10RowWalks X86.Pilot.NC10RowPre

@[expose] public section

/-- The cuts of these walks. -/
def dcuts : List Nat := [232, 248, 255, 264, 335, 348, 357, 393]

/-- `prog[pc]`'s address, `prog`'s pointer plus `40 pc`. -/
abbrev opS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdi)
  (.lit 4))) (.lit 3))
/-- `16 in_odd` and `16 cell`, the anonymous tables' offsets. -/
abbrev oddS : Sym := .bin .shl .W32 (.un (.zext .W8) .W32 (.load 1 2 1)) (.lit 4)
abbrev kcS : Sym := .bin .shl .W64 (.load 2 0 8) (.lit 4)
/-- A page's entry: `mem`'s pages plus `24 q` (32-bit). -/
abbrev pgS (r : Reg64) : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W32 (.bin .add .W64 (.reg r) (.bin .mul .W64
  (.reg r) (.lit 2))) (.lit 3))
/-- A read's slot, `r13 + 8 r8`. -/
abbrev slS : Sym := .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r8) (.lit 8))
/-- A label's address, as `movl` loads it. -/
abbrev labS (n : String) : Sym := .un .trunc .W32 (.label (anL n))

def S217 : SState := (((init [392, 128, 40, 40] [(.rsp, .ptr 0 8)]).withAlias (.reg .r10) 1 0).withAlias
  (.load 0 8 8) 2 0).withAlias opS 3 0
def S232 : SState := (((((init [392, 40, 8, 1, 8, 4] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdi) 1 0).withAlias
  (.bin .add .W64 oddS (.label (anL "36"))) 2 0).withAlias
  (.bin .add .W64 oddS (.bin .add .W64 (.label (anL "36")) (.lit 8))) 3 0).withAlias
  (.bin .add .W64 kcS (.label (anL "34"))) 4 0).withAlias (.bin .add .W64 kcS
    (.bin .add .W64 (.label (anL "34")) (.lit 8))) 5 0
def S248 : SState := (init [392, 24] [(.rsp, .ptr 0 8)] [] [(.reg .rdi, 6)]).withAlias (.reg .rsi) 1 0
def S255 : SState := ((init [392, 24, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rsi) 1 0).withAlias (pgS .rdi) 2 0
def S264 : SState := ((init [392, 16, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdx) 1 0).withAlias (.reg .r13) 2 (-112)
def S272 : SState := init [392] [(.rsp, .ptr 0 8)]
def S335 : SState := ((init [392, 17, 24] [(.rsp, .ptr 0 8)] [] [(.load 1 0 8, 3)]).withAlias (.reg .rdi) 1 0).withAlias
  (.reg .rsi) 2 0
def S348 : SState := ((init [392, 24, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rsi) 1 0).withAlias (pgS .r11) 2 0
def S357 : SState := ((init [392, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias slS 2 0
def S357j : SState := (((init [392, 16, 16, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias slS 2
  0).withAlias (.reg .r13) 3 (-40)
def S380 : SState := (init [392, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 (-96)

sym_walk w217 := run code jumps dcuts 217 S217
sym_walk w232 := run code jumps dcuts 232 S232
sym_walk w248 := run code jumps dcuts 248 S248
sym_walk w255 := run code jumps dcuts 255 S255
sym_walk w264 := run code jumps (dcuts ++ [272]) 264 S264
sym_walk w272 := run code jumps dcuts 272 S272
sym_walk w335 := run code jumps dcuts 335 S335
sym_walk w348 := run code jumps dcuts 348 S348
sym_walk w357 := run code jumps dcuts 357 S357
sym_walk w357j := run code jumps dcuts 357 S357j
sym_walk w380 := run code jumps dcuts 380 S380

/-- `w335`'s cell: `fp + offsets[o]` on 32 bits; its page. -/
abbrev cellS : Sym := .bin .add .W32 (.reg .rax) (.loadx 0 276 (.bin .mul .W64 (.load 1 0 8) (.lit 4)) 4)
/-- `w248`'s cell: `fp + step + offsets[o]` on 32 bits. -/
abbrev cellK : Sym := .bin .add .W32 (.loadx 0 276 (.bin .mul .W64 (.reg .rdi) (.lit 4)) 4) (.reg .rax)
/-- A cell's address in its page: the page's cells plus `24 (x mod 2^16)`. -/
abbrev inS (r : Reg64) : Sym := .bin .add .W64 (.load 2 8 8) (.bin .shl .W32 (.bin .add .W64 (.un (.zext .W16) .W32
  (.reg r)) (.bin .mul .W64 (.un (.zext .W16) .W32 (.reg r)) (.lit 2))) (.lit 3))
/-- The free limb: the cell's high word if `high`. -/
abbrev limbS : Sym := .ite (.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 1)) (.lit 0)) (.load 1 0 8) (.load 1 8 8)
/-- `b = [c ≠ 0]`, as `setne` leaves it. -/
abbrev bS : Sym := .bin .merge .W8 (.lit 0) (.un .trunc .W8 (.bin .merge .W8 (.reg .rdx) (.ite (.not (.cmp .eq .W64
  (.bin .and .W64 (.reg .rbp) (.reg .rbp)) (.lit 0))) (.lit 1) (.lit 0))))

theorem w217_ok : (keeps w217.S1 [.r13, .r14] && w217.S1.reg .rbx == some (.load 0 224 8) &&
    w217.S1.reg .rbp == some (.load 0 32 8) && w217.S1.reg .r12 == some (.load 0 40 8) &&
    w217.S1.reg .rsp == some (.ptr 0 8) && w217.S1.mem == [] && w217.S1.regions == [392, 128, 40, 40] &&
    keeps w217.S4 [.rax, .rcx, .r13, .r14] && w217.S4.reg .rbx == some (.load 0 224 8) &&
    w217.S4.reg .rbp == some (.load 0 32 8) && w217.S4.reg .r12 == some (.load 0 40 8) &&
    w217.S4.reg .rsi == some (.load 2 8 8) && w217.S4.reg .rdi == some (labS "38") &&
    w217.S4.reg .rdx == some (.bin .add .W64 (labS "38") (.lit 72)) && w217.S4.reg .rsp == some (.ptr 0 8) &&
    loadSym w217.S4.mem 0 276 4 == .un (.bytes 0 4) .W64 (.load 3 4 8) &&
    loadSym w217.S4.mem 0 280 4 == .un (.bytes 4 4) .W64 (.load 3 4 8) &&
    loadSym w217.S4.mem 0 284 4 == .load 3 12 4 && writesWithin w217.S4 [(0, 276, 288)] &&
    w217.S4.regions == [392, 128, 40, 40] &&
    keeps w217.S5 [.rax, .rcx, .r13, .r14] && w217.S5.reg .rbx == some (.load 0 224 8) &&
    w217.S5.reg .rbp == some (.load 0 32 8) && w217.S5.reg .r12 == some (.load 0 40 8) &&
    w217.S5.reg .rsi == some (.load 2 8 8) && w217.S5.reg .rdi == some (labS "39") &&
    w217.S5.reg .rdx == some (.bin .add .W64 (labS "39") (.lit 48)) && w217.S5.reg .rsp == some (.ptr 0 8) &&
    loadSym w217.S5.mem 0 276 4 == .un (.bytes 0 4) .W64 (.load 3 4 8) &&
    loadSym w217.S5.mem 0 280 4 == .un (.bytes 4 4) .W64 (.load 3 4 8) &&
    loadSym w217.S5.mem 0 284 4 == .load 3 12 4 && writesWithin w217.S5 [(0, 276, 288)] &&
    w217.S5.regions == [392, 128, 40, 40] &&
    keeps w217.S6 [.rax, .rcx, .r13, .r14] && w217.S6.reg .rbx == some (.load 0 224 8) &&
    w217.S6.reg .rbp == some (.load 0 32 8) && w217.S6.reg .r12 == some (.load 0 40 8) &&
    w217.S6.reg .rsi == some (.load 2 8 8) && w217.S6.reg .rdi == some (labS "37") &&
    w217.S6.reg .rdx == some (.bin .add .W64 (labS "37") (.lit 48)) && w217.S6.reg .rsp == some (.ptr 0 8) &&
    loadSym w217.S6.mem 0 276 4 == .un (.bytes 0 4) .W64 (.load 3 4 8) &&
    loadSym w217.S6.mem 0 280 4 == .un (.bytes 4 4) .W64 (.load 3 4 8) &&
    loadSym w217.S6.mem 0 284 4 == .load 3 12 4 && writesWithin w217.S6 [(0, 276, 288)] &&
    w217.S6.regions == [392, 128, 40, 40] &&
    keeps w217.S7 [.rax, .rcx, .r13, .r14] && w217.S7.reg .rbx == some (.load 0 224 8) &&
    w217.S7.reg .rbp == some (.load 0 32 8) && w217.S7.reg .r12 == some (.load 0 40 8) &&
    w217.S7.reg .rsi == some (.load 2 8 8) && w217.S7.reg .rdi == some opS && w217.S7.reg .rsp == some (.ptr 0 8) &&
    w217.S7.mem == [] && w217.S7.regions == [392, 128, 40, 40]) = true := by
  decide +kernel

theorem w232_ok : (keeps w232.S1 [.rbx, .rsi, .rbp, .r12, .r13, .r14] && w232.S1.reg .rdi == some (.load 4 0 8) &&
    w232.S1.reg .rax == some (.bin .add .W32 (.load 5 0 4) (.reg .rax)) &&
    w232.S1.reg .rcx == some (.bin .merge .W8 oddS (.un .trunc .W8 (.load 3 0 1))) &&
    w232.S1.reg .rsp == some (.ptr 0 8) && loadSym w232.S1.mem 0 276 4 == .un (.bytes 0 4) .W64 (.load 1 4 8) &&
    loadSym w232.S1.mem 0 296 4 == .un (.bytes 4 4) .W64 (.load 1 20 8) && writesWithin w232.S1 [(0, 276, 311)] &&
    w232.S1.regions == [392, 40, 8, 1, 8, 4]) = true := by
  decide +kernel

theorem w248_ok : (keeps w248.S0 [.rbx, .rcx, .rsi, .rbp, .r12, .r13, .r14] && w248.S0.reg .rax == some cellK &&
    w248.S0.reg .rdx == some (labS "33") && w248.S0.reg .rdi == some (.bin .shr .W32 cellK (.lit 16)) &&
    w248.S0.reg .r8 == some (.load 0 232 8) && w248.S0.reg .rsp == some (.ptr 0 8) && w248.S0.mem == [] &&
    w248.S0.regions == [392, 24]) = true := by
  decide +kernel

theorem w255_ok : (keeps w255.S1 [.rbx, .rcx, .rsi, .rbp, .r8, .r12, .r13, .r14] &&
    w255.S1.reg .rdx == some (inS .rax) && w255.S1.reg .rsp == some (.ptr 0 8) && w255.S1.mem == [] &&
    w255.S1.regions == [392, 24, 24]) = true := by
  decide +kernel

theorem w264_ok : (
    keeps w264.S1 [.rcx, .rdx, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w264.S1.reg .rsp == some (.ptr 0 8) && loadSym w264.S1.mem 2 0 8 == limbS &&
    writesWithin w264.S1 [(2, 0, 8)] && w264.S1.regions == [392, 16, 8]) = true := by
  decide +kernel

theorem w272_ok : (keeps w272.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w272.S2.reg .rdx == some (.lit 200) &&
    w272.S2.reg .rsi == some (.bin .add .W64 (.load 0 184 8) (.bin .mul .W64 (.reg .r8) (.lit 200))) &&
    w272.S2.reg .rdi == some (.bin .add .W64 (.reg .r13) (.lit 120)) && w272.S2.reg .rsp == some (.ptr 0 0) &&
    loadSym w272.S2.mem 0 0 8 == .retAddr && writesWithin w272.S2 [(0, 0, 8)] && w272.S2.regions == [392]) = true := by
  decide +kernel

theorem w335_ok : (keeps w335.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbx, .rbp, .r12, .r13, .r14] &&
    w335.S1.reg .r8 == some (.load 1 8 8) &&
    w335.S1.reg .r9 == some (.bin .merge .W8 (.reg .r9) (.un .trunc .W8 (.load 1 16 1))) &&
    w335.S1.reg .r10 == some cellS && w335.S1.reg .r11 == some (.bin .shr .W32 cellS (.lit 16)) &&
    w335.S1.reg .r15 == some (labS "33") && w335.S1.reg .rsp == some (.ptr 0 8) && w335.S1.mem == [] &&
    w335.S1.regions == [392, 17, 24]) = true := by
  decide +kernel

theorem w348_ok : (keeps w348.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbx, .rbp, .r8, .r9, .r12, .r13, .r14] &&
    w348.S1.reg .r15 == some (inS .r10) && w348.S1.reg .rsp == some (.ptr 0 8) && w348.S1.mem == [] &&
    w348.S1.regions == [392, 24, 24]) = true := by
  decide +kernel

theorem w357_ok : (keeps w357.S1 [.rax, .rcx, .rdx, .rsi, .rbx, .rbp, .r12, .r13, .r14] &&
    w357.S1.reg .rdi == some (.bin .add .W64 (.lit 24) (.reg .rdi)) && w357.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w357.S1.mem 2 0 8 == .load 1 0 8 && writesWithin w357.S1 [(2, 0, 8)] &&
    w357.S1.regions == [392, 16, 16] &&
    keeps w357.S2 [.rax, .rcx, .rdx, .rsi, .rbx, .rbp, .r13, .r14] &&
    w357.S2.reg .r12 == some (.load 0 40 8) && w357.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w357.S2.mem 2 0 8 == .load 1 0 8 && writesWithin w357.S2 [(2, 0, 8)] &&
    w357.S2.regions == [392, 16, 16] &&
    keeps w357.S5 [.rax, .rcx, .rdx, .rsi, .rbx, .rbp, .r12, .r13, .r14] &&
    w357.S5.reg .rdi == some (.bin .add .W64 (.lit 24) (.reg .rdi)) && w357.S5.reg .rsp == some (.ptr 0 8) &&
    loadSym w357.S5.mem 2 0 8 == .load 1 0 8 && loadSym w357.S5.mem 2 8 8 == .load 1 8 8 &&
    writesWithin w357.S5 [(2, 0, 16)] && w357.S5.regions == [392, 16, 16] &&
    keeps w357.S6 [.rax, .rcx, .rdx, .rsi, .rbx, .rbp, .r13, .r14] &&
    w357.S6.reg .r12 == some (.load 0 40 8) && w357.S6.reg .rsp == some (.ptr 0 8) &&
    loadSym w357.S6.mem 2 0 8 == .load 1 0 8 && loadSym w357.S6.mem 2 8 8 == .load 1 8 8 &&
    writesWithin w357.S6 [(2, 0, 16)] && w357.S6.regions == [392, 16, 16]) = true := by
  decide +kernel

theorem w357j_ok : (keeps w357j.S4 [.rax, .rcx, .rbx, .r12, .r13, .r14] && w357j.S4.reg .rdi == some (.load 3 0 8) &&
    w357j.S4.reg .rbp == some (.load 3 0 8) && w357j.S4.reg .rsp == some (.ptr 0 0) &&
    loadSym w357j.S4.mem 0 0 8 == .retAddr && loadSym w357j.S4.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w357j.S4 [(0, 0, 8), (2, 0, 8)] && w357j.S4.regions == [392, 16, 16, 8]) = true := by
  decide +kernel

theorem w380_ok : (keeps w380.S2 [.rbx, .r13, .r14] && w380.S2.reg .rbp == some (.load 0 32 8) &&
    w380.S2.reg .r12 == some (.load 0 40 8) && w380.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w380.S2.mem 1 0 8 == .reg .rax && loadSym w380.S2.mem 1 8 8 == bS && writesWithin w380.S2 [(1, 0, 16)] &&
    w380.S2.regions == [392, 16]) = true := by
  decide +kernel

end

end X86.Pilot.NC10RowDWalks
