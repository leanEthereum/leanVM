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

open X86.Sym X86.Code.F.New_call_f142c997 X86.Pilot.NC10StageWalks X86.Pilot.NC10RowWalks X86.Pilot.NC10RowPre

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

end

end X86.Pilot.NC10RowDWalks
