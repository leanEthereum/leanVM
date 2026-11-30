module

public import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve's walks

Region 0 is the frame from its return slot (`SF`: a frame offset `o` at `o + 8`; the cell `Mem::cell` copies at frame
offset 64, its state byte at 84). `wB1`: from 355 to `cell(c)`. `wB2`: `c` unwritten (420, a cut) or `cell(a)`.
`wB3`: the state byte of `a` in RBX's low byte and its being written in RBP's, then `cell(b)`. `wB4`: equal
written-ness (420), `b` the known one (909, a cut) or `cell(a)` again. `wB5`: `cell(b)` from 909. `wB6` (from `a`'s
cell) and `wB7` (from `b`'s): a known zero (921, a cut) or `cell(c)`, the target (`u32`, frame offset 436) and the
known word's high half (488) saved, its low half in RBX. `wB8`: `F128::inv` of the known word. `wB9`: `field::mul` of
`c`'s word by the inverse. `wB10`: `put(target, product)`. `wB11`: the fault (812, a cut) or the end (420).
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

sym_walk wB1 := run code jumps [] 355 SF
sym_walk wB2 := run code jumps [420] 361 SF
sym_walk wB3 := run code jumps [] 369 SF
sym_walk wB4 := run code jumps [420, 909] 377 SF
sym_walk wB5 := run code jumps [] 909 SF
sym_walk wB6 := run code jumps [921] 389 SF
sym_walk wB7 := run code jumps [921] 915 SF
sym_walk wB8 := run code jumps [] 403 SF
sym_walk wB9 := run code jumps [] 408 SF
sym_walk wB10 := run code jumps [] 413 SF
sym_walk wB11 := run code jumps [812, 420] 418 SF

/-- The state byte at frame offset 84. -/
def stB : Sym := .un .trunc .W8 (.load 0 92 1)

/-- `cell(c)`'s call. -/
theorem wB1_f0 : (wB1.S0.reg .rsp == some (.ptr 0 0) && wB1.S0.regions == [1752] && writesWithin wB1.S0 [(0, 0, 8)] &&
    wB1.S0.reg .rsi == some (.load 0 288 8) && wB1.S0.reg .rdx == some (.load 0 296 8) &&
    wB1.S0.reg .rcx == some (.load 0 16 8) &&
    wB1.S0.reg .rdi == some (.ptr 0 72) &&
    ([Reg64.r12, .r14, .r15].all fun q => wB1.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `c` unwritten: the end. -/
theorem wB2_f0 : (wB2.S0.reg .rsp == some (.ptr 0 8) && wB2.S0.regions == [1752] && writesWithin wB2.S0 [] &&
    ([Reg64.r12, .r14, .r15].all fun q => wB2.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `cell(a)`'s call. -/
theorem wB2_f1 : (wB2.S1.reg .rsp == some (.ptr 0 0) && wB2.S1.regions == [1752] && writesWithin wB2.S1 [(0, 0, 8)] &&
    wB2.S1.reg .rsi == some (.load 0 288 8) && wB2.S1.reg .rdx == some (.load 0 296 8) &&
    wB2.S1.reg .rcx == some (.load 0 24 8) &&
    wB2.S1.reg .rdi == some (.ptr 0 72) && wB2.S1.reg .r13 == some (.ptr 0 72) &&
    ([Reg64.r12, .r14, .r15].all fun q => wB2.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `cell(b)`'s call: `a`'s state byte in RBX's low byte, its being written in RBP's. -/
theorem wB3_f0 : (wB3.S0.reg .rsp == some (.ptr 0 0) && wB3.S0.regions == [1752] && writesWithin wB3.S0 [(0, 0, 8)] &&
    wB3.S0.reg .rsi == some (.load 0 288 8) && wB3.S0.reg .rdx == some (.load 0 296 8) &&
    wB3.S0.reg .rcx == some (.un .trunc .W32 (.reg .r12)) &&
    wB3.S0.reg .rdi == some (.reg .r13) && wB3.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) stB) &&
    wB3.S0.reg .rbp == some (.bin .merge .W8 (.reg .rbp)
      (.ite (.cmp .eq .W8 (.bin .merge .W8 (.reg .rbx) stB) (.lit 2)) (.lit 1) (.lit 0))) &&
    ([Reg64.r12, .r13, .r14, .r15].all fun q => wB3.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- Equal written-ness: the end. -/
theorem wB4_f0 : (wB4.S0.reg .rsp == some (.ptr 0 8) && wB4.S0.regions == [1752] && writesWithin wB4.S0 [] &&
    ([Reg64.r12, .r14, .r15].all fun q => wB4.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `b` the known one: 909. -/
theorem wB4_f1 : (wB4.S1.reg .rsp == some (.ptr 0 8) && wB4.S1.regions == [1752] && writesWithin wB4.S1 [] &&
    ([Reg64.r12, .r14, .r15].all fun q => wB4.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `a` the known one: `cell(a)`'s call. -/
theorem wB4_f2 : (wB4.S2.reg .rsp == some (.ptr 0 0) && wB4.S2.regions == [1752] && writesWithin wB4.S2 [(0, 0, 8)] &&
    wB4.S2.reg .rsi == some (.load 0 288 8) && wB4.S2.reg .rdx == some (.load 0 296 8) &&
    wB4.S2.reg .rcx == some (.load 0 24 8) &&
    wB4.S2.reg .rdi == some (.ptr 0 72) && wB4.S2.reg .r13 == some (.ptr 0 72) &&
    ([Reg64.r12, .r14, .r15].all fun q => wB4.S2.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `cell(b)`'s call from 909. -/
theorem wB5_f0 : (wB5.S0.reg .rsp == some (.ptr 0 0) && wB5.S0.regions == [1752] && writesWithin wB5.S0 [(0, 0, 8)] &&
    wB5.S0.reg .rsi == some (.load 0 288 8) && wB5.S0.reg .rdx == some (.load 0 296 8) &&
    wB5.S0.reg .rcx == some (.un .trunc .W32 (.reg .r12)) &&
    wB5.S0.reg .rdi == some (.ptr 0 72) && wB5.S0.reg .r13 == some (.ptr 0 72) &&
    ([Reg64.r12, .r14, .r15].all fun q => wB5.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `cell(c)`'s call after `a`'s word: the target `b`, the known word's halves in RBX and at 488. -/
theorem wB6_f1 : (wB6.S1.reg .rsp == some (.ptr 0 0) && wB6.S1.regions == [1752] &&
    writesWithin wB6.S1 [(0, 0, 8), (0, 444, 448), (0, 496, 504)] &&
    wB6.S1.reg .rsi == some (.load 0 288 8) && wB6.S1.reg .rdx == some (.load 0 296 8) &&
    wB6.S1.reg .rcx == some (.load 0 16 8) &&
    wB6.S1.reg .rdi == some (.reg .r13) && wB6.S1.reg .rbx == some (.load 0 72 8) &&
    loadSym wB6.S1.mem 0 444 4 == .un .trunc .W32 (.reg .r12) && loadSym wB6.S1.mem 0 496 8 == .load 0 80 8 &&
    ([Reg64.r12, .r13, .r14, .r15].all fun q => wB6.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `cell(c)`'s call after `b`'s word: the target `a`. -/
theorem wB7_f0 : (wB7.S0.reg .rsp == some (.ptr 0 0) && wB7.S0.regions == [1752] &&
    writesWithin wB7.S0 [(0, 0, 8), (0, 444, 448), (0, 496, 504)] &&
    wB7.S0.reg .rsi == some (.load 0 288 8) && wB7.S0.reg .rdx == some (.load 0 296 8) &&
    wB7.S0.reg .rcx == some (.load 0 16 8) &&
    wB7.S0.reg .rdi == some (.reg .r13) && wB7.S0.reg .rbx == some (.load 0 72 8) &&
    loadSym wB7.S0.mem 0 444 4 == .un .trunc .W32 (.load 0 24 8) && loadSym wB7.S0.mem 0 496 8 == .load 0 80 8 &&
    ([Reg64.r12, .r13, .r14, .r15].all fun q => wB7.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `F128::inv`'s call: the known word; `c`'s word in R13:RBP. -/
theorem wB8_f0 : (wB8.S0.reg .rsp == some (.ptr 0 0) && wB8.S0.regions == [1752] && writesWithin wB8.S0 [(0, 0, 8)] &&
    wB8.S0.reg .rdi == some (.reg .rbx) && wB8.S0.reg .rsi == some (.load 0 496 8) &&
    wB8.S0.reg .r13 == some (.load 0 72 8) && wB8.S0.reg .rbp == some (.load 0 80 8) &&
    ([Reg64.r12, .r14, .r15].all fun q => wB8.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `field::mul`'s call. -/
theorem wB9_f0 : (wB9.S0.reg .rsp == some (.ptr 0 0) && wB9.S0.regions == [1752] && writesWithin wB9.S0 [(0, 0, 8)] &&
    wB9.S0.reg .rdi == some (.reg .r13) && wB9.S0.reg .rsi == some (.reg .rbp) &&
    wB9.S0.reg .rdx == some (.reg .rax) && wB9.S0.reg .rcx == some (.reg .rdx) &&
    ([Reg64.r12, .r14, .r15].all fun q => wB9.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `put`'s call: the target, the product. -/
theorem wB10_f0 : (wB10.S0.reg .rsp == some (.ptr 0 0) && wB10.S0.regions == [1752] &&
    writesWithin wB10.S0 [(0, 0, 8)] &&
    wB10.S0.reg .rdi == some (.ptr 0 280) && wB10.S0.reg .rsi == some (.load 0 444 4) &&
    wB10.S0.reg .rdx == some (.reg .rax) && wB10.S0.reg .rcx == some (.reg .rdx) &&
    ([Reg64.r12, .r14, .r15].all fun q => wB10.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- After `put`: the fault or the end. -/
theorem wB11_f0 : (wB11.S0.reg .rsp == some (.ptr 0 8) && wB11.S0.regions == [1752] && writesWithin wB11.S0 [] &&
    ([Reg64.r12, .r14, .r15].all fun q => wB11.S0.reg q == some (.reg q))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsXor
