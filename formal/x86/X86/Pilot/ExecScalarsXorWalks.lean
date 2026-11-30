module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm's walks

Region 0 is the frame from its return slot (`ExecScalarsSet.SF`'s layout: a frame offset `o` at `o + 8`). `wX1`: the
arm (337) through the three cells' bound checks (`OutOfMemory`, 734, cuts) and the tag's test (`MUL`'s back-solve at
355, a cut) to the first `Mem::read` (back at 426); `wX2` to the second (back at 431); `wX3` to `Mem::put` (back at
756; `MUL`'s product at 435, a cut); `wX4` past the fault (812) to `bump_access_counts` (back at 864); `wX5` to the
row (869).
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The frame with its return slot, RSP at the frame. -/
def SF : SState := init [1752] [(.rsp, .ptr 0 8)]

sym_walk wX1 := run code jumps [734, 355] 337 SF
sym_walk wX2 := run code jumps [] 426 SF
sym_walk wX3 := run code jumps [435] 431 SF
sym_walk wX4 := run code jumps [812] 756 SF
sym_walk wX5 := run code jumps [869] 864 SF

/-- The cells: `fp + a`, `fp + b`, `fp + c` (`c` the high half of the record's word at 8, frame word 8). -/
def cA : Sym := .bin .add .W64 (.reg .rax) (.reg .rbp)
def cB : Sym := .bin .add .W64 (.reg .rbp) (.un .trunc .W32 (.reg .r12))
def cC : Sym := .bin .add .W64 (.reg .rbp) (.load 0 16 8)

/-- The first read's call: the cells at frame words 16 and 8 and in R12, the bytecode read at 48, the tag in R15. -/
theorem wX1_f3 : (wX1.S3.reg .rsp == some (.ptr 0 0) && wX1.S3.regions == [1752] &&
    writesWithin wX1.S3 [(0, 0, 8), (0, 16, 32), (0, 56, 64)] && loadSym wX1.S3.mem 0 56 8 == .reg .r11 &&
    loadSym wX1.S3.mem 0 24 8 == cA && loadSym wX1.S3.mem 0 16 8 == cC &&
    wX1.S3.reg .rdi == some (.ptr 0 280) && wX1.S3.reg .rbx == some (.ptr 0 280) && wX1.S3.reg .rsi == some cA &&
    wX1.S3.reg .r12 == some cB && wX1.S3.reg .r15 == some (.un .trunc .W32 (.reg .r10)) &&
    ([Reg64.r14].all fun q => wX1.S3.reg q == some (.reg q))) = true := by
  decide +kernel

/-- The second read's call: the first's word in RBP:R13. -/
theorem wX2_f0 : (wX2.S0.reg .rsp == some (.ptr 0 0) && wX2.S0.regions == [1752] &&
    writesWithin wX2.S0 [(0, 0, 8)] && wX2.S0.reg .rbp == some (.reg .rax) && wX2.S0.reg .r13 == some (.reg .rdx) &&
    wX2.S0.reg .rdi == some (.reg .rbx) && wX2.S0.reg .rsi == some (.un .trunc .W32 (.reg .r12)) &&
    ([Reg64.rbx, .r12, .r14, .r15].all fun q => wX2.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `put`'s call: the XOR of the two words, the third cell, the second cell at frame word 416. -/
theorem wX3_f0 : (wX3.S0.reg .rsp == some (.ptr 0 0) && wX3.S0.regions == [1752] &&
    writesWithin wX3.S0 [(0, 0, 8), (0, 424, 432)] && loadSym wX3.S0.mem 0 424 8 == .reg .r12 &&
    wX3.S0.reg .rdx == some (.bin .xor .W64 (.reg .rax) (.reg .rbp)) &&
    wX3.S0.reg .rcx == some (.bin .xor .W64 (.reg .rdx) (.reg .r13)) &&
    wX3.S0.reg .rdi == some (.ptr 0 280) && wX3.S0.reg .rbp == some (.ptr 0 280) &&
    wX3.S0.reg .rsi == some (.un .trunc .W32 (.load 0 16 8)) && wX3.S0.reg .r12 == some (.load 0 16 8) &&
    ([Reg64.r14, .r15].all fun q => wX3.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `bump_access_counts`' call: the three cells at frame offset 64, the row's counts at 520, the table in RBX. -/
theorem wX4_f1 : (wX4.S1.reg .rsp == some (.ptr 0 0) && wX4.S1.regions == [1752] &&
    writesWithin wX4.S1 [(0, 0, 8), (0, 72, 84)] && loadSym wX4.S1.mem 0 72 4 == .un .trunc .W32 (.load 0 24 8) &&
    loadSym wX4.S1.mem 0 76 4 == .un .trunc .W32 (.load 0 424 8) &&
    loadSym wX4.S1.mem 0 80 4 == .un .trunc .W32 (.reg .r12) &&
    wX4.S1.reg .rdi == some (.reg .rbp) && wX4.S1.reg .rsi == some (.ptr 0 72) &&
    wX4.S1.reg .rdx == some (.lit 3) && wX4.S1.reg .rcx == some (.ptr 0 528) &&
    wX4.S1.reg .rbx == some (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .r15)
      (.reg .r15)) (.lit 0))) (.lit 1) (.lit 0))) &&
    ([Reg64.rbp, .r12, .r14, .r15].all fun q => wX4.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- The row: the row's ends, the next `fp`. -/
theorem wX5_f0 : (wX5.S0.reg .rsp == some (.ptr 0 8) && wX5.S0.regions == [1752] && wX5.S0.mem.isEmpty &&
    wX5.S0.reg .rax == some (.ptr 0 532) && wX5.S0.reg .r15 == some (.ptr 0 544) &&
    wX5.S0.reg .rbp == some (.un .trunc .W32 (.reg .r14)) &&
    ([Reg64.rbx, .r12, .r13, .r14].all fun q => wX5.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wX5_f1 : writesWithin wX5.S0 [] = true := by decide +kernel

/-- The back-solve (355): the cells at frame words 16 and 8 and in R12, the bytecode read at 48, the tag in R15. -/
theorem wX1_f4 : (wX1.S4.reg .rsp == some (.ptr 0 8) && wX1.S4.regions == [1752] &&
    writesWithin wX1.S4 [(0, 16, 32), (0, 56, 64)] && loadSym wX1.S4.mem 0 56 8 == .reg .r11 &&
    loadSym wX1.S4.mem 0 24 8 == cA && loadSym wX1.S4.mem 0 16 8 == cC &&
    wX1.S4.reg .r12 == some cB && wX1.S4.reg .r15 == some (.un .trunc .W32 (.reg .r10)) &&
    ([Reg64.r14].all fun q => wX1.S4.reg q == some (.reg q))) = true := by
  decide +kernel

/-- The product's operands (435): the second cell at frame word 416, the second word's high half in RCX. -/
theorem wX3_f1 : (wX3.S1.reg .rsp == some (.ptr 0 8) && wX3.S1.regions == [1752] &&
    writesWithin wX3.S1 [(0, 424, 432)] && loadSym wX3.S1.mem 0 424 8 == .reg .r12 &&
    wX3.S1.reg .rcx == some (.reg .rdx) &&
    ([Reg64.rax, .rbp, .r12, .r13, .r14, .r15].all fun q => wX3.S1.reg q == some (.reg q))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsXor
