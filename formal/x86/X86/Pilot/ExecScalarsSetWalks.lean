module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `SET` arm's walks

Region 0 is the frame from its return slot: `Fr - 8` to the return address's end (1752 bytes, RSP at offset 8, a
frame offset `o` at `o + 8`). `wS1`: the arm (517) to `Mem::put`'s call (back at 528), the cell's bound check's
`OutOfMemory` (734) a cut; `wS2`: from `put`'s return to `bump_access_counts`' call (back at 536), the fault (812) a
cut; `wS3`: from `bump_access_counts`' return to the row (869).
-/

namespace X86.Pilot.ExecScalarsSet

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The frame with its return slot, RSP at the frame. -/
def SF : SState := init [1752] [(.rsp, .ptr 0 8)]

sym_walk wS1 := run code jumps [734] 517 SF
sym_walk wS2 := run code jumps [812] 528 SF
sym_walk wS3 := run code jumps [869] 536 SF

/-- The cell: `fp + o`. -/
def cS : Sym := .bin .add .W64 (.reg .rax) (.reg .rbp)

/-- `put`'s call: the bytecode read at frame offset 48, `&Mem` in RDI and RBX, the cell, the value. -/
theorem wS1_f1 : (wS1.S1.reg .rsp == some (.ptr 0 0) && wS1.S1.regions == [1752] &&
    writesWithin wS1.S1 [(0, 0, 8), (0, 56, 64)] && loadSym wS1.S1.mem 0 56 8 == .reg .r11 &&
    wS1.S1.reg .rdi == some (.ptr 0 280) && wS1.S1.reg .rbx == some (.ptr 0 280) &&
    wS1.S1.reg .rdx == some (.reg .r12) && wS1.S1.reg .rsi == some (.un .trunc .W32 cS) &&
    wS1.S1.reg .rbp == some cS && wS1.S1.reg .rcx == some (.reg .rcx) &&
    ([Reg64.r12, .r13, .r14, .r15].all fun q => wS1.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- `bump_access_counts`' call: the cell at frame offset 64, the row's count slot at 520. -/
theorem wS2_f1 : (wS2.S1.reg .rsp == some (.ptr 0 0) && wS2.S1.regions == [1752] &&
    writesWithin wS2.S1 [(0, 0, 8), (0, 72, 76)] && loadSym wS2.S1.mem 0 72 4 == .un .trunc .W32 (.reg .rbp) &&
    wS2.S1.reg .rdi == some (.reg .rbx) && wS2.S1.reg .rsi == some (.ptr 0 72) &&
    wS2.S1.reg .rdx == some (.lit 1) && wS2.S1.reg .rcx == some (.ptr 0 528) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wS2.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- The row: table 2, the row's ends, the next `fp`. -/
theorem wS3_f0 : (wS3.S0.reg .rsp == some (.ptr 0 8) && wS3.S0.regions == [1752] && wS3.S0.mem.isEmpty &&
    wS3.S0.reg .rax == some (.ptr 0 524) && wS3.S0.reg .r15 == some (.ptr 0 536) &&
    wS3.S0.reg .rbx == some (.lit 2) && wS3.S0.reg .rbp == some (.un .trunc .W32 (.reg .r14)) &&
    ([Reg64.r12, .r13, .r14].all fun q => wS3.S0.reg q == some (.reg q))) = true := by
  decide +kernel

/-- The row's walk writes nothing. -/
theorem wS3_f1 : writesWithin wS3.S0 [] = true := by decide +kernel

end

end X86.Pilot.ExecScalarsSet
