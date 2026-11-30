module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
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

open X86 X86.Sym X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

/-- The frame with its return slot, RSP at the frame. -/
def SF : SState := init [1752] [(.rsp, .ptr 0 8)]

sym_walk wX1 := run code jumps [734, 355] 337 SF
sym_walk wX2 := run code jumps [] 426 SF
sym_walk wX3 := run code jumps [435] 431 SF
/-- The cells: `fp + a`, `fp + b`, `fp + c` (`c` the high half of the record's word at 8, frame word 8). -/
def cA : Sym := .bin .add .W64 (.reg .rax) (.reg .rbp)
def cB : Sym := .bin .add .W64 (.reg .rbp) (.un .trunc .W32 (.reg .r12))
def cC : Sym := .bin .add .W64 (.reg .rbp) (.load 0 16 8)

end

end X86.Pilot.ExecScalarsXor
