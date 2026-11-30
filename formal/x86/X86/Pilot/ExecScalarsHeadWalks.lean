module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the head's walk

From the loop head (directive 261) to the first hint's call (279) or, with no hints at `pc`, the hints done (291).
Region 0 is the frame (`ExecScalarsCuts.Fr`, RSP at its base, 1744 bytes to the return address's end); region 1 the
hints table's entry at `pc` (16 bytes: the slice's pointer and length), at the alias `rbp + (edx << 4)`. The leaves:
`HaltOutsideMain` (1181, a cut), `StepLimit` (1188, a cut), the `ud2` of the table's bounds check, the hints done,
the first hint's call.
-/

namespace X86.Pilot.ExecScalarsHead

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The table entry's address. -/
def tS : Sym := .bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.un .trunc .W32 (.reg .rdx)) (.lit 4))

/-- At the head. -/
def SH : SState := (init [1744, 16] [(.rsp, .ptr 0 0)]).withAlias tS 1 0

sym_walk wH := run code jumps [279, 291, 1181, 1188] 261 SH

/-- `pc` (`edx`) and its table offset. -/
def pcS : Sym := .un .trunc .W32 (.reg .rdx)

/-- Every leaf: RSP kept, only frame words 424 (`pc`) and 504 (`steps`) written. -/
def wrOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1744, 16] && writesWithin S [(0, 424, 432), (0, 504, 512)] &&
    loadSym S.mem 0 424 8 == .reg .rdx && loadSym S.mem 0 504 8 == .reg .r12

theorem wH_ok2 : wrOk wH.S2 = true := by decide +kernel

theorem wH_ok3 : (wrOk wH.S3 && wH.S3.reg .rbx == some pcS && wH.S3.reg .r14 == some (.reg .r14)) = true := by
  decide +kernel

theorem wH_ok4 : (wrOk wH.S4 && wH.S4.reg .rbx == some pcS && wH.S4.reg .r14 == some (.reg .r14) &&
    wH.S4.reg .r15 == some (.load 1 0 8) &&
    wH.S4.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.load 1 8 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 1 8 8) (.lit 3)) (.lit 4)))) = true := by
  decide +kernel

/-- The hints done: RSP, regions, the frame's writes, `pc` at 424, `steps` at 504, RBX `pc`, R14 kept. -/
theorem wH_f3 : (wH.S3.reg .rsp == some (.ptr 0 0) && wH.S3.regions == [1744, 16] &&
    writesWithin wH.S3 [(0, 424, 432), (0, 504, 512)] && loadSym wH.S3.mem 0 424 8 == .reg .rdx &&
    loadSym wH.S3.mem 0 504 8 == .reg .r12 && wH.S3.reg .rbx == some pcS && wH.S3.reg .r14 == some (.reg .r14)) =
    true := by
  decide +kernel

/-- The first hint's call: as `wH_f3`, R15 the slice's pointer, R12 `40` times its length. -/
theorem wH_f4 : (wH.S4.reg .rsp == some (.ptr 0 0) && wH.S4.regions == [1744, 16] &&
    writesWithin wH.S4 [(0, 424, 432), (0, 504, 512)] && loadSym wH.S4.mem 0 424 8 == .reg .rdx &&
    loadSym wH.S4.mem 0 504 8 == .reg .r12 && wH.S4.reg .rbx == some pcS && wH.S4.reg .r14 == some (.reg .r14) &&
    wH.S4.reg .r15 == some (.load 1 0 8) &&
    wH.S4.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.load 1 8 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 1 8 8) (.lit 3)) (.lit 4)))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsHead
