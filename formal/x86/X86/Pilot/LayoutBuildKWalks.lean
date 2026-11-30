module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public import X86.Code.F.New_call_10
public meta import X86.Code.F.Layout_build
public meta import X86.Code.F.New_call_10
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of a turn's column loop (directive 449)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`). `wK0` from 449, no alias (the head
cursor may be null and the tail cursor one past the slice): the chain's next window entry into RDX (head: RDX on,
`80 = RDX + 16`; tail: RDX the tail cursor, `48 = R14 + 16`, `80 = 0`), to 465, or the fill's `dispatch` at the
slice's end (`S0`); `wK1` from 465, region 1 the window entry: its length against the height, its pointer into RBP,
to the tasks' loop (472).
-/

namespace X86.Pilot.LayoutBuildKWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SK0 : SState := init [760] [(.rsp, .ptr 0 8)]
def SK1 : SState := (init [760, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdx) 1 0
sym_walk wK0 := run code jumps [465] 449 SK0
sym_walk wK1 := run code jumps [472] 465 SK1

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wK0_ok : (csOk wK0.S0 && keeps wK0.S0 [.rcx, .r8, .r9, .r10, .r11] &&
    wK0.S0.reg .rax == some (.ptr 0 400) && wK0.S0.reg .rdx == some (.ptr 0 272) &&
    wK0.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_10.sym)) &&
    wK0.S0.reg .rdi == some (.load 0 544 8) && wK0.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym wK0.S0.mem 0 0 8 == .retAddr && loadSym wK0.S0.mem 0 368 8 == .load 0 544 8 &&
    loadSym wK0.S0.mem 0 360 8 == .load 0 544 8 && loadSym wK0.S0.mem 0 352 8 == .lit 1 &&
    loadSym wK0.S0.mem 0 344 8 == .reg .r12 && loadSym wK0.S0.mem 0 336 8 == .ptr 0 400 &&
    loadSym wK0.S0.mem 0 328 8 == .ptr 0 256 && loadSym wK0.S0.mem 0 320 8 == .ptr 0 248 &&
    loadSym wK0.S0.mem 0 312 8 == .reg .r15 && loadSym wK0.S0.mem 0 304 8 == .load 0 48 8 &&
    loadSym wK0.S0.mem 0 296 8 == .ptr 0 128 && loadSym wK0.S0.mem 0 288 8 == .ptr 0 664 &&
    loadSym wK0.S0.mem 0 280 8 == .ptr 0 112 && loadSym wK0.S0.mem 0 272 8 == .ptr 0 440 &&
    writesWithin wK0.S0 [(0, 0, 8), (0, 272, 376)] && wK0.S0.regions == [760] &&
    keeps wK0.S1 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wK0.S1.reg .rdx == some (.reg .r14) && wK0.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym wK0.S1.mem 0 88 8 == .lit 0 && loadSym wK0.S1.mem 0 56 8 == .bin .add .W64 (.reg .r14) (.lit 16) &&
    writesWithin wK0.S1 [(0, 56, 64), (0, 88, 96)] && wK0.S1.regions == [760] &&
    keeps wK0.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wK0.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym wK0.S2.mem 0 56 8 == .reg .r14 && loadSym wK0.S2.mem 0 88 8 == .bin .add .W64 (.reg .rdx) (.lit 16) &&
    writesWithin wK0.S2 [(0, 56, 64), (0, 88, 96)] && wK0.S2.regions == [760]) = true := by
  decide +kernel

/-- The fill's dispatch leaf keeps R12 (the tasks) and R13 (the layout). -/
theorem wK0_keeps : keeps wK0.S0 [.r12, .r13] = true := by
  decide +kernel

theorem wK1_ok : (keeps wK1.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    wK1.S1.reg .rbp == some (.load 1 0 8) && wK1.S1.reg .rsp == some (.ptr 0 8) &&
    wK1.S1.reg .r12 == some (.load 0 24 8) && wK1.S1.reg .r14 == some (.reg .r12) && wK1.S1.mem == [] &&
    wK1.S1.regions == [760, 16]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildKWalks
