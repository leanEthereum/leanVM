module

public import X86.Pilot.ApplyHintWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 13 (`FieldLimbs`): the walks

`w466` (`.L_73`) reads the hint's `len`, `base`, `value` (region 1) and the `Mem`'s pages (region 2): `ud2` unless
`1 <= len <= 2`, else `word_at` into the frame at 72. `w480`: `word_at`'s box returned, the `Fault::OutOfMemory` tail
(695) when `fp + base + len` passes `MAX_CELLS`, else the word copied to 144 and the first limb's `put` (the return at
`len = 0` refuted). `wB`, `wC`: back from the first (second) `put` (R14 = 1, 2): its error returned, the `Ok` return
at `len = 1` (`2`), else the second limb's `put` (the `ud2` at index 2). Region 0 is the frame, RSP 8 into it.
-/

namespace X86.Pilot.AHxLimb

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint

@[expose] public section

def S466 : SState := init [216, 16, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S480 : SState := init [216] [(.rsp, .ptr 0 8), (.r14, .ptr 0 72)]
def SB : SState := init [216] [(.rsp, .ptr 0 8), (.r14, .lit 1)]
def SC : SState := init [216] [(.rsp, .ptr 0 8), (.r14, .lit 2)]

sym_walk w466 := run code jumps [] 466 S466
sym_walk w480 := run code jumps [695] 480 S480
sym_walk wB := run code jumps [] 502 SB
sym_walk wC := run code jumps [] 502 SC

/-- `w480`'s first-limb cell: `fp + base` and `+ 0` as `u32` adds. -/
def cS : Sym := .bin .add .W32 (.reg .r12) (.reg .r15)

theorem w466_ok : (w466.S1.reg .rbx == some (.load 1 12 4) && w466.S1.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w466.S1.reg .rdx == some (.load 2 16 8) && w466.S1.reg .rsi == some (.load 2 8 8) &&
    w466.S1.reg .rdi == some (.ptr 0 72) && w466.S1.reg .rsp == some (.ptr 0 0) &&
    w466.S1.reg .r8 == some (.load 1 4 4) && w466.S1.reg .r14 == some (.ptr 0 72) &&
    w466.S1.reg .r15 == some (.load 1 8 4) && w466.S1.reg .r12 == some (.un .trunc .W32 (.reg .r14)) &&
    w466.S1.reg .rbp == some (.ptr 2 0) && w466.S1.reg .r13 == some (.ptr 1 0) &&
    loadSym w466.S1.mem 0 0 8 == .retAddr && writesWithin w466.S1 [(0, 0, 8)] &&
    w466.S1.regions == [216, 16, 24]) = true := by
  decide +kernel

theorem w480_ok : (w480.S0.reg .rax == some (.load 0 80 8) && w480.S0.reg .rsp == some (.ptr 0 216) &&
    popsOk w480.S0 0 pushes && writesWithin w480.S0 [] && w480.S0.regions == [216] &&
    w480.S1.reg .rsp == some (.ptr 0 8) && writesWithin w480.S1 [(0, 144, 160)] && w480.S1.regions == [216] &&
    w480.S3.reg .rdi == some (.reg .rbp) && w480.S3.reg .rsi == some (.bin .add .W32 cS (.lit 0)) &&
    w480.S3.reg .rdx == some (.load 0 80 8) && w480.S3.reg .rcx == some (.lit 0) &&
    w480.S3.reg .rsp == some (.ptr 0 0) && w480.S3.reg .r14 == some (.lit 1) && w480.S3.reg .r15 == some cS &&
    w480.S3.reg .rbx == some (.reg .rbx) && w480.S3.reg .rbp == some (.reg .rbp) &&
    w480.S3.reg .r12 == some (.reg .r12) && w480.S3.reg .r13 == some (.reg .r13) &&
    loadSym w480.S3.mem 0 0 8 == .retAddr && loadSym w480.S3.mem 0 152 8 == .load 0 88 8 &&
    writesWithin w480.S3 [(0, 0, 8), (0, 144, 160)] && w480.S3.regions == [216]) = true := by
  decide +kernel

theorem wB_ok : (wB.S1.reg .rax == some (.lit 0) && wB.S1.reg .rsp == some (.ptr 0 216) &&
    popsOk wB.S1 0 pushes && writesWithin wB.S1 [] && wB.S1.regions == [216] &&
    wB.S2.reg .rdi == some (.reg .rbp) && wB.S2.reg .rsi == some (.bin .add .W32 (.reg .r15) (.lit 1)) &&
    wB.S2.reg .rdx == some (.load 0 152 8) && wB.S2.reg .rcx == some (.lit 0) &&
    wB.S2.reg .rsp == some (.ptr 0 0) && wB.S2.reg .r14 == some (.lit 2) && wB.S2.reg .r15 == some (.reg .r15) &&
    wB.S2.reg .rbx == some (.reg .rbx) && wB.S2.reg .rbp == some (.reg .rbp) &&
    wB.S2.reg .r12 == some (.reg .r12) && wB.S2.reg .r13 == some (.reg .r13) &&
    loadSym wB.S2.mem 0 0 8 == .retAddr && writesWithin wB.S2 [(0, 0, 8)] && wB.S2.regions == [216]) = true := by
  decide +kernel

theorem wC_ok : (wC.S1.reg .rax == some (.lit 0) && wC.S1.reg .rsp == some (.ptr 0 216) &&
    popsOk wC.S1 0 pushes && writesWithin wC.S1 [] && wC.S1.regions == [216]) = true := by
  decide +kernel

end

end X86.Pilot.AHxLimb
