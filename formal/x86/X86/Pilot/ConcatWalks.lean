module

public import X86.Spec.CallFrame
public import X86.Code.F.Concat_3cd5b863
public meta import X86.Code.F.Concat_3cd5b863
public meta import X86.Sym

/-!
# The walks of `<[&[F128]] as Concat<F128>>::concat`

Cuts at the sum loop's head (15), the block after the allocation (43), `reserve`'s block (50, never reached), the
length update (69) and the copy loop's head (75). Region 0 is the stack: 104 bytes up to the return address's end.
-/

namespace X86.Pilot.ConcatWalks

open X86.Sym X86.Code.F.Concat_3cd5b863

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def cuts : List Nat := [15, 43, 50, 69, 75]

/-- The entry. -/
def SE : SState := init [104] [(.rsp, .ptr 0 96)]
/-- The sum loop's head: region 1 the slice reference at `r15 + rax`. -/
def SS : SState := (init [104, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r15) (.reg .rax)) 1 0
/-- The stack alone, RSP at 8. -/
def S8 : SState := init [104] [(.rsp, .ptr 0 8)]
/-- The copy loop's head: region 1 the slice reference at `r15`. -/
def SL : SState := (init [104, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
/-- The length update: region 1 `out`, its address at 40 in the frame. -/
def SJ : SState := (init [104, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 40 8) 1 0

sym_walk wE := run code jumps cuts 0 SE
sym_walk wS := run code jumps cuts 15 SS
sym_walk wM := run code jumps cuts 37 S8
sym_walk wB := run code jumps cuts 43 S8
sym_walk wL := run code jumps cuts 75 SL
sym_walk wC := run code jumps cuts 68 S8
sym_walk wT := run code jumps cuts 69 SJ

/-- The sum, `16` times it as the binary computes them. -/
def sumS : Sym := .bin .add .W64 (.load 1 8 8) (.reg .r12)
def s16 : Sym := .bin .shl .W64 sumS (.lit 4)

theorem wE_ok : (keeps wE.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    wE.S0.reg .rax == some (.lit 0) && wE.S0.reg .rbx == some (.reg .rdi) && wE.S0.reg .rsp == some (.ptr 0 8) &&
    wE.S0.reg .r12 == some (.lit 0) && wE.S0.reg .r14 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) &&
    wE.S0.reg .r15 == some (.reg .rsi) && loadSym wE.S0.mem 0 48 8 == .reg .rbx &&
    loadSym wE.S0.mem 0 56 8 == .reg .r12 && loadSym wE.S0.mem 0 64 8 == .reg .r13 &&
    loadSym wE.S0.mem 0 72 8 == .reg .r14 && loadSym wE.S0.mem 0 80 8 == .reg .r15 &&
    loadSym wE.S0.mem 0 88 8 == .reg .rbp && writesWithin wE.S0 [(0, 48, 96)] && wE.S0.regions == [104]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rbx, .r14, .r15] && wS.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    wS.S0.reg .rsp == some (.ptr 0 8) && wS.S0.reg .r12 == some sumS && writesWithin wS.S0 [] &&
    keeps wS.S1 [.rbx, .r14, .r15] && wS.S1.reg .rax == some (.lit 8) && wS.S1.reg .rsp == some (.ptr 0 8) &&
    wS.S1.reg .r12 == some (.lit 0) && loadSym wS.S1.mem 0 40 8 == .reg .rbx && writesWithin wS.S1 [(0, 40, 48)] &&
    wS.S1.regions == [104, 16] &&
    keeps wS.S2 [.rbx, .r14, .r15] && wS.S2.reg .rdi == some s16 && wS.S2.reg .rsp == some (.ptr 0 0) &&
    wS.S2.reg .r12 == some sumS && loadSym wS.S2.mem 0 40 8 == .reg .rbx &&
    writesWithin wS.S2 [(0, 0, 8), (0, 40, 48)] && wS.S2.regions == [104, 16]) = true := by
  decide +kernel

theorem wM_ok : (keeps wM.S0 [.rax, .rbx, .r12, .r14, .r15] && wM.S0.reg .rsp == some (.ptr 0 8) &&
    writesWithin wM.S0 []) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S0 [.rax, .r12, .r15] && wB.S0.reg .rbp == some (.lit 0) &&
    wB.S0.reg .rsp == some (.ptr 0 8) && wB.S0.reg .r14 == some (.bin .add .W64 (.reg .r15) (.reg .r14)) &&
    loadSym wB.S0.mem 0 16 8 == .reg .r12 && loadSym wB.S0.mem 0 24 8 == .reg .rax &&
    loadSym wB.S0.mem 0 40 8 == .load 0 40 8 &&
    writesWithin wB.S0 [(0, 16, 40)] && wB.S0.regions == [104]) = true := by
  decide +kernel

theorem wL_ok : (keeps wL.S1 [.rax, .rbp, .r12, .r14, .r15] && wL.S1.reg .rbx == some (.reg .rax) &&
    wL.S1.reg .rdx == some (.bin .shl .W64 (.load 1 8 8) (.lit 4)) && wL.S1.reg .rsi == some (.load 1 0 8) &&
    wL.S1.reg .rdi == some (.bin .add .W64 (.reg .rax) (.bin .shl .W64 (.reg .rbp) (.lit 4))) &&
    wL.S1.reg .rsp == some (.ptr 0 0) && wL.S1.reg .r13 == some (.load 1 8 8) &&
    writesWithin wL.S1 [(0, 0, 8)] && keeps wL.S2 [.rax, .rbp, .r12, .r14, .r15] &&
    wL.S2.reg .rsp == some (.ptr 0 8) && wL.S2.reg .r13 == some (.load 1 8 8) && writesWithin wL.S2 []) = true := by
  decide +kernel

theorem wC_ok : (keeps wC.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wC.S0.reg .rax == some (.reg .rbx) &&
    wC.S0.reg .rsp == some (.ptr 0 8) && writesWithin wC.S0 []) = true := by
  decide +kernel

theorem wT_ok : (wT.S0.reg .rsp == some (.ptr 0 104) &&
    popsOk wT.S0 0 [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)] &&
    loadSym wT.S0.mem 1 0 8 == .load 0 16 8 && loadSym wT.S0.mem 1 8 8 == .load 0 24 8 &&
    loadSym wT.S0.mem 1 16 8 == .bin .add .W64 (.reg .r13) (.reg .rbp) &&
    writesWithin wT.S0 [(0, 32, 40), (1, 0, 24)] && wT.S0.regions == [104, 24] &&
    keeps wT.S1 [.rax, .r12, .r13, .r14] && wT.S1.reg .rbp == some (.bin .add .W64 (.reg .r13) (.reg .rbp)) &&
    wT.S1.reg .rsp == some (.ptr 0 8) && wT.S1.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) &&
    writesWithin wT.S1 [(0, 32, 40)] && wT.S1.regions == [104, 24]) = true := by
  decide +kernel

end

end X86.Pilot.ConcatWalks
