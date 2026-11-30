module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public import X86.Code.F.New_call_14
public import X86.Code.F.New_call_23
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 618 to 687

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksF

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w618` from directive 618, `movq %rbx, %rdi`. -/
def S618 : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w620` from directive 620, `movq %rax, %rbx`. -/
def S620 : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w627` from directive 627, `movq %rax, 96(%rsp)`. -/
def S627 : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w634` from directive 634, `movq %rax, 40(%rsp)`; regions 1 at `.bin .add .W64 (.load 0 624 8) (.load 0
712 8)`, 2 at `.load 0 648 8`. -/
def S634 : SState := (((init [832, 16, 48] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin
    .add .W64 (.load 0 624 8) (.load 0 712 8)) 1 0).withAlias (.load 0 648 8) 2 0
/-- Walk `w656` from directive 656, `.LConstraints_prove_51:`; regions 1 at `.reg .r13`. -/
def S656 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0
/-- Walk `w687` from directive 687, `movq %rsi, 200(%rsp)`. -/
def S687 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w618 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 618
    S618
sym_walk w620 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 620
    S620
sym_walk w627 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 627
    S627
sym_walk w634 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 634
    S634
sym_walk w656 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 656
    S656
sym_walk w687 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 687
    S687

theorem w618_ok : (keeps w618.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w618.S0.reg .rdi == some (.reg .rbx) && w618.S0.reg .rsp == some (.ptr 0 24) &&
    w618.S0.reg .r14 == some (.ptr 0 552) && loadSym w618.S0.mem 0 24 8 == .retAddr &&
    writesWithin w618.S0 [(0, 24, 32)] && w618.S0.regions == [832]) = true := by
  decide +kernel

theorem w620_ok : (keeps w620.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w620.S0.reg .rbx == some (.reg .rax) && w620.S0.reg .rcx == some (.reg .rdx) &&
    w620.S0.reg .rdx == some (.reg .rax) && w620.S0.reg .rsi == some (.lit 4) &&
    w620.S0.reg .rdi == some (.ptr 0 552) && w620.S0.reg .rsp == some (.ptr 0 24) &&
    w620.S0.reg .r12 == some (.reg .rdx) && w620.S0.reg .r14 == some (.ptr 0 552) &&
    loadSym w620.S0.mem 0 24 8 == .retAddr && writesWithin w620.S0 [(0, 24, 32)] &&
    w620.S0.regions == [832]) = true := by
  decide +kernel

theorem w627_ok : (keeps w627.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w627.S0.reg .rcx == some (.reg .r12) && w627.S0.reg .rdx == some (.reg .rbx) &&
    w627.S0.reg .rsi == some (.load 0 64 8) && w627.S0.reg .rdi == some (.load 0 72 8) &&
    w627.S0.reg .rsp == some (.ptr 0 24) && w627.S0.reg .r14 == some (.ptr 0 552) &&
    loadSym w627.S0.mem 0 24 8 == .retAddr && loadSym w627.S0.mem 0 160 8 == .reg .rdx &&
    loadSym w627.S0.mem 0 128 8 == .reg .rax && writesWithin w627.S0 [(0, 24, 32), (0, 128, 136), (0, 160, 168)] &&
    w627.S0.regions == [832]) = true := by
  decide +kernel

theorem w634_ok0 : (keeps w634.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w634.S0.reg .rsp == some (.ptr 0 32) && w634.S0.reg .r14 == some (.ptr 0 552) &&
    loadSym w634.S0.mem 0 64 8 == .reg .rdx && loadSym w634.S0.mem 0 72 8 == .reg .rax &&
    writesWithin w634.S0 [(0, 64, 80)] && w634.S0.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w634_ok1 : (keeps w634.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r15] &&
    w634.S1.reg .rax == some (.load 0 128 8) && w634.S1.reg .rbx == some (.load 0 192 8) &&
    w634.S1.reg .rcx == some (.load 0 712 8) && w634.S1.reg .rsp == some (.ptr 0 32) &&
    w634.S1.reg .r11 == some (.load 0 160 8) && w634.S1.reg .r13 == some (.load 0 216 8) &&
    w634.S1.reg .r14 == some (.ptr 0 552) && loadSym w634.S1.mem 1 8 8 == .reg .r12 &&
    loadSym w634.S1.mem 1 0 8 == .reg .rbx && loadSym w634.S1.mem 0 64 8 == .reg .rdx &&
    loadSym w634.S1.mem 0 72 8 == .reg .rax && writesWithin w634.S1 [(0, 64, 80), (1, 0, 16)] &&
    w634.S1.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w634_ok2 : (keeps w634.S2 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12] && w634.S2.reg .rax == some (.lit 8) &&
    w634.S2.reg .rbx == some (.load 0 192 8) && w634.S2.reg .rcx == some (.load 0 648 8) &&
    w634.S2.reg .rsp == some (.ptr 0 32) && w634.S2.reg .r11 == some (.load 0 160 8) &&
    w634.S2.reg .r13 == some (.load 0 216 8) && w634.S2.reg .r14 == some (.ptr 0 552) &&
    w634.S2.reg .r15 == some (.load 0 640 8) && loadSym w634.S2.mem 2 32 8 == .lit 8 &&
    loadSym w634.S2.mem 2 24 8 == .lit 0 && loadSym w634.S2.mem 2 40 8 == .lit 0 &&
    loadSym w634.S2.mem 2 8 8 == .load 0 624 8 && loadSym w634.S2.mem 2 0 8 == .load 0 616 8 &&
    loadSym w634.S2.mem 2 16 8 == .load 0 632 8 && loadSym w634.S2.mem 0 248 8 == .lit 0 &&
    loadSym w634.S2.mem 0 240 8 == .lit 8 && loadSym w634.S2.mem 0 232 8 == .lit 0 &&
    loadSym w634.S2.mem 1 8 8 == .reg .r12 && loadSym w634.S2.mem 1 0 8 == .reg .rbx &&
    loadSym w634.S2.mem 0 64 8 == .reg .rdx && loadSym w634.S2.mem 0 72 8 == .reg .rax &&
    writesWithin w634.S2 [(0, 64, 80), (0, 232, 256), (1, 0, 16), (2, 0, 48)] &&
    w634.S2.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w634_ok3 : (keeps w634.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r12] && w634.S3.reg .rax == some (.lit 8) &&
    w634.S3.reg .rbx == some (.load 0 192 8) && w634.S3.reg .rcx == some (.load 0 648 8) &&
    w634.S3.reg .rdi == some (.load 0 216 8) && w634.S3.reg .rsp == some (.ptr 0 24) &&
    w634.S3.reg .r11 == some (.load 0 160 8) && w634.S3.reg .r13 == some (.load 0 216 8) &&
    w634.S3.reg .r14 == some (.ptr 0 552) && w634.S3.reg .r15 == some (.load 0 640 8) &&
    loadSym w634.S3.mem 0 24 8 == .retAddr && loadSym w634.S3.mem 2 32 8 == .lit 8 &&
    loadSym w634.S3.mem 2 24 8 == .lit 0 && loadSym w634.S3.mem 2 40 8 == .lit 0 &&
    loadSym w634.S3.mem 2 8 8 == .load 0 624 8 && loadSym w634.S3.mem 2 0 8 == .load 0 616 8 &&
    loadSym w634.S3.mem 2 16 8 == .load 0 632 8 && loadSym w634.S3.mem 0 248 8 == .lit 0 &&
    loadSym w634.S3.mem 0 240 8 == .lit 8 && loadSym w634.S3.mem 0 232 8 == .lit 0 &&
    loadSym w634.S3.mem 1 8 8 == .reg .r12 && loadSym w634.S3.mem 1 0 8 == .reg .rbx &&
    loadSym w634.S3.mem 0 64 8 == .reg .rdx && loadSym w634.S3.mem 0 72 8 == .reg .rax &&
    writesWithin w634.S3 [(0, 24, 32), (0, 64, 80), (0, 232, 256), (1, 0, 16), (2, 0, 48)] &&
    w634.S3.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w634_ok4 : (keeps w634.S4 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12] &&
    w634.S4.reg .rax == some (.bin .mul .W64 (.load 0 640 8) (.lit 8)) &&
    w634.S4.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 640 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 0 640 8) (.lit 8)) (.lit 8))) && w634.S4.reg .rcx == some (.load 0 648 8) &&
    w634.S4.reg .rsp == some (.ptr 0 32) && w634.S4.reg .r11 == some (.load 0 160 8) &&
    w634.S4.reg .r13 == some (.load 0 216 8) && w634.S4.reg .r14 == some (.lit 0) &&
    w634.S4.reg .r15 == some (.load 0 640 8) && loadSym w634.S4.mem 2 32 8 == .lit 8 &&
    loadSym w634.S4.mem 2 24 8 == .lit 0 && loadSym w634.S4.mem 2 40 8 == .lit 0 &&
    loadSym w634.S4.mem 2 8 8 == .load 0 624 8 && loadSym w634.S4.mem 2 0 8 == .load 0 616 8 &&
    loadSym w634.S4.mem 2 16 8 == .load 0 632 8 && loadSym w634.S4.mem 0 248 8 == .lit 0 &&
    loadSym w634.S4.mem 0 240 8 == .lit 8 && loadSym w634.S4.mem 0 232 8 == .lit 0 &&
    loadSym w634.S4.mem 1 8 8 == .reg .r12 && loadSym w634.S4.mem 1 0 8 == .reg .rbx &&
    loadSym w634.S4.mem 0 64 8 == .reg .rdx && loadSym w634.S4.mem 0 72 8 == .reg .rax &&
    writesWithin w634.S4 [(0, 64, 80), (0, 232, 256), (1, 0, 16), (2, 0, 48)] &&
    w634.S4.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w634_ok5 : (keeps w634.S5 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r12, .r15] && w634.S5.reg .rax == some (.lit 8) &&
    w634.S5.reg .rbx == some (.load 0 192 8) && w634.S5.reg .rcx == some (.load 0 648 8) &&
    w634.S5.reg .rdi == some (.load 0 512 8) && w634.S5.reg .rsp == some (.ptr 0 24) &&
    w634.S5.reg .r11 == some (.load 0 160 8) && w634.S5.reg .r13 == some (.load 0 216 8) &&
    w634.S5.reg .r14 == some (.ptr 0 552) && loadSym w634.S5.mem 0 24 8 == .retAddr &&
    loadSym w634.S5.mem 2 32 8 == .lit 8 && loadSym w634.S5.mem 2 24 8 == .lit 0 &&
    loadSym w634.S5.mem 2 40 8 == .lit 0 && loadSym w634.S5.mem 2 8 8 == .load 0 624 8 &&
    loadSym w634.S5.mem 2 0 8 == .load 0 616 8 && loadSym w634.S5.mem 2 16 8 == .load 0 632 8 &&
    loadSym w634.S5.mem 0 248 8 == .lit 0 && loadSym w634.S5.mem 0 240 8 == .lit 8 &&
    loadSym w634.S5.mem 0 232 8 == .lit 0 && loadSym w634.S5.mem 1 8 8 == .reg .r12 &&
    loadSym w634.S5.mem 1 0 8 == .reg .rbx && loadSym w634.S5.mem 0 64 8 == .reg .rdx &&
    loadSym w634.S5.mem 0 72 8 == .reg .rax &&
    writesWithin w634.S5 [(0, 24, 32), (0, 64, 80), (0, 232, 256), (1, 0, 16), (2, 0, 48)] &&
    w634.S5.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w634_ok6 : (keeps w634.S6 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12] && w634.S6.reg .rax == some (.lit 0) &&
    w634.S6.reg .rbx == some (.load 0 624 8) && w634.S6.reg .rcx == some (.load 0 104 8) &&
    w634.S6.reg .rsp == some (.ptr 0 32) && w634.S6.reg .r11 == some (.load 0 160 8) &&
    w634.S6.reg .r13 == some (.load 0 216 8) && w634.S6.reg .r14 == some (.load 0 632 8) &&
    w634.S6.reg .r15 == some (.lit 0) && loadSym w634.S6.mem 0 248 8 == .lit 0 &&
    loadSym w634.S6.mem 0 240 8 == .lit 8 && loadSym w634.S6.mem 0 232 8 == .lit 0 &&
    loadSym w634.S6.mem 1 8 8 == .reg .r12 && loadSym w634.S6.mem 1 0 8 == .reg .rbx &&
    loadSym w634.S6.mem 0 64 8 == .reg .rdx && loadSym w634.S6.mem 0 72 8 == .reg .rax &&
    writesWithin w634.S6 [(0, 64, 80), (0, 232, 256), (1, 0, 16)] && w634.S6.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w634_ok7 : (keeps w634.S7 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w634.S7.reg .rax == some (.load 0 624 8) && w634.S7.reg .rbx == some (.load 0 208 8) &&
    w634.S7.reg .rcx == some (.reg .r12) && w634.S7.reg .rdx == some (.reg .rbx) &&
    w634.S7.reg .rsp == some (.ptr 0 32) && w634.S7.reg .r13 == some (.load 0 216 8) &&
    w634.S7.reg .r14 == some (.ptr 0 552) && loadSym w634.S7.mem 0 48 8 == .reg .rbx &&
    loadSym w634.S7.mem 0 56 8 == .bin .xor .W64 (.load 0 56 8) (.reg .r12) &&
    loadSym w634.S7.mem 0 96 8 == .bin .xor .W64 (.load 0 96 8) (.reg .rbx) && loadSym w634.S7.mem 1 8 8 == .reg .r12 &&
    loadSym w634.S7.mem 1 0 8 == .reg .rbx && loadSym w634.S7.mem 0 64 8 == .reg .rdx &&
    loadSym w634.S7.mem 0 72 8 == .reg .rax &&
    writesWithin w634.S7 [(0, 48, 80), (0, 96, 104), (0, 768, 800), (1, 0, 16)] &&
    w634.S7.regions == [832, 16, 48]) = true := by
  decide +kernel

theorem w656_ok : (keeps w656.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w656.S0.reg .rsi == some (.load 1 64 8) && w656.S0.reg .rdi == some (.load 1 56 8) &&
    w656.S0.reg .rsp == some (.ptr 0 24) && w656.S0.reg .r12 == some (.reg .rcx) &&
    w656.S0.reg .r14 == some (.bin .add .W64 (.reg .r13) (.lit 72)) && loadSym w656.S0.mem 0 24 8 == .retAddr &&
    writesWithin w656.S0 [(0, 24, 32)] && w656.S0.regions == [832, 72] &&
    keeps w656.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w656.S1.reg .rsp == some (.ptr 0 32) && w656.S1.reg .r12 == some (.reg .rcx) && w656.S1.mem == [] &&
    w656.S1.regions == [832, 72] && keeps w656.S2 [.rbx, .rbp, .r9, .r10, .r11, .r13] &&
    w656.S2.reg .rcx == some (.load 1 8 8) && w656.S2.reg .rdx == some (.lit 0) &&
w656.S2.reg .rsi == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .shr .W64 (.load 1 16 8) (.lit 1)) (.lit
      7))) && w656.S2.reg .rdi == some (.bin .sub .W64 (.load 1 16 8) (.bin .shr .W64 (.load 1 16 8) (.lit 1))) &&
    w656.S2.reg .rsp == some (.ptr 0 32) && w656.S2.reg .r12 == some (.reg .rcx) &&
    w656.S2.reg .r14 == some (.bin .shr .W64 (.load 1 16 8) (.lit 1)) && w656.S2.reg .r15 == some (.load 1 16 8) &&
    loadSym w656.S2.mem 0 472 8 == .load 0 792 8 && loadSym w656.S2.mem 0 464 8 == .load 0 784 8 &&
    loadSym w656.S2.mem 0 456 8 == .load 0 776 8 && loadSym w656.S2.mem 0 448 8 == .load 0 768 8 &&
    loadSym w656.S2.mem 0 440 8 == .load 0 792 8 && loadSym w656.S2.mem 0 432 8 == .load 0 784 8 &&
    loadSym w656.S2.mem 0 424 8 == .load 0 776 8 && loadSym w656.S2.mem 0 416 8 == .load 0 768 8 &&
    loadSym w656.S2.mem 0 408 8 == .load 0 792 8 && loadSym w656.S2.mem 0 400 8 == .load 0 784 8 &&
    loadSym w656.S2.mem 0 392 8 == .load 0 776 8 && loadSym w656.S2.mem 0 384 8 == .load 0 768 8 &&
    loadSym w656.S2.mem 0 376 8 == .load 0 792 8 && loadSym w656.S2.mem 0 368 8 == .load 0 784 8 &&
    loadSym w656.S2.mem 0 360 8 == .load 0 776 8 && loadSym w656.S2.mem 0 352 8 == .load 0 768 8 &&
    writesWithin w656.S2 [(0, 352, 480), (0, 528, 536)] && w656.S2.regions == [832, 72]) = true := by
  decide +kernel

theorem w687_ok : (csOk w687.S0 && keeps w687.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] &&
    w687.S0.reg .rdx == some (.ptr 0 232) &&
w687.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_12.sym)) &&
    w687.S0.reg .rdi == some (.reg .rax) &&
    w687.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w687.S0.mem 0 24 8 == .retAddr && loadSym w687.S0.mem 0 288 8 == .reg .rax &&
    loadSym w687.S0.mem 0 280 8 == .reg .r14 && loadSym w687.S0.mem 0 272 8 == .reg .r8 &&
    loadSym w687.S0.mem 0 264 8 == .reg .rcx && loadSym w687.S0.mem 0 256 8 == .ptr 0 352 &&
    loadSym w687.S0.mem 0 248 8 == .ptr 0 528 && loadSym w687.S0.mem 0 240 8 == .reg .rdi &&
    loadSym w687.S0.mem 0 232 8 == .reg .rsi && writesWithin w687.S0 [(0, 24, 32), (0, 232, 296)] &&
    w687.S0.regions == [832]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksF
