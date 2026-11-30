module

public import X86.Spec.Kit
public import X86.Code.F.Deferred_bytecode_sums
public meta import X86.Code.F.Deferred_bytecode_sums
public meta import X86.Sym

/-!
# The walks of `Deferred_bytecode_sums`, generated

Written by `scripts/walkgen.py Deferred_bytecode_sums`: a draft for a pilot's walks module. Walk `wI` starts at
directive `I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 240
bytes up to the return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's
accesses need.
-/

namespace X86.Pilot.BSWalks

open X86.Sym X86.Code.F.Deferred_bytecode_sums

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [240] [(.rsp, .ptr 0 232)]).withAlign 0 4
/-- Walk `w14` from directive 14, `.LDeferred_bytecode_sums_1:`. -/
def S14 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w17` from directive 17, `movq 8(%rdx), %rsi`; regions 1 at `.reg .rdx`. -/
def S17 : SState := ((init [240, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rdx) 1 0
/-- Walk `w22` from directive 22, `testl $114688, %r12d`. -/
def S22 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w38` from directive 38, `cmpq 16(%r13), %r14`. -/
def S38 : SState := (init [240] [(.r13, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w50` from directive 50, `cmpq $0, (%rsp)`. -/
def S50 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w54` from directive 54, `.LDeferred_bytecode_sums_8:`. -/
def S54 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w69` from directive 69, `leaq 160(%rsp), %rdx`. -/
def S69 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w88` from directive 88, `testq %rax, %rax`. -/
def S88 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w104` from directive 104, `addq %rbp, %r13`; regions 1 at `.load 0 96 8`. -/
def S104 : SState := ((init [240, 8] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 96 8) 1
    0
/-- Walk `w110` from directive 110, `movq 8(%r12), %r15`. -/
def S110 : SState := (init [240] [(.r12, .ptr 0 16), (.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w113` from directive 113, `.LDeferred_bytecode_sums_11:`; regions 1 at `.reg .r14`. -/
def S113 : SState := ((init [240, 24] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w123` from directive 123, `.LDeferred_bytecode_sums_13:`; regions 1 at `.bin .add .W64 (.reg .r15) (.reg
.rdx)`, 2 at `.bin .add .W64 (.reg .rdi) (.reg .rdx)`. -/
def S123 : SState := ((((init [240, 32, 32] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .r15) (.reg .rdx)) 1 0).withAlign 1 4).withAlias (.bin .add .W64 (.reg .rdi) (.reg .rdx)) 2 0
/-- Walk `w137` from directive 137, `.LDeferred_bytecode_sums_16:`. -/
def S137 : SState := (init [240] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w143` from directive 143, `movq (%rsp), %rbx`. -/
def S143 : SState := (init [240] [(.rbx, .ptr 0 96), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w150` from directive 150, `movq %r12, %rcx`. -/
def S150 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w154` from directive 154, `.LDeferred_bytecode_sums_28:`. -/
def S154 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w159` from directive 159, `testq %rax, %rax`. -/
def S159 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w169` from directive 169, `movq 8(%r14), %rcx`. -/
def S169 : SState := (init [240] [(.r14, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w177` from directive 177, `.LDeferred_bytecode_sums_31:`; regions 1 at `.bin .add .W64 (.reg .r15) (.reg
.rdx)`, 2 at `.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 2))` -8, 3 at `.reg .r13`. -/
def S177 : SState := ((((init [240, 8, 16, 24] [(.r14, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .r15) (.reg .rdx)) 1 0).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit
    2))) 2 8).withAlias (.reg .r13) 3 0
/-- Walk `w200` from directive 200, `movq 8(%r13), %r14`; regions 1 at `.load 0 80 8`. -/
def S200 : SState := ((init [240, 24] [(.r13, .ptr 0 16), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 80 8)
    1 0
/-- Walk `w217` from directive 217, `.LDeferred_bytecode_sums_22:`. -/
def S217 : SState := (init [240] [(.r13, .ptr 0 112), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w221` from directive 221, `vmovups 96(%rsp), %xmm0`; regions 1 at `.reg .rbx` -8, 2 at `.load 0 80 8`. -/
def S221 : SState := (((init [240, 24, 24] [(.r13, .ptr 0 112), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .rbx) 1 8).withAlias (.load 0 80 8) 2 0
/-- Walk `w235` from directive 235, `.LDeferred_bytecode_sums_26:`; regions 1 at `.reg .rbx`. -/
def S235 : SState := ((init [240, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w244` from directive 244, `.LDeferred_bytecode_sums_33:`. -/
def S244 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w0 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 0 S0
sym_walk w14 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 14 S14
sym_walk w17 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 17 S17
sym_walk w22 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 22 S22
sym_walk w38 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 38 S38
sym_walk w50 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 50 S50
sym_walk w54 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 54 S54
sym_walk w69 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 69 S69
sym_walk w88 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 88 S88
sym_walk w104 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 104 S104
sym_walk w110 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 110 S110
sym_walk w113 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 113 S113
sym_walk w123 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 123 S123
sym_walk w137 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 137 S137
sym_walk w143 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 143 S143
sym_walk w150 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 150 S150
sym_walk w154 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 154 S154
sym_walk w159 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 159 S159
sym_walk w169 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 169 S169
sym_walk w177 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 177 S177
sym_walk w200 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 200 S200
sym_walk w217 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 217 S217
sym_walk w221 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 221 S221
sym_walk w235 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 235 S235
sym_walk w244 := run code jumps [14, 17, 22, 68, 113, 123, 154, 177, 217] 244 S244

theorem w0_ok : (keeps w0.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w0.S0.reg .rax == some (.bin .shl .W64 (.reg .r8) (.lit 4)) && w0.S0.reg .rdx == some (.reg .rcx) &&
    w0.S0.reg .rsp == some (.ptr 0 16) && w0.S0.reg .r12 == some (.reg .rdx) && w0.S0.reg .r13 == some (.reg .rdi) &&
    w0.S0.reg .r15 == some (.reg .rsi) && loadSym w0.S0.mem 0 184 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 192 8 == .reg .r12 && loadSym w0.S0.mem 0 200 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 208 8 == .reg .r14 && loadSym w0.S0.mem 0 216 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 224 8 == .reg .rbp && writesWithin w0.S0 [(0, 184, 232)] &&
    w0.S0.regions == [240]) = true := by
  decide +kernel

theorem w14_ok : (csOk w14.S0 && keeps w14.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w14.S0.reg .rsp == some (.ptr 0 16) && w14.S0.mem == [] && w14.S0.regions == [240]) = true := by
  decide +kernel

theorem w17_ok : (csOk w17.S0 && keeps w17.S0 [.rcx, .rdi, .r8, .r9, .r10, .r11] &&
    w17.S0.reg .rax == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) &&
    w17.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 16)) &&
    w17.S0.reg .rsi == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) && w17.S0.reg .rsp == some (.ptr 0 16) &&
    w17.S0.mem == [] && w17.S0.regions == [240, 16]) = true := by
  decide +kernel

theorem w22_ok : (csOk w22.S0 && keeps w22.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w22.S0.reg .rsp == some (.ptr 0 16) && w22.S0.mem == [] && w22.S0.regions == [240] && csOk w22.S1 &&
    keeps w22.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w22.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w22.S1.mem 0 80 8 == .reg .r13 && writesWithin w22.S1 [(0, 80, 88)] && w22.S1.regions == [240] &&
    keeps w22.S2 [.rax, .rbx, .r9, .r10, .r11, .r12, .r15] &&
    w22.S2.reg .rcx == some (.bin .add .W64 (.lit 160) (.reg .rcx)) &&
    w22.S2.reg .rdx == some (.bin .add .W64 (.lit 18446744073709551606) (.reg .r8)) &&
    w22.S2.reg .rsi == some (.bin .add .W64 (.lit 160) (.reg .rcx)) && w22.S2.reg .rdi == some (.ptr 0 16) &&
    w22.S2.reg .rbp == some (.bin .shr .W64 (.reg .r12) (.lit 14)) && w22.S2.reg .rsp == some (.ptr 0 8) &&
    w22.S2.reg .r8 == some (.bin .add .W64 (.lit 18446744073709551606) (.reg .r8)) &&
    w22.S2.reg .r13 == some (.ptr 0 16) &&
    w22.S2.reg .r14 == some (.bin .shl .W64 (.bin .shr .W64 (.reg .r12) (.lit 14)) (.lit 4)) &&
    loadSym w22.S2.mem 0 8 8 == .retAddr && loadSym w22.S2.mem 0 80 8 == .reg .r13 &&
    writesWithin w22.S2 [(0, 8, 16), (0, 80, 88)] && w22.S2.regions == [240]) = true := by
  decide +kernel

theorem w38_ok : (keeps w38.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w38.S0.reg .rsp == some (.ptr 0 16) && w38.S0.reg .r13 == some (.ptr 0 16) && w38.S0.mem == [] &&
    w38.S0.regions == [240] && keeps w38.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w38.S1.reg .rdx == some (.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
w38.S1.reg .rsi == some (.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64
      (.reg .rbp) (.lit 2))) (.lit 4))) && w38.S1.reg .rdi == some (.ptr 0 152) &&
    w38.S1.reg .rsp == some (.ptr 0 8) && w38.S1.reg .r13 == some (.load 0 24 8) &&
    w38.S1.reg .r14 == some (.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
    loadSym w38.S1.mem 0 8 8 == .retAddr && writesWithin w38.S1 [(0, 8, 16)] && w38.S1.regions == [240]) = true := by
  decide +kernel

theorem w50_ok : (csOk w50.S0 && keeps w50.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w50.S0.reg .rcx == some (.load 0 168 8) && w50.S0.reg .rsp == some (.ptr 0 16) && w50.S0.mem == [] &&
    w50.S0.regions == [240] && keeps w50.S1 [.rbx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w50.S1.reg .rcx == some (.load 0 168 8) && w50.S1.reg .rdx == some (.lit 0) &&
w50.S1.reg .rsi == some (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit
      10)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.lit 2))) (.lit 8))) &&
    w50.S1.reg .rdi == some (.load 0 160 8) && w50.S1.reg .rbp == some (.bin .shl .W64 (.reg .rbp) (.lit 10)) &&
    w50.S1.reg .rsp == some (.ptr 0 16) && w50.S1.mem == [] && w50.S1.regions == [240] && csOk w50.S2 &&
    keeps w50.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w50.S2.reg .rdi == some (.reg .r13) &&
    w50.S2.reg .rsp == some (.ptr 0 8) && loadSym w50.S2.mem 0 8 8 == .retAddr && writesWithin w50.S2 [(0, 8, 16)] &&
    w50.S2.regions == [240]) = true := by
  decide +kernel

theorem w54_ok : (csOk w54.S0 && keeps w54.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w54.S0.reg .rcx == some (.load 0 168 8) && w54.S0.reg .rsp == some (.ptr 0 16) && w54.S0.mem == [] &&
    w54.S0.regions == [240] && keeps w54.S1 [.rbx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w54.S1.reg .rcx == some (.load 0 168 8) && w54.S1.reg .rdx == some (.lit 0) &&
w54.S1.reg .rsi == some (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit
      10)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.lit 2))) (.lit 8))) &&
    w54.S1.reg .rdi == some (.load 0 160 8) && w54.S1.reg .rbp == some (.bin .shl .W64 (.reg .rbp) (.lit 10)) &&
    w54.S1.reg .rsp == some (.ptr 0 16) && w54.S1.mem == [] && w54.S1.regions == [240]) = true := by
  decide +kernel

theorem w69_ok : (keeps w69.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
w69.S0.reg .rax == some (.un .trunc .W32 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.reg .rcx) (.lit 128)) (.reg .rcx)
      (.lit 128)) (.lit 8))) && w69.S0.reg .rdx == some (.ptr 0 176) && w69.S0.reg .rsi == some (.lit 8) &&
    w69.S0.reg .rsp == some (.ptr 0 8) &&
    w69.S0.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rcx) (.lit 128)) (.reg .rcx) (.lit 128)) &&
    loadSym w69.S0.mem 0 8 8 == .retAddr &&
    loadSym w69.S0.mem 0 104 8 == .ite (.cmp .ult .W64 (.reg .rcx) (.lit 128)) (.reg .rcx) (.lit 128) &&
    loadSym w69.S0.mem 0 96 8 == .ptr 0 176 && loadSym w69.S0.mem 0 88 8 == .reg .rcx &&
    loadSym w69.S0.mem 0 144 8 == .ptr 0 176 && loadSym w69.S0.mem 0 136 8 == .reg .r12 &&
    loadSym w69.S0.mem 0 128 8 == .reg .rsi && loadSym w69.S0.mem 0 120 8 == .reg .rcx &&
    loadSym w69.S0.mem 0 112 8 == .reg .rdi && loadSym w69.S0.mem 0 72 8 == .reg .rdi &&
    loadSym w69.S0.mem 0 176 8 == .reg .rax &&
    writesWithin w69.S0 [(0, 8, 16), (0, 72, 80), (0, 88, 152), (0, 176, 184)] &&
    w69.S0.regions == [240]) = true := by
  decide +kernel

theorem w88_ok : (csOk w88.S0 && keeps w88.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w88.S0.reg .rsp == some (.ptr 0 16) && w88.S0.mem == [] && w88.S0.regions == [240] &&
    keeps w88.S1 [.rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w88.S1.reg .rax == some (.ptr 0 112) &&
    w88.S1.reg .rbx == some (.ptr 0 96) && w88.S1.reg .rdx == some (.ptr 0 16) &&
    w88.S1.reg .rdi == some (.reg .r15) && w88.S1.reg .rbp == some (.reg .rax) &&
    w88.S1.reg .rsp == some (.ptr 0 8) && loadSym w88.S1.mem 0 8 8 == .retAddr &&
    loadSym w88.S1.mem 0 48 8 == .reg .rax && loadSym w88.S1.mem 0 40 8 == .ptr 0 112 &&
    loadSym w88.S1.mem 0 32 8 == .ptr 0 104 && loadSym w88.S1.mem 0 24 8 == .ptr 0 88 &&
    loadSym w88.S1.mem 0 16 8 == .ptr 0 96 && writesWithin w88.S1 [(0, 8, 56)] &&
    w88.S1.regions == [240]) = true := by
  decide +kernel

theorem w104_ok : (keeps w104.S0 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w104.S0.reg .rax == some (.load 0 96 8) && w104.S0.reg .rbx == some (.ptr 0 96) &&
    w104.S0.reg .rsi == some (.load 1 0 8) && w104.S0.reg .rdi == some (.ptr 0 16) &&
    w104.S0.reg .rsp == some (.ptr 0 8) && w104.S0.reg .r12 == some (.ptr 0 16) &&
    w104.S0.reg .r13 == some (.bin .add .W64 (.reg .rbp) (.reg .r13)) && loadSym w104.S0.mem 0 8 8 == .retAddr &&
    writesWithin w104.S0 [(0, 8, 16)] && w104.S0.regions == [240, 8]) = true := by
  decide +kernel

theorem w110_ok : (keeps w110.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w110.S0.reg .rbx == some (.ptr 0 96) && w110.S0.reg .rsp == some (.ptr 0 16) &&
    w110.S0.reg .r12 == some (.load 0 32 8) && w110.S0.reg .r14 == some (.reg .rbp) &&
    w110.S0.reg .r15 == some (.load 0 24 8) && w110.S0.mem == [] && w110.S0.regions == [240]) = true := by
  decide +kernel

theorem w113_ok : (keeps w113.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w113.S0.reg .rax == some (.load 1 0 8) && w113.S0.reg .rbx == some (.ptr 0 96) &&
    w113.S0.reg .rcx == some (.ite (.cmp .ult .W64 (.reg .r12) (.load 1 16 8)) (.reg .r12) (.load 1 16 8)) &&
    w113.S0.reg .rdi == some (.load 1 8 8) && w113.S0.reg .rsp == some (.ptr 0 16) &&
    w113.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && w113.S0.mem == [] &&
    w113.S0.regions == [240, 24] && keeps w113.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w113.S1.reg .rax == some (.load 1 0 8) && w113.S1.reg .rbx == some (.ptr 0 96) &&
    w113.S1.reg .rcx == some (.ite (.cmp .ult .W64 (.reg .r12) (.load 1 16 8)) (.reg .r12) (.load 1 16 8)) &&
    w113.S1.reg .rdi == some (.reg .rbp) && w113.S1.reg .rsp == some (.ptr 0 8) &&
    w113.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && loadSym w113.S1.mem 0 8 8 == .retAddr &&
    writesWithin w113.S1 [(0, 8, 16)] && w113.S1.regions == [240, 24] &&
    keeps w113.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w113.S2.reg .rax == some (.load 1 0 8) && w113.S2.reg .rbx == some (.ptr 0 96) &&
    w113.S2.reg .rcx == some (.ite (.cmp .ult .W64 (.reg .r12) (.load 1 16 8)) (.reg .r12) (.load 1 16 8)) &&
    w113.S2.reg .rdi == some (.load 1 8 8) && w113.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w113.S2.mem 0 8 8 == .retAddr && writesWithin w113.S2 [(0, 8, 16)] && w113.S2.regions == [240, 24] &&
    keeps w113.S3 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w113.S3.reg .rax == some (.load 1 0 8) && w113.S3.reg .rbx == some (.ptr 0 96) &&
w113.S3.reg .rcx == some (.bin .shl .W64 (.ite (.cmp .ult .W64 (.reg .r12) (.load 1 16 8)) (.reg .r12) (.load 1 16 8))
      (.lit 5)) && w113.S3.reg .rdx == some (.lit 0) && w113.S3.reg .rdi == some (.load 1 8 8) &&
    w113.S3.reg .rsp == some (.ptr 0 16) && w113.S3.mem == [] && w113.S3.regions == [240, 24]) = true := by
  decide +kernel

theorem w123_ok : (keeps w123.S0 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w123.S0.reg .rbx == some (.ptr 0 96) && w123.S0.reg .rdx == some (.bin .add .W64 (.lit 32) (.reg .rdx)) &&
    w123.S0.reg .rsp == some (.ptr 0 16) &&
loadSym w123.S0.mem 1 24 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S0.mem 1 16 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 0 &&
loadSym w123.S0.mem 1 8 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S0.mem 1 0 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 0 && writesWithin w123.S0 [(1, 0, 32)] &&
    w123.S0.regions == [240, 32, 32] &&
    keeps w123.S1 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w123.S1.reg .rbx == some (.ptr 0 96) && w123.S1.reg .rdx == some (.bin .add .W64 (.lit 32) (.reg .rdx)) &&
    w123.S1.reg .rsp == some (.ptr 0 16) && w123.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
loadSym w123.S1.mem 1 24 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S1.mem 1 16 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 0 &&
loadSym w123.S1.mem 1 8 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S1.mem 1 0 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 0 && writesWithin w123.S1 [(1, 0, 32)] &&
    w123.S1.regions == [240, 32, 32] &&
    keeps w123.S2 [.rax, .rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w123.S2.reg .rbx == some (.ptr 0 96) && w123.S2.reg .rdx == some (.bin .add .W64 (.lit 32) (.reg .rdx)) &&
    w123.S2.reg .rdi == some (.reg .rbp) && w123.S2.reg .rsp == some (.ptr 0 8) &&
    w123.S2.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && loadSym w123.S2.mem 0 8 8 == .retAddr &&
loadSym w123.S2.mem 1 24 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S2.mem 1 16 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 0 &&
loadSym w123.S2.mem 1 8 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S2.mem 1 0 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 0 &&
    writesWithin w123.S2 [(0, 8, 16), (1, 0, 32)] && w123.S2.regions == [240, 32, 32] &&
    keeps w123.S3 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w123.S3.reg .rbx == some (.ptr 0 96) && w123.S3.reg .rdx == some (.bin .add .W64 (.lit 32) (.reg .rdx)) &&
    w123.S3.reg .rsp == some (.ptr 0 8) && loadSym w123.S3.mem 0 8 8 == .retAddr &&
loadSym w123.S3.mem 1 24 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S3.mem 1 16 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 16 8) (.load 1 24 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0)))) 0 &&
loadSym w123.S3.mem 1 8 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 1 &&
loadSym w123.S3.mem 1 0 8 == .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0)
      (.lit 0)) (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))) 0 &&
    writesWithin w123.S3 [(0, 8, 16), (1, 0, 32)] && w123.S3.regions == [240, 32, 32]) = true := by
  decide +kernel

theorem w137_ok : (keeps w137.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w137.S0.reg .rbx == some (.ptr 0 96) && w137.S0.reg .rsp == some (.ptr 0 16) &&
    w137.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && w137.S0.mem == [] &&
    w137.S0.regions == [240] &&
    keeps w137.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w137.S1.reg .rbx == some (.ptr 0 96) && w137.S1.reg .rdi == some (.reg .rbp) &&
    w137.S1.reg .rsp == some (.ptr 0 8) && w137.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    loadSym w137.S1.mem 0 8 8 == .retAddr && writesWithin w137.S1 [(0, 8, 16)] &&
    w137.S1.regions == [240]) = true := by
  decide +kernel

theorem w143_ok : (keeps w143.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w143.S0.reg .rax == some (.lit 8) && w143.S0.reg .rbx == some (.load 0 16 8) &&
    w143.S0.reg .rcx == some (.lit 0) && w143.S0.reg .rsi == some (.reg .r12) &&
    w143.S0.reg .rdi == some (.ptr 0 16) && w143.S0.reg .rsp == some (.ptr 0 8) &&
    w143.S0.reg .r13 == some (.ptr 0 16) && loadSym w143.S0.mem 0 8 8 == .retAddr &&
    loadSym w143.S0.mem 0 32 8 == .lit 0 && loadSym w143.S0.mem 0 24 8 == .lit 8 &&
    loadSym w143.S0.mem 0 16 8 == .lit 0 && writesWithin w143.S0 [(0, 8, 40)] && w143.S0.regions == [240] &&
    keeps w143.S1 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w143.S1.reg .rbx == some (.load 0 16 8) && w143.S1.reg .rsi == some (.lit 8) &&
    w143.S1.reg .rdi == some (.bin .shl .W64 (.reg .r12) (.lit 4)) && w143.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w143.S1.mem 0 8 8 == .retAddr && writesWithin w143.S1 [(0, 8, 16)] &&
    w143.S1.regions == [240]) = true := by
  decide +kernel

theorem w150_ok : (keeps w150.S0 [.rax, .rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w150.S0.reg .rcx == some (.reg .r12) && w150.S0.reg .rsi == some (.reg .r12) &&
    w150.S0.reg .rdi == some (.ptr 0 16) && w150.S0.reg .rsp == some (.ptr 0 8) &&
    w150.S0.reg .r13 == some (.ptr 0 16) && loadSym w150.S0.mem 0 8 8 == .retAddr &&
    loadSym w150.S0.mem 0 32 8 == .lit 0 && loadSym w150.S0.mem 0 24 8 == .reg .rax &&
    loadSym w150.S0.mem 0 16 8 == .reg .r12 && writesWithin w150.S0 [(0, 8, 40)] && w150.S0.regions == [240] &&
    csOk w150.S1 && keeps w150.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w150.S1.reg .rcx == some (.reg .r12) && w150.S1.reg .rsp == some (.ptr 0 16) && w150.S1.mem == [] &&
    w150.S1.regions == [240]) = true := by
  decide +kernel

theorem w154_ok : (csOk w154.S0 && keeps w154.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w154.S0.reg .rsp == some (.ptr 0 16) && w154.S0.mem == [] && w154.S0.regions == [240] && csOk w154.S1 &&
    keeps w154.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w154.S1.reg .rdi == some (.lit 16384) &&
    w154.S1.reg .rsp == some (.ptr 0 8) && loadSym w154.S1.mem 0 8 8 == .retAddr &&
    writesWithin w154.S1 [(0, 8, 16)] && w154.S1.regions == [240]) = true := by
  decide +kernel

theorem w159_ok : (csOk w159.S0 && keeps w159.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w159.S0.reg .rsp == some (.ptr 0 16) && w159.S0.mem == [] && w159.S0.regions == [240] &&
    keeps w159.S1 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w159.S1.reg .rbx == some (.lit 1024) && w159.S1.reg .rsi == some (.lit 1024) &&
    w159.S1.reg .rdi == some (.ptr 0 16) && w159.S1.reg .rsp == some (.ptr 0 8) &&
    w159.S1.reg .r14 == some (.ptr 0 16) && loadSym w159.S1.mem 0 8 8 == .retAddr &&
    loadSym w159.S1.mem 0 32 8 == .lit 0 && loadSym w159.S1.mem 0 24 8 == .reg .rax &&
    loadSym w159.S1.mem 0 16 8 == .lit 1024 && writesWithin w159.S1 [(0, 8, 40)] &&
    w159.S1.regions == [240]) = true := by
  decide +kernel

theorem w169_ok : (keeps w169.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w169.S0.reg .rax == some (.bin .add .W64 (.reg .rbx) (.load 0 32 8)) &&
w169.S0.reg .rcx == some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .shl .W64 (.load 0 32 8) (.lit 4)) (.load 0 24
      8))) && w169.S0.reg .rdx == some (.lit 0) && w169.S0.reg .rsp == some (.ptr 0 16) &&
    w169.S0.reg .r14 == some (.ptr 0 16) && w169.S0.mem == [] && w169.S0.regions == [240]) = true := by
  decide +kernel

theorem w177_ok : (keeps w177.S0 [.rax, .rbx, .rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w177.S0.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && w177.S0.reg .rsi == some (.load 1 0 8) &&
    w177.S0.reg .rsp == some (.ptr 0 16) && w177.S0.reg .r14 == some (.ptr 0 16) &&
    loadSym w177.S0.mem 2 8 8 == .lit 0 && loadSym w177.S0.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w177.S0 [(2, 0, 16)] && w177.S0.regions == [240, 8, 16, 24] &&
    keeps w177.S1 [.rax, .rcx, .rdi, .r8, .r9, .r10, .r11] && w177.S1.reg .rbx == some (.load 0 184 8) &&
    w177.S1.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && w177.S1.reg .rsi == some (.load 1 0 8) &&
    w177.S1.reg .rbp == some (.load 0 224 8) && w177.S1.reg .rsp == some (.ptr 0 240) &&
    w177.S1.reg .r12 == some (.load 0 192 8) && w177.S1.reg .r13 == some (.load 0 200 8) &&
    w177.S1.reg .r14 == some (.load 0 208 8) && w177.S1.reg .r15 == some (.load 0 216 8) &&
    loadSym w177.S1.mem 3 8 8 == .load 0 24 8 && loadSym w177.S1.mem 3 0 8 == .load 0 16 8 &&
    loadSym w177.S1.mem 3 16 8 == .reg .rax && loadSym w177.S1.mem 0 32 8 == .reg .rax &&
    loadSym w177.S1.mem 2 8 8 == .lit 0 && loadSym w177.S1.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w177.S1 [(0, 32, 40), (2, 0, 16), (3, 0, 24)] && w177.S1.regions == [240, 8, 16, 24]) = true := by
  decide +kernel

theorem w200_ok : (keeps w200.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w200.S0.reg .rax == some (.load 0 16 8) && w200.S0.reg .rbx == some (.load 0 184 8) &&
    w200.S0.reg .rbp == some (.load 0 224 8) && w200.S0.reg .rsp == some (.ptr 0 240) &&
    w200.S0.reg .r12 == some (.load 0 192 8) && w200.S0.reg .r13 == some (.load 0 200 8) &&
    w200.S0.reg .r14 == some (.load 0 208 8) && w200.S0.reg .r15 == some (.load 0 216 8) &&
    loadSym w200.S0.mem 1 16 8 == .load 0 32 8 && loadSym w200.S0.mem 1 8 8 == .load 0 24 8 &&
    loadSym w200.S0.mem 1 0 8 == .load 0 16 8 && writesWithin w200.S0 [(1, 0, 24)] && w200.S0.regions == [240, 24] &&
    keeps w200.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] && w200.S1.reg .rax == some (.load 0 16 8) &&
    w200.S1.reg .rbx == some (.load 0 80 8) && w200.S1.reg .rdi == some (.load 0 72 8) &&
    w200.S1.reg .rbp == some (.load 0 32 8) && w200.S1.reg .rsp == some (.ptr 0 8) &&
    w200.S1.reg .r13 == some (.ptr 0 16) && w200.S1.reg .r14 == some (.load 0 24 8) &&
    loadSym w200.S1.mem 0 8 8 == .retAddr && loadSym w200.S1.mem 1 16 8 == .load 0 32 8 &&
    loadSym w200.S1.mem 1 8 8 == .load 0 24 8 && loadSym w200.S1.mem 1 0 8 == .load 0 16 8 &&
    writesWithin w200.S1 [(0, 8, 16), (1, 0, 24)] && w200.S1.regions == [240, 24] &&
    keeps w200.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w200.S2.reg .rbx == some (.load 0 80 8) && w200.S2.reg .rdi == some (.reg .r15) &&
    w200.S2.reg .rbp == some (.load 0 32 8) && w200.S2.reg .rsp == some (.ptr 0 8) &&
    w200.S2.reg .r13 == some (.ptr 0 16) && w200.S2.reg .r14 == some (.load 0 24 8) &&
    loadSym w200.S2.mem 0 8 8 == .retAddr && writesWithin w200.S2 [(0, 8, 16)] && w200.S2.regions == [240, 24] &&
    keeps w200.S3 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r15] &&
w200.S3.reg .rax == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.reg .r12) (.lit 5)) (.lit
      18446744073709551584)) (.lit 5)) &&
w200.S3.reg .rbx == some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .shl .W64 (.load 0 32 8) (.lit 4)) (.load 0 24
      8))) && w200.S3.reg .rsi == some (.reg .r15) &&
w200.S3.reg .rbp == some (.bin .add .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.reg .r12)
      (.lit 5)) (.lit 18446744073709551584)) (.lit 5)) (.load 0 32 8)) (.lit 1)) &&
    w200.S3.reg .rsp == some (.ptr 0 16) && w200.S3.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.lit 5)) &&
    w200.S3.reg .r13 == some (.ptr 0 112) && w200.S3.reg .r14 == some (.load 0 24 8) &&
    loadSym w200.S3.mem 0 56 8 == .load 0 24 8 && loadSym w200.S3.mem 0 64 8 == .reg .rbx &&
    writesWithin w200.S3 [(0, 56, 72)] && w200.S3.regions == [240, 24]) = true := by
  decide +kernel

theorem w217_ok : (keeps w217.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w217.S0.reg .rdi == some (.ptr 0 112) && w217.S0.reg .rsp == some (.ptr 0 8) &&
    w217.S0.reg .r13 == some (.ptr 0 112) && w217.S0.reg .r14 == some (.bin .add .W64 (.reg .rsi) (.lit 32)) &&
    loadSym w217.S0.mem 0 8 8 == .retAddr && writesWithin w217.S0 [(0, 8, 16)] &&
    w217.S0.regions == [240]) = true := by
  decide +kernel

theorem w221_ok : (keeps w221.S0 [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w221.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w221.S0.reg .rsi == some (.reg .r14) &&
    w221.S0.reg .rsp == some (.ptr 0 16) &&
    w221.S0.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551584) (.reg .r12)) &&
    w221.S0.reg .r13 == some (.ptr 0 112) && loadSym w221.S0.mem 1 8 8 == .load 0 120 8 &&
    loadSym w221.S0.mem 1 0 8 == .load 0 112 8 && writesWithin w221.S0 [(1, 0, 16)] &&
    w221.S0.regions == [240, 24, 24] && keeps w221.S1 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w221.S1.reg .rax == some (.load 0 16 8) && w221.S1.reg .rbx == some (.load 0 184 8) &&
    w221.S1.reg .rsi == some (.reg .r14) && w221.S1.reg .rbp == some (.load 0 224 8) &&
    w221.S1.reg .rsp == some (.ptr 0 240) && w221.S1.reg .r12 == some (.load 0 192 8) &&
    w221.S1.reg .r13 == some (.load 0 200 8) && w221.S1.reg .r14 == some (.load 0 208 8) &&
    w221.S1.reg .r15 == some (.load 0 216 8) && loadSym w221.S1.mem 2 16 8 == .reg .rbp &&
    loadSym w221.S1.mem 2 8 8 == .load 0 56 8 && loadSym w221.S1.mem 2 0 8 == .load 0 16 8 &&
    loadSym w221.S1.mem 1 8 8 == .load 0 120 8 && loadSym w221.S1.mem 1 0 8 == .load 0 112 8 &&
    writesWithin w221.S1 [(1, 0, 16), (2, 0, 24)] && w221.S1.regions == [240, 24, 24] &&
    keeps w221.S2 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r15] && w221.S2.reg .rax == some (.load 0 16 8) &&
    w221.S2.reg .rbx == some (.load 0 80 8) && w221.S2.reg .rsi == some (.reg .r14) &&
    w221.S2.reg .rdi == some (.load 0 72 8) && w221.S2.reg .rsp == some (.ptr 0 8) &&
    w221.S2.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551584) (.reg .r12)) &&
    w221.S2.reg .r13 == some (.ptr 0 112) && w221.S2.reg .r14 == some (.load 0 56 8) &&
    loadSym w221.S2.mem 0 8 8 == .retAddr && loadSym w221.S2.mem 2 16 8 == .reg .rbp &&
    loadSym w221.S2.mem 2 8 8 == .load 0 56 8 && loadSym w221.S2.mem 2 0 8 == .load 0 16 8 &&
    loadSym w221.S2.mem 1 8 8 == .load 0 120 8 && loadSym w221.S2.mem 1 0 8 == .load 0 112 8 &&
    writesWithin w221.S2 [(0, 8, 16), (1, 0, 16), (2, 0, 24)] && w221.S2.regions == [240, 24, 24] &&
    keeps w221.S3 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r15] && w221.S3.reg .rbx == some (.load 0 80 8) &&
    w221.S3.reg .rsi == some (.reg .r14) && w221.S3.reg .rdi == some (.reg .r15) &&
    w221.S3.reg .rsp == some (.ptr 0 8) &&
    w221.S3.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551584) (.reg .r12)) &&
    w221.S3.reg .r13 == some (.ptr 0 112) && w221.S3.reg .r14 == some (.load 0 56 8) &&
    loadSym w221.S3.mem 0 8 8 == .retAddr && loadSym w221.S3.mem 1 8 8 == .load 0 120 8 &&
    loadSym w221.S3.mem 1 0 8 == .load 0 112 8 && writesWithin w221.S3 [(0, 8, 16), (1, 0, 16)] &&
    w221.S3.regions == [240, 24, 24]) = true := by
  decide +kernel

theorem w235_ok : (keeps w235.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w235.S0.reg .rax == some (.load 0 16 8) && w235.S0.reg .rbx == some (.load 0 184 8) &&
    w235.S0.reg .rbp == some (.load 0 224 8) && w235.S0.reg .rsp == some (.ptr 0 240) &&
    w235.S0.reg .r12 == some (.load 0 192 8) && w235.S0.reg .r13 == some (.load 0 200 8) &&
    w235.S0.reg .r14 == some (.load 0 208 8) && w235.S0.reg .r15 == some (.load 0 216 8) &&
    loadSym w235.S0.mem 1 16 8 == .reg .rbp && loadSym w235.S0.mem 1 8 8 == .reg .r14 &&
    loadSym w235.S0.mem 1 0 8 == .load 0 16 8 && writesWithin w235.S0 [(1, 0, 24)] && w235.S0.regions == [240, 24] &&
    csOk w235.S1 && keeps w235.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w235.S1.reg .rax == some (.load 0 16 8) && w235.S1.reg .rdi == some (.load 0 72 8) &&
    w235.S1.reg .rsp == some (.ptr 0 8) && loadSym w235.S1.mem 0 8 8 == .retAddr &&
    loadSym w235.S1.mem 1 16 8 == .reg .rbp && loadSym w235.S1.mem 1 8 8 == .reg .r14 &&
    loadSym w235.S1.mem 1 0 8 == .load 0 16 8 && writesWithin w235.S1 [(0, 8, 16), (1, 0, 24)] &&
    w235.S1.regions == [240, 24]) = true := by
  decide +kernel

theorem w244_ok : (keeps w244.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w244.S0.reg .rbx == some (.load 0 184 8) && w244.S0.reg .rbp == some (.load 0 224 8) &&
    w244.S0.reg .rsp == some (.ptr 0 240) && w244.S0.reg .r12 == some (.load 0 192 8) &&
    w244.S0.reg .r13 == some (.load 0 200 8) && w244.S0.reg .r14 == some (.load 0 208 8) &&
    w244.S0.reg .r15 == some (.load 0 216 8) && w244.S0.mem == [] && w244.S0.regions == [240]) = true := by
  decide +kernel


/-! ## Facts the checks above leave out -/

/-- `(len & mask) - 3 (ps << 10)`: `w54`'s RAX and R12 at the division. -/
def q54 : Sym := .bin .sub .W64 (.bin .and .W64 (.reg .r12) (.lit 1152921504606715904))
  (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10))
    (.lit 2)))

theorem w54_x : (w54.S1.reg .rax == some q54 && w54.S1.reg .r12 == some q54) = true := by
  decide +kernel

/-- `8 min(n, 128)` truncated to 32 bits. -/
def t69 : Sym := .un .trunc .W32 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.reg .rcx) (.lit 128)) (.reg .rcx) (.lit 128))
  (.lit 8))

theorem w69_x : (w69.S0.reg .rdi == some (.bin .add .W64 t69 (.bin .mul .W64 t69 (.lit 2))) &&
    w69.S0.reg .r13 == some (.bin .add .W64 t69 (.bin .mul .W64 t69 (.lit 2)))) = true := by
  decide +kernel

end

end X86.Pilot.BSWalks
