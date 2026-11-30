module

public import X86.Spec.Kit
public import X86.Pilot.GrindFrom0
public import X86.Code.F.Grind_from_836b3d50
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# The walks of `ProverState::grind_from`

Region 0 is the stack: 632 bytes from the calls' return slot up to the return address's end (`G m`, 624 below the
entry RSP), RSP at its offset in each walk. The cuts: the batch loop's head (60), the absorb of the nonce (76), the
window loop's head (177). Walks start at the entry, each cut and after each call. Back from `fold_reduce` (133, 185)
the captures' words are known (`withKnownList`), so their targets are stack offsets.
-/

namespace X86.Pilot.GFrWalks

open X86.Sym X86.Code.F.Grind_from_836b3d50
open X86.Pilot.GrindFrom0 (keeps)

@[expose] public section


/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [632] [(.rsp, .ptr 0 624)]
/-- Walk `w23` from directive 23, `movq 224(%r15), %rax`; regions 1 at `.reg .r15`. -/
def S23 : SState := (init [632, 232] [(.r12, .ptr 0 168), (.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
/-- Walk `w37` from directive 37, `leaq 368(%rsp), %rbp`. -/
def S37 : SState := init [632] [(.r12, .ptr 0 168), (.r14, .ptr 0 144), (.rsp, .ptr 0 8)]
/-- Walk `w42` from directive 42, `movq 224(%r14), %rax`. -/
def S42 : SState := init [632] [(.r12, .ptr 0 168), (.r14, .ptr 0 144), (.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]
/-- Walk `w60` from directive 60, `.LGrind_from_836b3d50_13:`. -/
def S60 : SState := init [632] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]
/-- Walk `w71` from directive 71, `testb $1, %al`. -/
def S71 : SState := init [632] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]
/-- Walk `w76` from directive 76, `.LGrind_from_836b3d50_17:`. -/
def S76 : SState := init [632] [(.rsp, .ptr 0 8)]
/-- Walk `w82` from directive 82, `movq 96(%rsp), %rbx`. -/
def S82 : SState := init [632] [(.rsp, .ptr 0 8)]
/-- Walk `w85` from directive 85, the exit: `self` (region 1), RBX `self + 24`. -/
def S85 : SState := ((init [632, 232] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias (.reg .rbx) 1 24
/-- Walk `w133` from directive 133, back from the first `fold_reduce`: the captures' words known. -/
def S133 : SState := (init [632] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]).withKnownList
  [⟨0, 40, 8, .ptr 0 376⟩, ⟨0, 48, 8, .ptr 0 136⟩, ⟨0, 56, 8, .ptr 0 112⟩, ⟨0, 64, 8, .ptr 0 36⟩]
/-- Walk `w157` from directive 157, `cmpq $1, %rax`. -/
def S157 : SState := init [632] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]
/-- Walk `w177` from directive 177, `.LGrind_from_836b3d50_9:`. -/
def S177 : SState := init [632] [(.r15, .ptr 0 120), (.rbx, .ptr 0 16), (.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]
/-- Walk `w185` from directive 185, back from the loop's `fold_reduce`: the captures' copies known. -/
def S185 : SState :=
  (init [632] [(.r15, .ptr 0 120), (.rbx, .ptr 0 16), (.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]).withKnownList
  [⟨0, 72, 8, .ptr 0 36⟩, ⟨0, 80, 8, .ptr 0 112⟩, ⟨0, 88, 8, .ptr 0 136⟩, ⟨0, 96, 8, .ptr 0 376⟩]
/-- Walk `w204` from directive 204, `testb $1, %al`. -/
def S204 : SState := init [632] [(.r15, .ptr 0 120), (.rbx, .ptr 0 16), (.rsp, .ptr 0 8), (.rbp, .ptr 0 376)]

sym_walk w0 := run code jumps [60, 76, 177] 0 S0
sym_walk w23 := run code jumps [60, 76, 177] 23 S23
sym_walk w37 := run code jumps [60, 76, 177] 37 S37
sym_walk w42 := run code jumps [60, 76, 177] 42 S42
sym_walk w60 := run code jumps [60, 76, 177] 60 S60
sym_walk w71 := run code jumps [60, 76, 177] 71 S71
sym_walk w76 := run code jumps [60, 76, 177] 76 S76
sym_walk w82 := run code jumps [60, 76, 177] 82 S82
sym_walk w85 := run code jumps [60, 76, 177] 85 S85
sym_walk w133 := run code jumps [60, 76, 177] 133 S133
sym_walk w157 := run code jumps [60, 76, 177] 157 S157
sym_walk w177 := run code jumps [60, 76, 177] 177 S177
sym_walk w185 := run code jumps [60, 76, 177] 185 S185
sym_walk w204 := run code jumps [60, 76, 177] 204 S204

/-- Batch `w + i`'s first nonce, `64 (w + i)`, from the window word (16) and the index (RDX). -/
def bbS : Sym := .bin .shl .W64 (.bin .add .W64 (.load 0 16 8) (.reg .rdx)) (.lit 6)
/-- The batch's start, `max(64 (w + i), from)`. -/
def startS : Sym :=
  .ite ((SBool.cmp .ult .W64 bbS (.load 0 112 8)).not.and (SBool.cmp .eq .W64 bbS (.load 0 112 8)).not) bbS
    (.load 0 112 8)
/-- The batch's end, `(64 (w + i)).saturating_add(64)`, `sat` on a carry. -/
def endS (sat : Sym) : Sym := .ite (.cmp .addC .W64 (.lit 64) bbS) sat (.bin .add .W64 (.lit 64) bbS)
/-- The shift count: `bits`' byte. -/
def cntS : Sym := .bin .merge .W8 (.ptr 0 36) (.un .trunc .W8 (.load 0 36 1))
/-- The mask, `!(ones << bits)`. -/
def maskS (ones : Sym) : Sym := .un .not .W64 (.bin .shl .W64 ones cntS)
/-- The window's exponent, `min(bits, 26) - 2`, from R13. -/
def kS : Sym := .bin .and .W32 (.bin .add .W32 (.lit 62)
  (.ite (.cmp .ult .W32 (.reg .r13) (.lit 26)) (.un .trunc .W32 (.reg .r13)) (.lit 26))) (.lit 63)
/-- The window's rounding, `k < 6`. -/
def flagS : Sym := .bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W32 kS (.lit 6)) (.lit 1) (.lit 0))
/-- `2 ^ k / 64`. -/
def qS : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) kS) (.lit 6)
/-- The window, `(1 << k).div_ceil(64)`. -/
def winS : Sym := .bin .add .W64 flagS qS
/-- The lane, `4 n - 4` from the count at 368. -/
def laneS : Sym := .bin .add .W64 (.bin .mul .W64 (.load 0 368 8) (.lit 4)) (.lit 18446744073709551612)
/-- The batch loop's range: `max(R15, RBX)`, `R15 + 64` or R12 on a carry. -/
def loL : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.reg .r15) (.reg .rbx))) (.not (.cmp .eq .W64 (.reg .r15) (.reg .rbx))))
    (.reg .r15) (.reg .rbx)
def hiL : Sym := .ite (.cmp .addC .W64 (.lit 64) (.reg .r15)) (.reg .r12) (.bin .add .W64 (.lit 64) (.reg .r15))
/-- The captures' copies (72 to 96). -/
def cpOk (S : SState) : Bool :=
  loadSym S.mem 0 72 8 == .ptr 0 36 && loadSym S.mem 0 80 8 == .ptr 0 112 && loadSym S.mem 0 88 8 == .ptr 0 136 &&
    loadSym S.mem 0 96 8 == .ptr 0 376

theorem w0_0 : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 8) && loadSym w0.S0.mem 0 112 8 == .reg .rdx &&
    loadSym w0.S0.mem 0 36 4 == .un .trunc .W32 (.reg .rsi) && loadSym w0.S0.mem 0 576 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 584 8 == .reg .r12 && loadSym w0.S0.mem 0 592 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 600 8 == .reg .r14 && loadSym w0.S0.mem 0 608 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 616 8 == .reg .rbp && writesWithin w0.S0 [(0, 36, 40), (0, 112, 120), (0, 576, 624)] &&
    w0.S0.regions == [632]) = true := by
  decide +kernel

theorem w0_1 : (csOk w0.S1 && keeps w0.S1 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S1.reg .rax == some (.lit 0) && w0.S1.reg .rdx == some (.reg .rbp) && w0.S1.reg .rsp == some (.ptr 0 632) &&
    loadSym w0.S1.mem 0 112 8 == .reg .rdx && loadSym w0.S1.mem 0 36 4 == .un .trunc .W32 (.reg .rsi) &&
    loadSym w0.S1.mem 0 576 8 == .reg .rbx && loadSym w0.S1.mem 0 584 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 592 8 == .reg .r13 && loadSym w0.S1.mem 0 600 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 608 8 == .reg .r15 && loadSym w0.S1.mem 0 616 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 36, 40), (0, 112, 120), (0, 576, 624)] && w0.S1.regions == [632]) = true := by
  decide +kernel

theorem w0_2 : (keeps w0.S2 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r14] && w0.S2.reg .rbx == some (.reg .rdx) &&
    w0.S2.reg .rdx == some (.lit 200) && w0.S2.reg .rsi == some (.bin .add .W64 (.reg .rdi) (.lit 24)) &&
    w0.S2.reg .rdi == some (.ptr 0 168) && w0.S2.reg .rsp == some (.ptr 0 0) && w0.S2.reg .r12 == some (.ptr 0 168) &&
    w0.S2.reg .r13 == some (.un .trunc .W32 (.reg .rsi)) && w0.S2.reg .r15 == some (.reg .rdi) &&
    loadSym w0.S2.mem 0 0 8 == .retAddr && loadSym w0.S2.mem 0 104 8 == .bin .add .W64 (.reg .rdi) (.lit 24) &&
    loadSym w0.S2.mem 0 112 8 == .reg .rdx && loadSym w0.S2.mem 0 36 4 == .un .trunc .W32 (.reg .rsi) &&
    loadSym w0.S2.mem 0 576 8 == .reg .rbx && loadSym w0.S2.mem 0 584 8 == .reg .r12 &&
    loadSym w0.S2.mem 0 592 8 == .reg .r13 && loadSym w0.S2.mem 0 600 8 == .reg .r14 &&
    loadSym w0.S2.mem 0 608 8 == .reg .r15 && loadSym w0.S2.mem 0 616 8 == .reg .rbp &&
    writesWithin w0.S2 [(0, 0, 8), (0, 36, 40), (0, 104, 120), (0, 576, 624)] && w0.S2.regions == [632] &&
    loadSym w0.S2.mem 0 36 1 == .un (.bytes 0 1) .W64 (.un .trunc .W32 (.reg .rsi)) &&
    loadSym w0.S2.mem 0 624 8 == .load 0 624 8) = true := by
  decide +kernel


theorem w23_0 : (keeps w23.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w23.S0.reg .rax == some (.load 1 224 8) && w23.S0.reg .rcx == some (.lit 4) && w23.S0.reg .rdx == some (.lit 0) &&
    w23.S0.reg .rsi == some (.lit 0) && w23.S0.reg .rdi == some (.ptr 0 144) && w23.S0.reg .rsp == some (.ptr 0 0) &&
    w23.S0.reg .r12 == some (.ptr 0 168) && w23.S0.reg .r14 == some (.ptr 0 144) &&
    loadSym w23.S0.mem 0 0 8 == .retAddr && loadSym w23.S0.mem 0 160 8 == .load 1 16 8 &&
    loadSym w23.S0.mem 0 152 8 == .load 1 8 8 && loadSym w23.S0.mem 0 144 8 == .load 1 0 8 &&
    loadSym w23.S0.mem 0 368 8 == .load 1 224 8 && writesWithin w23.S0 [(0, 0, 8), (0, 144, 168), (0, 368, 376)] &&
    w23.S0.regions == [632, 232]) = true := by
  decide +kernel


theorem w37_0 : (keeps w37.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w37.S0.reg .rdx == some (.lit 200) && w37.S0.reg .rsi == some (.ptr 0 168) &&
    w37.S0.reg .rdi == some (.ptr 0 376) && w37.S0.reg .rbp == some (.ptr 0 376) &&
    w37.S0.reg .rsp == some (.ptr 0 0) && w37.S0.reg .r12 == some (.ptr 0 168) &&
    w37.S0.reg .r14 == some (.ptr 0 144) && loadSym w37.S0.mem 0 0 8 == .retAddr && writesWithin w37.S0 [(0, 0, 8)] &&
    w37.S0.regions == [632]) = true := by
  decide +kernel


theorem w42_0 : (keeps w42.S0 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15] &&
    w42.S0.reg .rax == some kS &&
    w42.S0.reg .rcx == some (.lit 1) && w42.S0.reg .rbp == some (.ptr 0 376) && w42.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w42.S0.mem 0 64 8 == .ptr 0 36 && loadSym w42.S0.mem 0 56 8 == .ptr 0 112 &&
    loadSym w42.S0.mem 0 48 8 == .ptr 0 136 && loadSym w42.S0.mem 0 40 8 == .ptr 0 376 &&
    loadSym w42.S0.mem 0 136 8 == laneS &&
    writesWithin w42.S0 [(0, 40, 72), (0, 136, 144)] && w42.S0.regions == [632]) = true := by
  decide +kernel

theorem w42_1 : (keeps w42.S1 [.rdx, .r8, .r9, .r10, .r11, .r15] && w42.S1.reg .rax == some (.ptr 0 16) &&
    w42.S1.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) && w42.S1.reg .rcx == some (.ptr 0 40) &&
    w42.S1.reg .rsi == some (.ptr 0 120) && w42.S1.reg .rbp == some (.ptr 0 376) &&
    w42.S1.reg .rsp == some (.ptr 0 0) && loadSym w42.S1.mem 0 0 8 == .retAddr &&
    loadSym w42.S1.mem 0 128 8 == .ptr 0 16 && loadSym w42.S1.mem 0 120 8 == .ptr 0 40 &&
    loadSym w42.S1.mem 0 16 8 == .bin .shr .W64 (.reg .rbx) (.lit 6) && loadSym w42.S1.mem 0 64 8 == .ptr 0 36 &&
    loadSym w42.S1.mem 0 56 8 == .ptr 0 112 && loadSym w42.S1.mem 0 48 8 == .ptr 0 136 &&
    loadSym w42.S1.mem 0 40 8 == .ptr 0 376 &&
    loadSym w42.S1.mem 0 136 8 == laneS &&
    writesWithin w42.S1 [(0, 0, 8), (0, 16, 24), (0, 40, 72), (0, 120, 144)] && w42.S1.regions == [632] &&
    w42.S1.reg .rdi == some winS && w42.S1.reg .r12 == some winS && w42.S1.reg .r13 == some flagS &&
    w42.S1.reg .r14 == some qS) = true := by
  decide +kernel

theorem w42_2 : (keeps w42.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w42.S2.reg .rax == some (.ptr 0 36) && w42.S2.reg .rbp == some (.ptr 0 376) &&
    w42.S2.reg .rsp == some (.ptr 0 8) && w42.S2.reg .r12 == some (.lit 18446744073709551615) &&
    w42.S2.reg .r13 == some (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.reg .r13))) &&
    w42.S2.reg .r14 == some laneS &&
    w42.S2.reg .r15 == some (.bin .and .W64 (.reg .rbx) (.lit 18446744073709551552)) &&
    loadSym w42.S2.mem 0 24 8 == .reg .r15 && loadSym w42.S2.mem 0 64 8 == .ptr 0 36 &&
    loadSym w42.S2.mem 0 56 8 == .ptr 0 112 && loadSym w42.S2.mem 0 48 8 == .ptr 0 136 &&
    loadSym w42.S2.mem 0 40 8 == .ptr 0 376 &&
    loadSym w42.S2.mem 0 136 8 == laneS &&
    writesWithin w42.S2 [(0, 24, 32), (0, 40, 72), (0, 136, 144)] && w42.S2.regions == [632]) = true := by
  decide +kernel


theorem w60_0 : (keeps w60.S0 [.rax, .rbx, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w60.S0.reg .rcx == some hiL &&
    w60.S0.reg .rdx == some loL &&
    w60.S0.reg .rsi == some (.reg .r14) && w60.S0.reg .rdi == some (.ptr 0 168) &&
    w60.S0.reg .rbp == some (.ptr 0 376) && w60.S0.reg .rsp == some (.ptr 0 0) &&
    w60.S0.reg .r8 == some (.reg .r13) && w60.S0.reg .r15 == some (.bin .add .W64 (.lit 64) (.reg .r15)) &&
    loadSym w60.S0.mem 0 0 8 == .retAddr && writesWithin w60.S0 [(0, 0, 8)] && w60.S0.regions == [632]) = true := by
  decide +kernel


theorem w71_0 : (keeps w71.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w71.S0.reg .rbp == some (.ptr 0 376) && w71.S0.reg .rsp == some (.ptr 0 8) && w71.S0.mem == [] &&
    w71.S0.regions == [632]) = true := by
  decide +kernel

theorem w71_1 : (keeps w71.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w71.S1.reg .rbp == some (.reg .rdx) && w71.S1.reg .rsp == some (.ptr 0 8) &&
    w71.S1.reg .r15 == some (.load 0 24 8) && w71.S1.mem == [] && w71.S1.regions == [632]) = true := by
  decide +kernel


theorem w76_0 : (csOk w76.S0 && keeps w76.S0 [.rax, .r8, .r9, .r10, .r11] && w76.S0.reg .rcx == some (.lit 4) &&
    w76.S0.reg .rdx == some (.lit 0) && w76.S0.reg .rsi == some (.reg .rbp) && w76.S0.reg .rdi == some (.reg .r15) &&
    w76.S0.reg .rsp == some (.ptr 0 0) && loadSym w76.S0.mem 0 0 8 == .retAddr && writesWithin w76.S0 [(0, 0, 8)] &&
    w76.S0.regions == [632]) = true := by
  decide +kernel


theorem w82_0 : (keeps w82.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w82.S0.reg .rbx == some (.load 0 104 8) && w82.S0.reg .rdi == some (.load 0 104 8) &&
    w82.S0.reg .rsp == some (.ptr 0 0) && loadSym w82.S0.mem 0 0 8 == .retAddr && writesWithin w82.S0 [(0, 0, 8)] &&
    w82.S0.regions == [632]) = true := by
  decide +kernel


/-- The rate's sixteen lanes zero. -/
def zOk (S : SState) : Bool := (List.range 16).all fun j => loadSym S.mem 1 (24 + 8 * j) 8 == .lit 0

theorem w85_0 : (keeps w85.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w85.S0.reg .rax == some (.lit 1) &&
    w85.S0.reg .rbx == some (.load 0 576 8) && w85.S0.reg .rdx == some (.reg .rbp) &&
    w85.S0.reg .rbp == some (.load 0 616 8) && w85.S0.reg .rsp == some (.ptr 0 632) &&
    w85.S0.reg .r12 == some (.load 0 584 8) && w85.S0.reg .r13 == some (.load 0 592 8) &&
    w85.S0.reg .r14 == some (.load 0 600 8) && w85.S0.reg .r15 == some (.load 0 608 8) &&
    loadSym w85.S0.mem 1 16 8 == .load 1 32 8 && loadSym w85.S0.mem 1 8 8 == .load 1 24 8 &&
    loadSym w85.S0.mem 1 0 8 == .lit 1 && loadSym w85.S0.mem 1 224 8 == .lit 0 && zOk w85.S0 &&
    writesWithin w85.S0 [(1, 0, 152), (1, 224, 232)] && w85.S0.regions == [632, 232]) = true := by
  decide +kernel


theorem w133_0 : (keeps w133.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w133.S0.reg .rax == some (.ptr 0 36) && w133.S0.reg .rbx == some (.ptr 0 16) &&
    w133.S0.reg .rbp == some (.ptr 0 376) && w133.S0.reg .rsp == some (.ptr 0 8) &&
    w133.S0.reg .r13 == some (.lit 18446744073709551615) &&
    w133.S0.reg .r14 == some (.bin .add .W64 (.reg .r13) (.bin .add .W64 (.reg .rbx) (.reg .r14))) &&
    w133.S0.reg .r15 == some (.ptr 0 120) && loadSym w133.S0.mem 0 24 8 == .reg .r15 && cpOk w133.S0 &&
    writesWithin w133.S0 [(0, 24, 32), (0, 72, 104)] && w133.S0.regions == [632]) = true := by
  decide +kernel

theorem w133_1 : (keeps w133.S1 [.rbx, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w133.S1.reg .rax == some (.lit 18446744073709551615) &&
    w133.S1.reg .rcx == some (endS (.lit 18446744073709551615)) && w133.S1.reg .rdx == some startS &&
    w133.S1.reg .rsi == some (.load 0 136 8) && w133.S1.reg .rdi == some (.ptr 0 376) &&
    w133.S1.reg .rbp == some (.ptr 0 376) && w133.S1.reg .rsp == some (.ptr 0 0) &&
    w133.S1.reg .r8 == some (maskS (.lit 18446744073709551615)) && loadSym w133.S1.mem 0 0 8 == .retAddr &&
    cpOk w133.S1 && writesWithin w133.S1 [(0, 0, 8), (0, 72, 104)] && w133.S1.regions == [632]) = true := by
  decide +kernel


theorem w157_0 : (keeps w157.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w157.S0.reg .rbx == some (.ptr 0 16) && w157.S0.reg .rbp == some (.ptr 0 376) &&
    w157.S0.reg .rsp == some (.ptr 0 8) && w157.S0.reg .r13 == some (.lit 18446744073709551615) &&
    w157.S0.reg .r14 == some (.bin .add .W64 (.reg .r13) (.bin .add .W64 (.reg .rbx) (.reg .r14))) &&
    w157.S0.reg .r15 == some (.ptr 0 120) && loadSym w157.S0.mem 0 24 8 == .reg .r15 &&
    writesWithin w157.S0 [(0, 24, 32)] && w157.S0.regions == [632]) = true := by
  decide +kernel

theorem w157_1 : (keeps w157.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w157.S1.reg .rbp == some (.reg .rdx) && w157.S1.reg .rsp == some (.ptr 0 8) && w157.S1.mem == [] &&
    w157.S1.regions == [632]) = true := by
  decide +kernel


theorem w177_0 : (keeps w177.S0 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w177.S0.reg .rax == some (.ptr 0 40) && w177.S0.reg .rbx == some (.ptr 0 16) &&
    w177.S0.reg .rsi == some (.ptr 0 120) && w177.S0.reg .rdi == some (.reg .r12) &&
    w177.S0.reg .rbp == some (.ptr 0 376) && w177.S0.reg .rsp == some (.ptr 0 0) &&
    w177.S0.reg .r15 == some (.ptr 0 120) && loadSym w177.S0.mem 0 0 8 == .retAddr &&
    loadSym w177.S0.mem 0 128 8 == .ptr 0 16 && loadSym w177.S0.mem 0 120 8 == .ptr 0 40 &&
    loadSym w177.S0.mem 0 16 8 == .reg .r14 && writesWithin w177.S0 [(0, 0, 8), (0, 16, 24), (0, 120, 136)] &&
    w177.S0.regions == [632]) = true := by
  decide +kernel


theorem w185_0 : (keeps w185.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w185.S0.reg .rbx == some (.ptr 0 16) && w185.S0.reg .rbp == some (.ptr 0 376) &&
    w185.S0.reg .rsp == some (.ptr 0 8) && w185.S0.reg .r14 == some (.bin .add .W64 (.reg .r12) (.reg .r14)) &&
    w185.S0.reg .r15 == some (.ptr 0 120) && w185.S0.mem == [] && w185.S0.regions == [632]) = true := by
  decide +kernel

theorem w185_1 : (keeps w185.S1 [.r9, .r10, .r11, .r12, .r13, .r14] && w185.S1.reg .rax == some cntS &&
    w185.S1.reg .rbx == some (.ptr 0 16) && w185.S1.reg .rcx == some (endS (.reg .r13)) &&
    w185.S1.reg .rdx == some startS && w185.S1.reg .rsi == some (.load 0 136 8) &&
    w185.S1.reg .rdi == some (.ptr 0 376) && w185.S1.reg .rbp == some (.ptr 0 376) &&
    w185.S1.reg .rsp == some (.ptr 0 0) && w185.S1.reg .r8 == some (maskS (.reg .r13)) &&
    w185.S1.reg .r15 == some (.ptr 0 120) && loadSym w185.S1.mem 0 0 8 == .retAddr &&
    writesWithin w185.S1 [(0, 0, 8)] && w185.S1.regions == [632]) = true := by
  decide +kernel


theorem w204_0 : (keeps w204.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w204.S0.reg .rbx == some (.ptr 0 16) && w204.S0.reg .rbp == some (.reg .rdx) &&
    w204.S0.reg .rsp == some (.ptr 0 8) && w204.S0.reg .r15 == some (.load 0 24 8) && w204.S0.mem == [] &&
    w204.S0.regions == [632]) = true := by
  decide +kernel

theorem w204_1 : (keeps w204.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w204.S1.reg .rbx == some (.ptr 0 16) && w204.S1.reg .rbp == some (.ptr 0 376) &&
    w204.S1.reg .rsp == some (.ptr 0 8) && w204.S1.reg .r14 == some (.bin .add .W64 (.reg .r12) (.reg .r14)) &&
    w204.S1.reg .r15 == some (.ptr 0 120) && w204.S1.mem == [] && w204.S1.regions == [632]) = true := by
  decide +kernel


end

end X86.Pilot.GFrWalks
