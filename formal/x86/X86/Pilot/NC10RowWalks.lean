module

public import X86.Pilot.NC10StageWalks

/-!
# `New_call_10`'s row: the walks around the calls

From `scripts/walkgen.py New_call_10 --cuts 86,116,129,157,170,208,217,264,283,335,357,393,404,414,440,464`: the
row's head (`w116`), the padding (`w283` to its first `memcpy`, `w295` to its second, `w310` after), after
`KECCAK`'s `memcpy` (`w282`), the row's tail (`w393`). Region 0 is the frame `G`, RSP at offset 8.
-/

namespace X86.Pilot.NC10RowWalks

open X86.Sym X86.Code.F.New_call_10 X86.Pilot.NC10StageWalks

@[expose] public section

/-- The cuts of the row's walks. -/
def rcuts : List Nat := [39, 86, 116, 129, 157, 170, 208, 217, 264, 283, 335, 357, 393, 404, 414, 427, 440, 464]

/-- Walk `w116` from directive 116, `.LNew_call_10_10:`; region 1 at `.load 0 240 8` (`n_rows`). -/
def S116 : SState := (init [392, 8] [(.rsp, .ptr 0 8)]).withAlias (.load 0 240 8) 1 0
/-- Walk `w282` from directive 282, `jmp .LNew_call_10_73`. -/
def S282 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w283` from directive 283, `.LNew_call_10_12:`; regions 1 at `.load 0 216 8`, 2 at `.reg .rdx`. -/
def S283 : SState := ((init [392, 8, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 216 8) 1 0).withAlias (.reg .rdx) 2 0
/-- Walk `w295` from directive 295, `movq 40(%rsp), %rcx`; regions 1 at `.load 0 200 8`, 2 at `.load 0 48 8`. -/
def S295 : SState := ((init [392, 8, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 200 8) 1 0).withAlias (.load 0 48 8) 2
    0
/-- Walk `w310` from directive 310, `movq 24(%rsp), %rbp`. -/
def S310 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w393` from directive 393, `.LNew_call_10_17:`. -/
def S393 : SState := init [392] [(.rsp, .ptr 0 8)]

sym_walk w116 := run code jumps rcuts 116 S116
sym_walk w282 := run code jumps rcuts 282 S282
sym_walk w283 := run code jumps rcuts 283 S283
sym_walk w295 := run code jumps rcuts 295 S295
sym_walk w310 := run code jumps rcuts 310 S310
sym_walk w393 := run code jumps rcuts 393 S393

theorem w116_ok : (csOk w116.S0 && keeps w116.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w116.S0.reg .rsp == some (.ptr 0 8) && w116.S0.mem == [] && w116.S0.regions == [392, 8] &&
    keeps w116.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w116.S1.reg .rax == some (.load 0 240 8) && w116.S1.reg .rsp == some (.ptr 0 8) &&
    w116.S1.reg .r14 == some (.ite (.cmp .ult .W64 (.reg .rcx) (.reg .rbx)) (.reg .rcx) (.reg .rbx)) &&
    w116.S1.reg .r15 == some (.bin .add .W64 (.load 0 248 8) (.reg .r9)) &&
    loadSym w116.S1.mem 0 256 8 == .reg .rcx && loadSym w116.S1.mem 0 264 8 == .reg .r9 &&
    writesWithin w116.S1 [(0, 256, 272)] && w116.S1.regions == [392, 8]) = true := by
  decide +kernel

theorem w282_ok : (
    keeps w282.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w282.S0.reg .rsp == some (.ptr 0 8) && w282.S0.reg .r12 == some (.load 0 40 8) && w282.S0.mem == [] &&
    w282.S0.regions == [392]) = true := by
  decide +kernel

theorem w283_ok : (keeps w283.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w283.S0.reg .rax == some (.load 0 216 8) &&
    w283.S0.reg .rbp == some (.bin .sub .W64 (.reg .r14) (.load 1 0 8)) && w283.S0.reg .rsp == some (.ptr 0 8) &&
    w283.S0.reg .r15 == some (.load 1 0 8) && w283.S0.mem == [] && w283.S0.regions == [392, 8, 24] &&
    keeps w283.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w283.S1.reg .rax == some (.load 0 216 8) &&
    w283.S1.reg .rbp == some (.bin .sub .W64 (.reg .r14) (.load 1 0 8)) && w283.S1.reg .rsp == some (.ptr 0 8) &&
    w283.S1.reg .r15 == some (.load 1 0 8) && w283.S1.mem == [] && w283.S1.regions == [392, 8, 24] &&
    keeps w283.S2 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w283.S2.reg .rax == some (.load 0 216 8) &&
    w283.S2.reg .rdx == some (.bin .mul .W64 (.load 1 0 8) (.lit 8)) && w283.S2.reg .rsi == some (.load 2 8 8) &&
    w283.S2.reg .rdi == some (.reg .r13) && w283.S2.reg .rbp == some (.bin .sub .W64 (.reg .r14) (.load 1 0 8)) &&
    w283.S2.reg .rsp == some (.ptr 0 0) && w283.S2.reg .r15 == some (.load 1 0 8) &&
    loadSym w283.S2.mem 0 0 8 == .retAddr && writesWithin w283.S2 [(0, 0, 8)] &&
    w283.S2.regions == [392, 8, 24]) = true := by
  decide +kernel

theorem w295_ok : (csOk w295.S0 && keeps w295.S0 [.rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w295.S0.reg .rax == some (.bin .sub .W64 (.load 2 16 8) (.load 1 0 8)) &&
    w295.S0.reg .rcx == some (.load 0 48 8) && w295.S0.reg .rsi == some (.load 1 0 8) &&
    w295.S0.reg .rsp == some (.ptr 0 8) && w295.S0.mem == [] && w295.S0.regions == [392, 8, 24] && csOk w295.S1 &&
    keeps w295.S1 [.rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w295.S1.reg .rax == some (.bin .sub .W64 (.load 2 16 8) (.load 1 0 8)) &&
    w295.S1.reg .rcx == some (.load 0 48 8) && w295.S1.reg .rsi == some (.load 1 0 8) &&
    w295.S1.reg .rsp == some (.ptr 0 8) && w295.S1.mem == [] && w295.S1.regions == [392, 8, 24] &&
    keeps w295.S2 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w295.S2.reg .rax == some (.bin .sub .W64 (.load 2 16 8) (.load 1 0 8)) &&
    w295.S2.reg .rcx == some (.load 0 48 8) && w295.S2.reg .rdx == some (.bin .shl .W64 (.reg .rbp) (.lit 3)) &&
    w295.S2.reg .rsi == some (.bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.load 1 0 8) (.lit 3))) &&
    w295.S2.reg .rdi == some (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
    w295.S2.reg .rbp == some (.bin .shl .W64 (.reg .rbp) (.lit 3)) && w295.S2.reg .rsp == some (.ptr 0 0) &&
    loadSym w295.S2.mem 0 0 8 == .retAddr && writesWithin w295.S2 [(0, 0, 8)] &&
    w295.S2.regions == [392, 8, 24]) = true := by
  decide +kernel

theorem w310_ok : (
    keeps w310.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w310.S0.reg .rbp == some (.load 0 32 8) && w310.S0.reg .rsp == some (.ptr 0 8) && w310.S0.mem == [] &&
    w310.S0.regions == [392]) = true := by
  decide +kernel

theorem w393_ok : (keeps w393.S0 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r14, .r15] &&
    w393.S0.reg .rcx == some (.bin .sub .W64 (.load 0 256 8) (.reg .r14)) &&
    w393.S0.reg .rdx == some (.load 0 48 8) && w393.S0.reg .rsp == some (.ptr 0 8) &&
    w393.S0.reg .r9 == some (.bin .add .W64 (.load 0 264 8) (.lit 1)) &&
    w393.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w393.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r14) (.lit 8))) &&
    loadSym w393.S0.mem 0 104 8 == .bin .add .W64 (.lit 4) (.load 0 104 8) && writesWithin w393.S0 [(0, 104, 112)] &&
    w393.S0.regions == [392]) = true := by
  decide +kernel

end

end X86.Pilot.NC10RowWalks
