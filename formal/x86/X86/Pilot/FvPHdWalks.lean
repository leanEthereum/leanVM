module

public import X86.Spec.Kit
public import X86.Pilot.FvPOutWalks
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of the guest's last checks

Region 0 the stack from 16 below the frame (19680 bytes), RSP at 16 at each start. `w512` from 512 (region 0 16-byte
aligned): the reader's bytes left (to 1062), the count's check (to 1062), the compiled program built at 1920, the
call of `Program::from`. `w545` (RBX the result's slot): its niche (to 1100), the `memcpy` of its tail to 6161.
`w554` (RBX 6161): its first word and byte to 6152, the cut at 556. The error from 1062: the result's slot set
(`w1062`, cut at 1068), the instructions' buffer freed (`w1068`), the hints dropped (`w1071`), their buffer freed
(`w1075`), the index 0 to RAX (`w1100`).
-/

namespace X86.Pilot.FvPHdWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPOutWalks (csK)

@[expose] public section

/-- A start: RSP at 16. -/
def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]
/-- At 512: region 0 16-byte aligned. -/
def S512 : SState := S0.withAlign 0 4
/-- At 545: RBX the result's slot. -/
def S545 : SState := init [19680] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 11808)]
/-- At 554: RBX the copy's destination. -/
def S554 : SState := init [19680] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 6177)]

sym_walk w512 := run code jumps [1062] 512 S512
sym_walk w545 := run code jumps [1100] 545 S545
sym_walk w554 := run code jumps [556] 554 S554
sym_walk w1062 := run code jumps [1068] 1062 S0
sym_walk w1068 := run code jumps [1071] 1068 S0
sym_walk w1071 := run code jumps [] 1071 S0
sym_walk w1075 := run code jumps [1100] 1075 S0
sym_walk w1100 := run code jumps [1102] 1100 S0

/-- The count's check. -/
def cntS : SBool :=
  .cmp .eq .W8 (.bin .and .W8
    (.bin .merge .W8 (.load 0 48 8) (.ite (.cmp .ult .W32 (.load 0 48 8) (.lit 1073741825)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.un .popcnt .W32 (.load 0 48 8))
      (.ite (.cmp .eq .W32 (.un .popcnt .W32 (.load 0 48 8)) (.lit 1)) (.lit 1) (.lit 0)))) (.lit 0)

/-- The reader's bytes left. -/
def leftS : SBool := .not (.cmp .eq .W64 (.load 0 10632 8) (.lit 0))

theorem f512 : (w512.S0.reg .rsp == some (.ptr 0 16) && w512.S0.mem == [] && csK w512.S0 &&
    w512.S1.reg .rsp == some (.ptr 0 16) && w512.S1.mem == [] && csK w512.S1 &&
    w512.S2.regions == [19680] && w512.S2.reg .rsp == some (.ptr 0 8) &&
    writesWithin w512.S2 [(0, 8, 16), (0, 1936, 2040)] &&
    w512.S2.reg .rdi == some (.ptr 0 11808) && w512.S2.reg .rsi == some (.ptr 0 1936) &&
    w512.S2.reg .rbx == some (.ptr 0 11808) &&
    ([Reg64.rbp, .r12, .r13, .r14, .r15].all fun r => w512.S2.reg r == some (.reg r)) &&
    loadSym w512.S2.mem 0 1936 8 == .load 0 496 8 && loadSym w512.S2.mem 0 1944 8 == .load 0 504 8 &&
    loadSym w512.S2.mem 0 1952 8 == .load 0 512 8 && loadSym w512.S2.mem 0 1960 8 == .load 0 6400 8 &&
    loadSym w512.S2.mem 0 1968 8 == .load 0 6408 8 && loadSym w512.S2.mem 0 1976 8 == .load 0 6416 8 &&
    loadSym w512.S2.mem 0 1984 8 == .lit 0 && loadSym w512.S2.mem 0 1992 8 == .lit 8 &&
    loadSym w512.S2.mem 0 2000 8 == .lit 0 && loadSym w512.S2.mem 0 2008 8 == .lit 0 &&
    loadSym w512.S2.mem 0 2016 8 == .lit 4 && loadSym w512.S2.mem 0 2024 8 == .lit 0 &&
    loadSym w512.S2.mem 0 2032 4 == .load 0 128 4) = true := by
  decide +kernel

/-- The niche's test. -/
def nicheS : SBool := .cmp .eq .W64 (.load 0 11808 8) (.lit 18446744073709551615)

theorem f545 : (w545.S0.mem == [] && w545.S0.reg .rsp == some (.ptr 0 16) &&
    w545.S1.reg .rsp == some (.ptr 0 8) && writesWithin w545.S1 [(0, 8, 16)] &&
    w545.S1.reg .rdi == some (.ptr 0 6177) && w545.S1.reg .rsi == some (.ptr 0 11817) &&
    w545.S1.reg .rdx == some (.lit 223) && w545.S1.reg .rbx == some (.ptr 0 6177) &&
    w545.S1.reg .r14 == some (.load 0 11808 8) &&
    w545.S1.reg .rbp == some (.bin .merge .W8 (.reg .rbp) (.un .trunc .W8 (.load 0 11816 1))) &&
    ([Reg64.r12, .r13, .r15].all fun r => w545.S1.reg r == some (.reg r))) = true := by decide +kernel

theorem f554 : (w554.S0.reg .rsp == some (.ptr 0 16) && w554.S0.regions == [19680] &&
    writesWithin w554.S0 [(0, 6168, 6177)] && loadSym w554.S0.mem 0 6168 8 == .reg .r14 &&
    loadSym w554.S0.mem 0 6176 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.reg .rbp))) = true := by decide +kernel

theorem f1062 : (w1062.S0.reg .rsp == some (.ptr 0 16) && w1062.S0.regions == [19680] &&
    writesWithin w1062.S0 [(0, 11808, 11816)] &&
    w1062.S0.reg .rdi == some (.load 0 504 8) && w1062.S0.reg .rbx == some (.load 0 6408 8) &&
    w1062.S0.reg .r14 == some (.load 0 6416 8) && w1062.S0.reg .r15 == some (.load 0 6400 8) &&
    ([Reg64.rbp, .r12, .r13].all fun r => w1062.S0.reg r == some (.reg r))) = true := by decide +kernel

theorem f1068 : (w1068.S0.reg .rsp == some (.ptr 0 16) && w1068.S0.mem == [] && csK w1068.S0 &&
    w1068.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1068.S1 [(0, 8, 16)] && csK w1068.S1 &&
    w1068.S1.reg .rdi == some (.reg .rdi)) = true := by decide +kernel

theorem f1071 : (w1071.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1071.S0 [(0, 8, 16)] && csK w1071.S0 &&
    w1071.S0.reg .rdi == some (.reg .rbx) && w1071.S0.reg .rsi == some (.reg .r14)) = true := by decide +kernel

theorem f1075 : (w1075.S0.reg .rsp == some (.ptr 0 16) && w1075.S0.mem == [] && csK w1075.S0 &&
    w1075.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1075.S1 [(0, 8, 16)] && csK w1075.S1 &&
    w1075.S1.reg .rdi == some (.reg .rbx)) = true := by decide +kernel

theorem f1100 : (w1100.S0.reg .rsp == some (.ptr 0 16) && w1100.S0.mem == [] &&
    w1100.S0.reg .rax == some (.lit 0)) = true := by decide +kernel

end

end X86.Pilot.FvPHdWalks