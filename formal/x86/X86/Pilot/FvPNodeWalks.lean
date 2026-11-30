module

public import X86.Spec.Kit
public import X86.Pilot.FvPOutWalks
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks around the node

Region 0 the stack from 16 below the frame (19680 bytes), RSP at 16 at each start. `w1480` from 1480: the trailing
bytes' check (R13 nonzero: to 1230), the children vector's niche (to 1252), the raw headers' copies to 400 and 432,
the rate to RSP + 8, the call of `__aggregate_with`. From 1230 the trailing check's error: the leanSPHINCS and
leanXMSS buffers' `free`s (`w1230`, `w1236`), the children's drop (`w1242`), their buffer's `free` (`w1248`), the
error's index 1 in RBX's low byte (`w1252`), to the program's drop at 1254.
-/

namespace X86.Pilot.FvPNodeWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPOutWalks (csK)

@[expose] public section

/-- A start: RSP at 16. -/
def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]
/-- At 1480: region 0 16-byte aligned. -/
def S1480 : SState := S0.withAlign 0 4

sym_walk w1480 := run code jumps [1230, 1252] 1480 S1480
sym_walk w1230 := run code jumps [1236] 1230 S0
sym_walk w1236 := run code jumps [1242] 1236 S0
sym_walk w1242 := run code jumps [] 1242 S0
sym_walk w1248 := run code jumps [1252] 1248 S0
sym_walk w1252 := run code jumps [1254] 1252 S0

theorem f1480 : (w1480.S0.reg .rsp == some (.ptr 0 16) && w1480.S0.mem == [] && csK w1480.S0 &&
    w1480.S2.regions == [19680] && w1480.S2.reg .rsp == some (.ptr 0 8) &&
    writesWithin w1480.S2 [(0, 8, 24), (0, 288, 344), (0, 416, 472)] &&
    w1480.S2.reg .rdi == some (.ptr 0 11808) && w1480.S2.reg .rsi == some (.ptr 0 6168) &&
    w1480.S2.reg .rdx == some (.load 0 40 8) && w1480.S2.reg .rcx == some (.load 0 56 8) &&
    w1480.S2.reg .r8 == some (.ptr 0 416) && w1480.S2.reg .r9 == some (.ptr 0 448) &&
    w1480.S2.reg .rbx == some (.ptr 0 11808) && w1480.S2.reg .rbp == some (.load 0 136 8) &&
    ([Reg64.r12, .r13, .r14, .r15].all fun r => w1480.S2.reg r == some (.reg r)) &&
    loadSym w1480.S2.mem 0 16 8 == .load 0 96 8 &&
    loadSym w1480.S2.mem 0 416 8 == .load 0 160 8 && loadSym w1480.S2.mem 0 424 8 == .load 0 168 8 &&
    loadSym w1480.S2.mem 0 432 8 == .load 0 176 8 && loadSym w1480.S2.mem 0 448 8 == .load 0 184 8 &&
    loadSym w1480.S2.mem 0 456 8 == .load 0 192 8 && loadSym w1480.S2.mem 0 464 8 == .load 0 200 8) = true := by
  decide +kernel

theorem f1230 : (w1230.S0.reg .rsp == some (.ptr 0 16) && w1230.S0.mem == [] && csK w1230.S0 &&
    w1230.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1230.S1 [(0, 8, 16)] && csK w1230.S1 &&
    w1230.S1.reg .rdi == some (.load 0 192 8)) = true := by decide +kernel
theorem f1236 : (w1236.S0.reg .rsp == some (.ptr 0 16) && w1236.S0.mem == [] && csK w1236.S0 &&
    w1236.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1236.S1 [(0, 8, 16)] && csK w1236.S1 &&
    w1236.S1.reg .rdi == some (.load 0 168 8)) = true := by decide +kernel
theorem f1242 : (w1242.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1242.S0 [(0, 8, 16)] &&
    w1242.S0.reg .rdi == some (.load 0 144 8) && w1242.S0.reg .rsi == some (.load 0 152 8) &&
    w1242.S0.reg .rbx == some (.load 0 144 8) &&
    ([Reg64.rbp, .r12, .r13, .r14, .r15].all fun r => w1242.S0.reg r == some (.reg r))) = true := by decide +kernel
theorem f1248 : (w1248.S0.reg .rsp == some (.ptr 0 16) && w1248.S0.mem == [] && csK w1248.S0 &&
    w1248.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1248.S1 [(0, 8, 16)] && csK w1248.S1 &&
    w1248.S1.reg .rdi == some (.reg .rbx)) = true := by decide +kernel
theorem f1252 : (w1252.S0.reg .rsp == some (.ptr 0 16) && w1252.S0.mem == [] &&
    w1252.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    ([Reg64.rbp, .r12, .r13, .r14, .r15].all fun r => w1252.S0.reg r == some (.reg r))) = true := by decide +kernel

end

end X86.Pilot.FvPNodeWalks
