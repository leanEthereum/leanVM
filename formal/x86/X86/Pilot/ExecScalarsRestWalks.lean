module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the end's walks after the copy

Region 0 is the frame from its return slot (`F8`, 1752 bytes: RSP at 8). `wR0` (1111, region 1 the result's 248
bytes through R15): the result's words 24, 232, 240 (R14, R12, RBX), then `free(RBP)` (the hints table, frame word
440 nonzero) or 1118. The vectors' frees `wV j` from 1118 (`next`, capacity at frame word 912), 1123 (the links'
slots, 296), 1128 (`chains`, 328), 1133 (`edges`, 352, through `jmp _209`): to `free` of the pointer 8 above or to
the next cut. `wD` (1259): the `GPow`'s drop glue on frame 640. `wE` (1263): the pops and the return.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

def cutsR : List Nat := [1118, 1123, 1128, 1133, 1259, 1263]

/-- At 1111, region 1 the result (R15). -/
def SR0 : SState := (init [1752, 248] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
/-- The frame alone. -/
def SF : SState := init [1752] [(.rsp, .ptr 0 8)]

sym_walk wR0 := run code jumps cutsR 1111 SR0
sym_walk wV0 := run code jumps cutsR 1118 SF
sym_walk wV1 := run code jumps cutsR 1123 SF
sym_walk wV2 := run code jumps cutsR 1128 SF
sym_walk wV3 := run code jumps cutsR 1133 SF
sym_walk wD := run code jumps cutsR 1259 SF
sym_walk wE := run code jumps cutsR 1263 SF

/-- A capacity tested zero (offset `c` from `F8`). -/
def zc (c : Nat) : SBool := .cmp .eq .W64 (.load 0 c 8) (.lit 0)

/-- The leaf at the next cut: nothing written, RSP kept. -/
def cutOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 8) && writesWithin S [] && S.regions == [1752]

/-- The leaf at `free`'s call on the pointer at `p`: the return address written. -/
def callOk (S : SState) (p : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.load 0 p 8) && writesWithin S [(0, 0, 8)] &&
    S.regions == [1752]

/-- The writes of `wR0`: the result's words 24, 232, 240. -/
def outW (S : SState) : Bool :=
  loadSym S.mem 1 24 8 == .reg .r14 && loadSym S.mem 1 232 8 == .reg .r12 && loadSym S.mem 1 240 8 == .reg .rbx

theorem wR0_f : (wR0.S0.reg .rsp == some (.ptr 0 8) && wR0.S0.regions == [1752, 248] &&
    writesWithin wR0.S0 [(1, 24, 32), (1, 232, 248)] && wR0.S1.reg .rsp == some (.ptr 0 0) &&
    wR0.S1.reg .rdi == some (.reg .rbp) && wR0.S1.regions == [1752, 248] &&
    writesWithin wR0.S1 [(0, 0, 8), (1, 24, 32), (1, 232, 248)] && outW wR0.S1) = true := by decide +kernel

theorem wV0_f : (cutOk wV0.S0 && callOk wV0.S1 928) = true := by decide +kernel
theorem wV1_f : (cutOk wV1.S0 && callOk wV1.S1 312) = true := by decide +kernel
theorem wV2_f : (cutOk wV2.S0 && callOk wV2.S1 344) = true := by decide +kernel
theorem wV3_f : (cutOk wV3.S0 && callOk wV3.S1 368) = true := by decide +kernel

theorem wD_f : (wD.S0.reg .rsp == some (.ptr 0 0) && wD.S0.reg .rdi == some (.ptr 0 648) &&
    writesWithin wD.S0 [(0, 0, 8)] && wD.S0.regions == [1752]) = true := by decide +kernel

theorem wE_f : (wE.S0.reg .rsp == some (.ptr 0 1752) && wE.S0.mem == [] &&
    popsOk wE.S0 0 [(.rbx, 1696), (.r12, 1704), (.r13, 1712), (.r14, 1720), (.r15, 1728), (.rbp, 1736)]) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsRest
