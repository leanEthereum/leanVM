module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Code.F.New_call_10
public import X86.Pilot.NC10Walks
public meta import X86.Code.F.New_call_10
public meta import X86.Sym

/-!
# `New_call_10`'s task turn's walks: after `vec!` split at directive 61, and the outer walks again

`NC10Walks.w56` reads `tasks[t]` and column 0's slice in one environment, which needs them apart (`Pre` does not
say so). These two walks read one each: `w56a` from 56 (`tasks[t]` at RBX) to the cut at 61, `w61` from 61 (the slice
at RAX) to the stage head (86) or the tail (464). `w39b`, `w464b`, `w469b` are `NC10Walks.w39`, `w464`, `w469` again:
a decided check needs a walk's leaf states in its own module.
-/

namespace X86.Pilot.NC10TaskWalks

open X86.Sym X86.Code.F.New_call_10
open X86.Pilot.NC10Walks (keeps)

@[expose] public section

/-- Walk `w56a` from directive 56; region 1 at `.reg .rbx`. -/
def S56a : SState := (init [392, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Walk `w61` from directive 61; region 1 at `.reg .rax`. -/
def S61 : SState := (init [392, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
/-- The tail's walks' start (`w464b`, `w469b`: `NC10Walks.w464`, `w469` again, their leaves' states known here). -/
def S464b : SState := init [392] [(.rsp, .ptr 0 8)]
/-- `NC10Walks.w39`'s start again (walk `w39b`, whose leaves' states this module knows); region 1 at `.reg .r13`. -/
def S39b : SState := (init [392, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0

sym_walk w56a := run code jumps [39, 61, 86, 116, 170, 208, 335, 414, 427, 440, 464] 56 S56a
sym_walk w61 := run code jumps [39, 61, 86, 116, 170, 208, 335, 414, 427, 440, 464] 61 S61
sym_walk w39b := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 39 S39b
sym_walk w464b := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 464 S464b
sym_walk w469b := run code jumps [39, 86, 116, 170, 208, 335, 414, 427, 440, 464] 469 S464b

/-- The stage count as the binary computes it from column 0's length `L` (`(L >> 6) + (L & 63 ≠ 0)`). -/
def nstS (L : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 L (.lit 6)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 L) (.lit 63)) (.lit 1)) (.lit 1) (.lit 0))

/-- `t` times the chunk size, as `w39` computes it. -/
def tS : Sym := .bin .mul .W64 (.reg .r12) (.load 0 136 8)
/-- The chunk's length, `min(chunk size, tasks - t)`. -/
def xS : Sym := .ite (.cmp .ult .W64 (.load 0 136 8) (.bin .sub .W64 (.load 0 128 8) tS)) (.load 0 136 8)
  (.bin .sub .W64 (.load 0 128 8) tS)
/-- `w39`'s trap: an empty chunk. -/
def c39 : SBool := .cmp .eq .W64 (.bin .and .W64 xS xS) (.lit 0)

theorem w39b_ok : (keeps w39b.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w39b.S1.reg .rbx ==
      some (.bin .add .W64 (.load 0 120 8)
        (.bin .mul .W64 (.bin .add .W64 tS (.bin .mul .W64 tS (.lit 2))) (.lit 8))) &&
    w39b.S1.reg .rsi == some (.bin .shl .W64 (.load 1 0 8) (.lit 6)) && w39b.S1.reg .rdi == some (.ptr 0 312) &&
    w39b.S1.reg .rsp == some (.ptr 0 0) && writesWithin w39b.S1 [(0, 0, 8)] && w39b.S1.regions == [392, 8]) = true := by
  decide +kernel

theorem w56a_ok : (keeps w56a.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w56a.S0.reg .rbp == some (.load 1 16 8) && w56a.S0.reg .rsp == some (.ptr 0 8) && w56a.S0.mem == [] &&
    keeps w56a.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w56a.S1.reg .rax == some (.load 1 8 8) && w56a.S1.reg .rbp == some (.load 1 16 8) &&
    w56a.S1.reg .rsp == some (.ptr 0 8) && loadSym w56a.S1.mem 0 24 8 == .load 1 8 8 &&
    writesWithin w56a.S1 [(0, 24, 32)] && w56a.S1.regions == [392, 24]) = true := by
  decide +kernel

theorem w61_ok : (keeps w61.S0 [.rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w61.S0.reg .rsp == some (.ptr 0 8) && loadSym w61.S0.mem 0 176 8 == nstS (.load 1 8 8) &&
    writesWithin w61.S0 [(0, 176, 184)] && w61.S0.regions == [392, 16] &&
    keeps w61.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w61.S1.reg .rax == some (.lit 0) &&
    w61.S1.reg .rbp == some (.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .rbp) (.lit 4))) &&
    w61.S1.reg .rsp == some (.ptr 0 8) && w61.S1.regions == [392, 16] &&
    writesWithin w61.S1 [(0, 16, 24), (0, 32, 40), (0, 80, 96), (0, 112, 120), (0, 152, 160), (0, 168, 184)])
    = true := by
  decide +kernel

/-- The exit's pops. -/
def pops : List (Reg64 × Nat) := [(.rbx, 336), (.r12, 344), (.r13, 352), (.r14, 360), (.r15, 368), (.rbp, 376)]

/-- The next task's head: R12 `t + 1`, `16384 (t + 1)` at frame offset 72. -/
def NextOk (S : SState) : Bool :=
  keeps S [.r13] && S.reg .rsp == some (.ptr 0 8) && S.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    X86.Cfg.symsAt S 0 392 [(72, .bin .add .W64 (.lit 16384) (.load 0 72 8))] && writesWithin S [(0, 72, 80)] &&
    S.regions == [392]

/-- The return: the pops, RSP past the return address. -/
def RetOk (S : SState) : Bool :=
  X86.popsOk S 0 pops && S.reg .rsp == some (.ptr 0 392) && writesWithin S [(0, 72, 80)] && S.regions == [392]

theorem w464b_ok : (NextOk w464b.S0 && RetOk w464b.S1 && csOk w464b.S2 && w464b.S2.reg .rdi == some (.load 0 320 8) &&
    w464b.S2.reg .rsp == some (.ptr 0 0) && writesWithin w464b.S2 [(0, 0, 8)] && w464b.S2.regions == [392]) = true := by
  decide +kernel

theorem w469b_ok : (NextOk w469b.S0 && RetOk w469b.S1) = true := by
  decide +kernel

/-- The words `w61` writes on the way to the stage head. -/
theorem w61_syms : X86.Cfg.symsAt w61.S1 0 392 [(168, .reg .r12),
    (32, .bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .rbp) (.lit 4))), (80, .load 0 72 8), (112, .lit 0),
    (16, .load 0 328 8), (88, .load 0 320 8), (152, .bin .shl .W64 (.reg .r12) (.lit 12)),
    (176, nstS (.load 1 8 8))] = true := by
  decide +kernel

end

end X86.Pilot.NC10TaskWalks
