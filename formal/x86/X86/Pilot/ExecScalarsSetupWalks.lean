module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the entry's walks, the witness names' check

`wE` (0): the prologue, region 0 the frame from its return slot (1752 bytes, RSP at the return address), region 1
the `Program` (100 bytes at RSI); to 22 (`n ≥ 2`), 50 (`n < 2`) or 1272 (`_212`, `main_frame ≥ MAX_CELLS`). The loop
walks need no stack: `wO` (22, region 0 entry `i`'s first 24 bytes) to 31; `wJ` (31, regions 0 and 1 entries `j` and
`i`) to 37 (lengths equal) or the next `j` (31), `i` (22) or the end (50); `wI` (37, regions 0 and 1 byte `t` of names
`j` and `i`) to 37 (bytes equal), 166 (`_21`, names equal: refuted), or as `wJ`'s next.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

def cutsS : List Nat := [22, 31, 37, 50, 166, 1272]

def SE : SState := (init [1752, 100] [(.rsp, .ptr 0 1744)]).withAlias (.reg .rsi) 1 0
sym_walk wE := run code jumps [22, 31, 37, 50, 166, 1272] 0 SE

def entT : Sym := .bin .add .W64 (.reg .r14) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx)
  (.lit 2))) (.lit 4))
def SO : SState := (init [24] []).withAlias entT 0 0
sym_walk wO := run code jumps [22, 31, 37, 50, 166, 1272] 22 SO

def SJ : SState := ((init [24, 16] []).withAlias (.reg .rsi) 0 0).withAlias (.reg .rdx) 1 0
sym_walk wJ := run code jumps [22, 31, 37, 50, 166, 1272] 31 SJ

def SI : SState := ((init [1, 1] []).withAlias (.bin .add .W64 (.reg .rdi) (.reg .r8)) 0 0).withAlias
  (.bin .add .W64 (.reg .rbp) (.reg .r8)) 1 0
sym_walk wI := run code jumps [22, 31, 37, 50, 166, 1272] 37 SI

/-- Registers a leaf keeps. -/
def keepS (S : SState) (rs : List Reg64) : Bool := rs.all fun q => S.reg q == some (.reg q)

/-- A loop leaf: no write, RSP, R12, R15, RBX, R14 kept. -/
def okS (S : SState) : Bool := writesWithin S [] && keepS S [.rsp, .r12, .r15, .rbx, .r14]

theorem wO_f : (okS wO.S1 && wO.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    wO.S1.reg .rdx == some entT && wO.S1.reg .rsi == some (.reg .r14) && wO.S1.reg .r13 == some (.load 0 16 8) &&
    keepS wO.S1 [.rax]) = true := by decide +kernel

/-- A next-`j` leaf: `RSI += 48`, RAX, RCX, RDX, R13 kept. -/
def nxS (S : SState) : Bool := okS S && S.reg .rsi == some (.bin .add .W64 (.lit 48) (.reg .rsi)) &&
  keepS S [.rax, .rcx, .rdx, .r13]

theorem wJ_f0 : (nxS wJ.S0 && nxS wJ.S1) = true := by decide +kernel

theorem wJ_f2 : (okS wJ.S2 && wJ.S2.reg .rdi == some (.load 0 8 8) && wJ.S2.reg .rbp == some (.load 1 8 8) &&
    wJ.S2.reg .r8 == some (.lit 0) && keepS wJ.S2 [.rax, .rcx, .rdx, .rsi, .r13]) = true := by decide +kernel

theorem wI_f1 : (okS wI.S1 && wI.S1.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) &&
    keepS wI.S1 [.rax, .rcx, .rdx, .rsi, .r13, .rbp, .rdi]) = true := by decide +kernel

theorem wI_f2 : (nxS wI.S2 && nxS wI.S3) = true := by decide +kernel

/-- A prologue leaf (50 or 22): RSP at the frame, writes in the frame, the pushes, the return address kept, frame
words 24, 32, 40, R12 `main_frame`, R15, RBX, R14. -/
def proS (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752, 100] && writesWithin S [(0, 8, 1744)] &&
    loadSym S.mem 0 1696 8 == .reg .rbx && loadSym S.mem 0 1704 8 == .reg .r12 &&
    loadSym S.mem 0 1712 8 == .reg .r13 && loadSym S.mem 0 1720 8 == .reg .r14 &&
    loadSym S.mem 0 1728 8 == .reg .r15 && loadSym S.mem 0 1736 8 == .reg .rbp &&
    loadSym S.mem 0 1744 8 == .load 0 1744 8 && loadSym S.mem 0 32 8 == .reg .rsi &&
    loadSym S.mem 0 40 8 == .reg .rdi && loadSym S.mem 0 48 8 == .load 1 16 8 && S.reg .r12 == some (.load 1 96 4) &&
    S.reg .r15 == some (.reg .r8) && S.reg .rbx == some (.reg .rcx) && S.reg .r14 == some (.reg .rdx)

theorem wE_f : (proS wE.S1 && proS wE.S2 && wE.S2.reg .rcx == some (.lit 1) &&
    wE.S2.reg .rax == some (.bin .add .W64 (.reg .rcx) (.lit 1))) = true := by decide +kernel

end

end X86.Pilot.ExecScalarsSetup
