module

public import X86.Pilot.FvPHSWalks
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of a new hint group

Region 0 the stack from 16 below the frame (19680 bytes), RSP at 16. `w213z` (no group, nothing else known): to 264.
`w264`: the record's registers saved, `malloc(40)`. `w274` (region 1 the new block at RAX): the `RHint` stored, to 296
or the groups' `grow_one`. `w296` (region 1 the new group's element): the element stored, the count, to 307.
-/

namespace X86.Pilot.FvPHCWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPGOpWalks (keepR tr)
open X86.Pilot.FvPHSWalks (at264 stRs c0)

@[expose] public section

def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]

sym_walk w213z := run code jumps [250, 264] 213 S0

theorem f213z : (at264 w213z.S0 && w213z.S0.regions == [19680]) = true := by decide +kernel

sym_walk w264 := run code jumps [] 264 S0

/-- The call leaf: the record's registers moved and saved at 32, 40, 56 and 96, `malloc(40)`. -/
theorem f264c : (w264.S0.reg .rsp == some (.ptr 0 8) && w264.S0.regions == [19680] &&
    w264.S0.reg .rdi == some (.lit 40) && keepR w264.S0 [.rbp, .r15] &&
    writesWithin w264.S0 [(0, 8, 16), (0, 32, 40), (0, 40, 48), (0, 56, 64), (0, 96, 100)] &&
    loadSym w264.S0.mem 0 32 8 == .reg .rbx && loadSym w264.S0.mem 0 40 8 == .reg .r11 &&
    loadSym w264.S0.mem 0 56 8 == .reg .r8 && loadSym w264.S0.mem 0 96 4 == tr .W32 .rdi &&
    w264.S0.reg .rbx == some (.reg .r9) && w264.S0.reg .r12 == some (.reg .r13) &&
    w264.S0.reg .r13 == some (tr .W32 .r10)) = true := by decide +kernel

def S274 : SState := (init [19680, 40] [(.rsp, .ptr 0 16)]).withAlias (.reg .rax) 1 0

sym_walk w274 := run code jumps [296] 274 S274

/-- The new block null. -/
def cN : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)
/-- The groups' vector not full. -/
def cF : SBool := .not (.cmp .eq .W64 (.reg .rbp) (.load 0 6400 8))

/-- The `RHint`'s 40 bytes as the decode stores them. -/
def recW (S : SState) : Bool :=
  loadSym S.mem 1 0 4 == .load 0 112 4 && loadSym S.mem 1 4 4 == .load 0 80 4 &&
    loadSym S.mem 1 8 4 == .un .trunc .W32 (.reg .r13) && loadSym S.mem 1 12 4 == tr .W32 .r12 &&
    loadSym S.mem 1 16 4 == tr .W32 .rbx && loadSym S.mem 1 20 4 == .un .trunc .W32 (.load 0 40 8) &&
    loadSym S.mem 1 24 8 == .load 0 32 8 && loadSym S.mem 1 32 4 == .un .trunc .W32 (.load 0 56 8) &&
    loadSym S.mem 1 36 4 == .load 0 88 4

/-- The record's word at 24 as two `u32`s. -/
def recW2 (S : SState) : Bool :=
  loadSym S.mem 1 24 4 == .un (.bytes 0 4) .W64 (.load 0 32 8) &&
    loadSym S.mem 1 28 4 == .un (.bytes 4 4) .W64 (.load 0 32 8)

theorem f274b : recW2 w274.S1 = true := by decide +kernel

theorem f274cb : recW2 w274.S2 = true := by decide +kernel

theorem f274 : (w274.S1.reg .rsp == some (.ptr 0 16) && w274.S1.regions == [19680, 40] &&
    keepR w274.S1 [.rbp, .r15] && writesWithin w274.S1 [(1, 0, 40)] && recW w274.S1 &&
    w274.S1.reg .r14 == some (.reg .rax)) = true := by decide +kernel

theorem f274c : (w274.S2.reg .rsp == some (.ptr 0 8) && w274.S2.regions == [19680, 40] &&
    w274.S2.reg .rdi == some (.ptr 0 6400) && keepR w274.S2 [.rbp, .r15] &&
    writesWithin w274.S2 [(0, 8, 16), (1, 0, 40)] && recW w274.S2 &&
    w274.S2.reg .r14 == some (.reg .rax)) = true := by decide +kernel

def S296 : SState := (init [19680, 32] [(.rsp, .ptr 0 16)]).withAlias (.bin .add .W64 (.load 0 6408 8) (.reg .r15)) 1 0

sym_walk w296 := run code jumps [307] 296 S296

theorem f296 : (w296.S0.reg .rsp == some (.ptr 0 16) && w296.S0.regions == [19680, 32] &&
    writesWithin w296.S0 [(0, 40, 48), (0, 6416, 6424), (1, 0, 4), (1, 8, 32)] &&
    loadSym w296.S0.mem 1 0 4 == .load 0 96 4 && loadSym w296.S0.mem 1 8 8 == .lit 1 &&
    loadSym w296.S0.mem 1 16 8 == .reg .r14 && loadSym w296.S0.mem 1 24 8 == .lit 1 &&
    loadSym w296.S0.mem 0 6416 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w296.S0.mem 0 40 8 == .load 0 6408 8 && w296.S0.reg .rdi == some (.load 0 96 4)) = true := by
  decide +kernel

end

end X86.Pilot.FvPHCWalks
