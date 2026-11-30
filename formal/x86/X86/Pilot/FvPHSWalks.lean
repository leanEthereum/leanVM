module

public import X86.Spec.Kit
public import X86.Pilot.FvPHWalks
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of the hints' store

Region 0 the stack from 16 below the frame (19680 bytes), RSP at 16. `w213` (`S213`, `n > 0` groups): region 1 the
last group's element (32 bytes; RAX its start, R15 its end); to 264 (no group, RAX null, another pc), 250 (room) or
the last group's `grow_one`. `w250` (`S250`): region 1 the element (R15 its end), region 2 the `RHint`'s slot (RAX +
8 RCX); the 40-byte store, the length, to 307.
-/

namespace X86.Pilot.FvPHSWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPGOpWalks (keepR tr)

@[expose] public section

/-- `32 n` plus the groups' pointer (the copy at 24). -/
def eE : Sym := .bin .add .W64 (.bin .shl .W64 (.load 0 6416 8) (.lit 5)) (.load 0 40 8)
/-- The last element: RAX at 222. -/
def eT : Sym := .bin .add .W64 (.lit 18446744073709551584) eE
/-- The elements' end: R15 at 227. -/
def eR : Sym := .bin .add .W64 (.load 0 40 8) (.bin .shl .W64 (.load 0 6416 8) (.lit 5))

def S213 : SState := ((init [19680, 32] [(.rsp, .ptr 0 16)]).withAlias eT 1 0).withAlias eR 1 32

sym_walk w213 := run code jumps [250, 264] 213 S213

/-- No group. -/
def c0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 6416 8) (.load 0 6416 8)) (.lit 0)
/-- The last element null. -/
def c1 : SBool := .cmp .eq .W64 (.bin .and .W64 eT eT) (.lit 0)
/-- Another pc. -/
def c2 : SBool := .not (.cmp .eq .W32 (.load 1 0 4) (.reg .rdi))
/-- The last group's vector not full. -/
def c3 : SBool := .not (.cmp .eq .W64 (.load 1 24 8) (.load 1 8 8))

/-- The store's slot: RAX + 8 RCX. -/
def sl : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rcx) (.lit 8))

/-- The record's registers the store reads. -/
def stRs : List Reg64 := [.rbx, .rdi, .r8, .r9, .r10, .r11, .r13]

theorem f213 : (w213.S3.reg .rsp == some (.ptr 0 16) && w213.S3.mem == [] && w213.S3.regions == [19680, 32] &&
    keepR w213.S3 stRs && w213.S3.reg .rax == some (.load 1 16 8) &&
    w213.S3.reg .rcx == some (.bin .add .W64 (.load 1 24 8) (.bin .mul .W64 (.load 1 24 8) (.lit 4))) &&
    w213.S3.reg .rdx == some (.load 0 112 4) && w213.S3.reg .r14 == some (.load 1 24 8) &&
    w213.S3.reg .r15 == some eR) = true := by decide +kernel

/-- The call leaf: `grow_one` on the last group's vector at R15 - 24; RBX, R13 and EDI saved at 32, 56 and 96, the
record's registers moved to callee-saved ones. -/
theorem f213c : (w213.S4.reg .rsp == some (.ptr 0 8) && w213.S4.regions == [19680, 32] &&
    w213.S4.reg .rdi == some (.bin .add .W64 eR (.lit 18446744073709551592)) &&
    writesWithin w213.S4 [(0, 8, 16), (0, 32, 40), (0, 56, 64), (0, 96, 100)] &&
    loadSym w213.S4.mem 0 32 8 == .reg .rbx && loadSym w213.S4.mem 0 56 8 == .reg .r13 &&
    loadSym w213.S4.mem 0 96 4 == tr .W32 .rdi && w213.S4.reg .rbx == some (.reg .r9) &&
    w213.S4.reg .rbp == some (tr .W32 .r10) && w213.S4.reg .r12 == some (.reg .r8) &&
    w213.S4.reg .r13 == some (.reg .r11) && w213.S4.reg .r14 == some (.load 1 24 8) &&
    w213.S4.reg .r15 == some eR) = true := by decide +kernel

/-- The leaves to 264 (a new group): RBP the groups' count, R15 32 times it, nothing written, the record's registers
kept. -/
def at264 (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 16) && S.mem == [] && keepR S stRs &&
    S.reg .rbp == some (.load 0 6416 8) && S.reg .r15 == some (.bin .shl .W64 (.load 0 6416 8) (.lit 5))

theorem f264 : (at264 w213.S0 && at264 w213.S1 && at264 w213.S2) = true := by decide +kernel

def S250 : SState := ((init [19680, 32, 40] [(.rsp, .ptr 0 16)]).withAlias (.reg .r15) 1 32).withAlias sl 2 0

sym_walk w250 := run code jumps [307] 250 S250

theorem f250 : (w250.S0.reg .rsp == some (.ptr 0 16) && w250.S0.regions == [19680, 32, 40] &&
    keepR w250.S0 stRs && writesWithin w250.S0 [(1, 24, 32), (2, 0, 40)] &&
    loadSym w250.S0.mem 1 24 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w250.S0.mem 2 0 4 == tr .W32 .rdx && loadSym w250.S0.mem 2 4 4 == .load 0 80 4 &&
    loadSym w250.S0.mem 2 8 4 == tr .W32 .r10 && loadSym w250.S0.mem 2 12 4 == tr .W32 .r13 &&
    loadSym w250.S0.mem 2 16 4 == tr .W32 .r9 && loadSym w250.S0.mem 2 20 4 == tr .W32 .r11 &&
    loadSym w250.S0.mem 2 24 8 == .reg .rbx && loadSym w250.S0.mem 2 24 4 == .un (.bytes 0 4) .W64 (.reg .rbx) &&
    loadSym w250.S0.mem 2 28 4 == .un (.bytes 4 4) .W64 (.reg .rbx) &&
    loadSym w250.S0.mem 2 32 4 == tr .W32 .r8 && loadSym w250.S0.mem 2 36 4 == .load 0 88 4) = true := by
  decide +kernel

end

end X86.Pilot.FvPHSWalks
