module

public import X86.Spec.Kit
public import X86.Code.F.Layout_layout_of
public meta import X86.Code.F.Layout_layout_of
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the walks from block 56

To the scan's head (`f362`), a column's scan (`f375`: past the last column, a `None`, a push with room, a push
through `grow_one`; `f375x` past the last column), back from `grow_one` (`f389`), the push (`f392`), to
`stack_offsets` (`f400`). Region 0 is the frame from 16 below RSP (960 bytes); in the scan region 1 is the column's
kappa entry (RCX), in the push the vector's slot (RAX + 8 R13).
-/

namespace X86.Pilot.LayoutOfFinWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

def fc : List Nat := [375, 389, 392, 400, 407, 426, 438, 443, 463, 473, 478, 483]

def SF : SState := (init [960] [(.rsp, .ptr 0 16)]).withAlign 0 4
def S375 : SState := ((init [960, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rcx) 1 0
def S392 : SState := ((init [960, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 0

sym_walk f362 := run code jumps fc 362 SF
sym_walk f375 := run code jumps fc 375 S375
-- Past the last column: the frame alone (the other side reads a column and stops).
sym_walk f375x := run code jumps fc 375 SF
sym_walk f389 := run code jumps fc 389 SF
sym_walk f392 := run code jumps fc 392 S392
sym_walk f400 := run code jumps fc 400 SF

def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem f362_ok : (kps f362.S0 [.rbp, .r14] && f362.S0.reg .rax == some (.lit 8) &&
    f362.S0.reg .rbx == some (.reg .rbp) && f362.S0.reg .rcx == some (.reg .rbp) &&
    f362.S0.reg .rdx == some (.lit 0) && f362.S0.reg .rsi == some (.lit 1) && f362.S0.reg .rsp == some (.ptr 0 16) &&
    f362.S0.reg .r12 == some (.ptr 0 160) && f362.S0.reg .r13 == some (.lit 0) &&
    f362.S0.reg .r15 == some (.bin .add .W64 (.reg .rbp) (.reg .r14)) && loadSym f362.S0.mem 0 160 8 == .lit 0 &&
    loadSym f362.S0.mem 0 168 8 == .lit 8 && loadSym f362.S0.mem 0 176 8 == .lit 0 &&
    writesWithin f362.S0 [(0, 160, 184)] && f362.S0.regions == [960]) = true := by decide +kernel

theorem f375_ok : (kps f375.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r12, .r13, .r14, .r15] &&
    f375.S0.reg .rsp == some (.ptr 0 16) && f375.S0.mem == [] && f375.S0.regions == [960, 16] &&
    kps f375.S1 [.rax, .rdx, .rsi, .rbp, .r12, .r13, .r14, .r15] &&
    f375.S1.reg .rbx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    f375.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) && f375.S1.reg .rsp == some (.ptr 0 16) &&
    f375.S1.mem == [] && f375.S1.regions == [960, 16] &&
    kps f375.S2 [.rax, .rdx, .rsi, .rbp, .r12, .r13, .r15] &&
    f375.S2.reg .rbx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    f375.S2.reg .r14 == some (.load 1 8 8) && f375.S2.reg .rsp == some (.ptr 0 16) &&
    loadSym f375.S2.mem 0 40 8 == .reg .r14 && writesWithin f375.S2 [(0, 40, 48)] &&
    f375.S2.regions == [960, 16] &&
    kps f375.S3 [.rbp, .r12, .r13, .r15] && f375.S3.reg .rdi == some (.reg .r12) &&
    f375.S3.reg .rbx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    f375.S3.reg .r14 == some (.load 1 8 8) && f375.S3.reg .rsp == some (.ptr 0 8) &&
    loadSym f375.S3.mem 0 8 8 == .retAddr && loadSym f375.S3.mem 0 32 8 == .reg .rdx &&
    loadSym f375.S3.mem 0 40 8 == .reg .r14 && writesWithin f375.S3 [(0, 8, 16), (0, 32, 48)] &&
    f375.S3.regions == [960, 16]) = true := by decide +kernel

theorem f375x_ok : (kps f375x.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r12, .r13, .r14, .r15] &&
    f375x.S0.reg .rsp == some (.ptr 0 16) && f375x.S0.mem == [] && f375x.S0.regions == [960]) = true := by
  decide +kernel

theorem f389_ok : (kps f389.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && f389.S0.reg .rax == some (.load 0 168 8) &&
    f389.S0.reg .rdx == some (.load 0 32 8) && f389.S0.reg .rsi == some (.lit 1) &&
    f389.S0.reg .rsp == some (.ptr 0 16) && f389.S0.mem == [] && f389.S0.regions == [960]) = true := by
  decide +kernel

theorem f392_ok : (kps f392.S0 [.rax, .rbx, .rsi, .rbp, .r12, .r15] && f392.S0.reg .rcx == some (.reg .rbx) &&
    f392.S0.reg .rdx == some (.bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.reg .r14)) (.reg .rdx)) &&
    f392.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && f392.S0.reg .r14 == some (.load 0 40 8) &&
    f392.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym f392.S0.mem 0 176 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym f392.S0.mem 1 0 8 == .reg .r14 &&
    writesWithin f392.S0 [(0, 176, 184), (1, 0, 8)] && f392.S0.regions == [960, 8]) = true := by decide +kernel

theorem f400_ok : (kps f400.S0 [.rbx, .rbp, .r13, .r14, .r15] && f400.S0.reg .rdx == some (.reg .r13) &&
    f400.S0.reg .rsi == some (.load 0 168 8) && f400.S0.reg .rdi == some (.ptr 0 520) &&
    f400.S0.reg .r12 == some (.load 0 168 8) && f400.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym f400.S0.mem 0 8 8 == .retAddr && loadSym f400.S0.mem 0 32 8 == .reg .rdx &&
    writesWithin f400.S0 [(0, 8, 16), (0, 32, 40)] && f400.S0.regions == [960]) = true := by decide +kernel

end

end X86.Pilot.LayoutOfFinWalks
