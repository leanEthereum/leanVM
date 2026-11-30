module

public import X86.Pilot.AHxArWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 4 (`AllocArm`): the walks

`w148` (`.L_2`): `ptr` (the hint's `u32` at 4, region 1) to frame offset 56, `k_word_at(pages, len, fp, sel, what)`
(the `Mem`'s pages, region 2). `w159`: its `Err` returned (the box in RDX), or `log_below(g, x, MAX_CELLS)`. `w166`:
not found, or `k` past `sizes.len()` (the cut at 660, `.L_4`), or the cut at 172 with `sizes`' pointer in RCX and `k`
in RAX. `w172`: `sizes[k]`, read through an alias (region 1, the `u32` at `RCX + 4 RAX`), and the cut at 343. Region 0
is the frame, RSP 8 into it.
-/

namespace X86.Pilot.AHxAa

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint
open X86.Pilot.AHxAr (keeps)

@[expose] public section

def S148 : SState := init [216, 40, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S159 : SState := init [216] [(.rsp, .ptr 0 8)]
def S166 : SState := init [216, 40] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]
/-- `sizes[k]`'s address. -/
def pS : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 4))
def S172 : SState := (init [216, 4] [(.rsp, .ptr 0 8)]).withAlias pS 1 0

sym_walk w148 := run code jumps [] 148 S148
sym_walk w159 := run code jumps [] 159 S159
sym_walk w166 := run code jumps [660, 172] 166 S166
sym_walk w172 := run code jumps [343] 172 S172

theorem w148_ok : (w148.S0.reg .rbx == some (.reg .rcx) && w148.S0.reg .rcx == some (.load 1 8 4) &&
    w148.S0.reg .rdx == some (.un .trunc .W32 (.reg .r14)) && w148.S0.reg .rsi == some (.load 2 16 8) &&
    w148.S0.reg .rdi == some (.load 2 8 8) && w148.S0.reg .rsp == some (.ptr 0 0) &&
    w148.S0.reg .rbp == some (.ptr 2 0) && w148.S0.reg .r13 == some (.ptr 1 0) && keeps w148.S0 [.r12, .r14] &&
    loadSym w148.S0.mem 0 0 8 == .retAddr && loadSym w148.S0.mem 0 56 4 == .load 1 4 4 &&
    writesWithin w148.S0 [(0, 0, 8), (0, 56, 60)] && w148.S0.regions == [216, 40, 24]) = true := by
  decide +kernel

theorem w159_ok : (w159.S0.reg .rax == some (.reg .rdx) && w159.S0.reg .rsp == some (.ptr 0 216) &&
    popsOk w159.S0 0 pushes && writesWithin w159.S0 [] && w159.S0.regions == [216] &&
    w159.S1.reg .rdx == some (.lit 268435456) && w159.S1.reg .rsi == some (.reg .rdx) &&
    w159.S1.reg .rdi == some (.reg .rbx) && w159.S1.reg .rsp == some (.ptr 0 0) &&
    w159.S1.reg .r15 == some (.reg .rdx) && keeps w159.S1 [.rbx, .rbp, .r12, .r13, .r14] &&
    loadSym w159.S1.mem 0 0 8 == .retAddr && writesWithin w159.S1 [(0, 0, 8)] &&
    w159.S1.regions == [216]) = true := by
  decide +kernel

theorem w166_ok : (w166.S0.reg .rsp == some (.ptr 0 8) && writesWithin w166.S0 [] && w166.S0.regions == [216, 40] &&
    keeps w166.S0 [.r15] &&
    w166.S1.reg .rsp == some (.ptr 0 8) && writesWithin w166.S1 [] && w166.S1.regions == [216, 40] &&
    keeps w166.S1 [.r15] &&
    w166.S2.reg .rsp == some (.ptr 0 8) && w166.S2.reg .rax == some (.un .trunc .W32 (.reg .rdx)) &&
    w166.S2.reg .rcx == some (.load 1 24 8) && keeps w166.S2 [.rbx, .rbp, .r12, .r14] &&
    writesWithin w166.S2 [] && w166.S2.regions == [216, 40]) = true := by
  decide +kernel

theorem w172_ok : (w172.S0.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w172.S0.reg .rdx == some (.bin .add .W64 (.lit 40) (.reg .r12)) && w172.S0.reg .rsi == some (.reg .rbx) &&
    w172.S0.reg .rdi == some (.reg .rbp) && w172.S0.reg .rsp == some (.ptr 0 8) &&
    w172.S0.reg .r8 == some (.load 0 56 4) && w172.S0.reg .r9 == some (.load 1 0 4) &&
    writesWithin w172.S0 [] && w172.S0.regions == [216, 4]) = true := by
  decide +kernel

end

end X86.Pilot.AHxAa
