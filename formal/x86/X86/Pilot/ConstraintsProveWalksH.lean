module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public meta import X86.Code.F.Constraints_prove
public meta import X86.Code.F.New_call_12
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `constraints::prove`: the fold's head walks, through the division

`wFa` from 656 to the division at 686 (as `ConstraintsProveWalksF.w656` but cut at 729), its third leaf's chunk
and dividend decided; `wFb` from 687 past the division (`divState` of `wFa`'s third leaf) to `dispatch`'s call (back
at 702).
-/

namespace X86.Pilot.ConstraintsProveWalksH

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The cuts. -/
def J : List Nat := [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834]

/-- The cuts of `wFa`: also 729 (`tau ≤ m`), so its leaves make no call. -/
def Ja : List Nat := [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 729, 766, 819, 834]

/-- From 656; regions 1 at `.reg .r13` (table `t`). -/
def SF : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0

sym_walk wFa := run code jumps Ja 656 SF
sym_walk wFb := run code jumps J 687 ((divState .W64 .r8 (leafState (run code jumps Ja 656 SF) 2 SF)).getD SF)

/-- `half`, the chunk, the tasks (`ceil(half / chunk)`). -/
def hS : Sym := .bin .shr .W64 (.load 1 16 8) (.lit 1)
def cS : Sym := .ite (.not (.cmp .ult .W64 (.load 1 16 8) (.lit 2048))) (.lit 128)
  (.bin .add .W64 hS (.ite (.cmp .ult .W64 hS (.lit 1)) (.lit 1) (.lit 0)))
def nS : Sym := .bin .udiv .W64 (.bin .sub .W64 (.bin .add .W64 cS hS) (.lit 1)) cS

theorem wFa_ok : (wFa.S2.getR (.low .rdx .W64) == some (.lit 0) && wFa.S2.reg .r8 == some cS &&
    (divState .W64 .r8 wFa.S2).isSome) = true := by
  decide +kernel

theorem lFa : leafState (run code jumps Ja 656 SF) 2 SF = wFa.S2 := by rw [wFa]; rfl

/-- The splat of `r` (frame 736) at frame 320. -/
def splat (S : SState) : Bool :=
  (List.range 16).all fun i => loadSym S.mem 0 (352 + 8 * i) 8 == .load 0 (768 + 8 * (i % 4)) 8

theorem wFb_ok : (keeps wFb.S0 [.rbx, .rbp, .r13] && wFb.S0.reg .rdx == some (.ptr 0 232) &&
    wFb.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_12.sym)) &&
    wFb.S0.reg .rdi == some nS && wFb.S0.reg .rsp == some (.ptr 0 24) && wFb.S0.reg .r12 == some (.reg .rcx) &&
    wFb.S0.reg .r14 == some hS && wFb.S0.reg .r15 == some (.load 1 16 8) &&
    loadSym wFb.S0.mem 0 24 8 == .retAddr &&
    loadSym wFb.S0.mem 0 232 8 == .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 hS (.lit 7)) &&
    loadSym wFb.S0.mem 0 240 8 == .bin .sub .W64 (.load 1 16 8) hS &&
    loadSym wFb.S0.mem 0 248 8 == .ptr 0 528 && loadSym wFb.S0.mem 0 256 8 == .ptr 0 352 &&
    loadSym wFb.S0.mem 0 264 8 == .load 1 8 8 && loadSym wFb.S0.mem 0 272 8 == cS &&
    loadSym wFb.S0.mem 0 280 8 == hS && loadSym wFb.S0.mem 0 288 8 == nS && splat wFb.S0 &&
    loadSym wFb.S0.mem 0 528 8 == cS &&
    writesWithin wFb.S0 [(0, 24, 32), (0, 232, 296), (0, 352, 480), (0, 528, 536)] &&
    wFb.S0.regions == [832, 72]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksH
