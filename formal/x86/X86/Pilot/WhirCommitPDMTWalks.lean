module

public import X86.Spec.Kit
public import X86.Pilot.WhirCommitWalks
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks of a turn of the tree's loop

`w549`: back from `from_elem`, the closure `[&children, parents, 1024, len, ceil(len / 1024)]` at `G + 336` and the
call of `dispatch`. `w564`: back from `dispatch`, the capacity test: to the push (leaf 0) or `grow_one` (leaf 1).
`w568`: back from `grow_one`, to the push. `w569`: the push (the new level's header as region 1), back to the loop's
head (leaf 0; the length's overflow to the return, leaf 1).
-/

namespace X86.Pilot.WhirCommitPDMTWalks

open X86 X86.Sym X86.Code.F.Whir_commit_words
open X86.Pilot.WhirCommitWalks (keeps t24L)

@[expose] public section

/-- In a turn. -/
def Z549 : SState := (init [1168] [(.r12, .ptr 0 128), (.r13, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- At the push: the new level's header as region 1, `out` as region 2. -/
def Z569 : SState := (((init [1168, 24, 64] [(.r12, .ptr 0 128), (.r13, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0
  4).withAlias (.bin .add .W64 (.lit 24) (.bin .add .W64 (.reg .r15) (.reg .r14))) 1 24).withAlias (.load 0 296 8) 2 0

/-- The length's low ten bits. -/
def lo10 : Sym := .bin .and .W32 (.un .trunc .W32 (.load 0 144 8)) (.lit 1023)
/-- `ceil(len / 1024)`. -/
def nchS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.load 0 144 8) (.lit 10))
  (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 lo10 (.lit 1)) (.lit 1) (.lit 0))

sym_walk w549 := run code jumps [538, 569] 549 Z549
sym_walk w564 := run code jumps [538, 569] 564 Z549
sym_walk w568 := run code jumps [538, 569] 568 Z549
sym_walk w569 := run code jumps [538, 569] 569 Z569

theorem w549_ok : (keeps w549.S0 [.rbx, .rbp, .r14, .r15] && w549.S0.reg .rdx == some (.ptr 0 352) &&
    w549.S0.reg .rsi == some (.un .trunc .W32 (.label t24L)) && w549.S0.reg .rdi == some nchS &&
    w549.S0.reg .rsp == some (.ptr 0 8) && w549.S0.reg .r12 == some (.ptr 0 128) &&
    w549.S0.reg .r13 == some (.ptr 0 352) && loadSym w549.S0.mem 0 8 8 == .retAddr &&
    loadSym w549.S0.mem 0 352 8 == .reg .rbx && loadSym w549.S0.mem 0 360 8 == .load 0 136 8 &&
    loadSym w549.S0.mem 0 368 8 == .lit 1024 && loadSym w549.S0.mem 0 376 8 == .load 0 144 8 &&
    writesWithin w549.S0 [(0, 8, 16), (0, 352, 392)] && w549.S0.regions == [1168]) = true := by
  decide +kernel

theorem w564_ok : (keeps w564.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r14, .r15] &&
    w564.S0.reg .rsp == some (.ptr 0 16) && w564.S0.reg .r12 == some (.ptr 0 128) &&
    w564.S0.reg .r13 == some (.ptr 0 352) && w564.S0.mem == [] && w564.S0.regions == [1168] &&
    keeps w564.S1 [.rbx, .rbp, .r14, .r15] && w564.S1.reg .rdi == some (.ptr 0 32) &&
    w564.S1.reg .rsp == some (.ptr 0 8) && w564.S1.reg .r12 == some (.ptr 0 128) &&
    w564.S1.reg .r13 == some (.ptr 0 352) && loadSym w564.S1.mem 0 8 8 == .retAddr &&
    writesWithin w564.S1 [(0, 8, 16)] && w564.S1.regions == [1168]) = true := by
  decide +kernel

theorem w568_ok : (keeps w568.S0 [.rbx, .rbp, .r14] && w568.S0.reg .r15 == some (.load 0 40 8) &&
    w568.S0.reg .rsp == some (.ptr 0 16) && w568.S0.reg .r12 == some (.ptr 0 128) &&
    w568.S0.reg .r13 == some (.ptr 0 352) && w568.S0.mem == [] && w568.S0.regions == [1168]) = true := by
  decide +kernel

theorem w569_ok : (keeps w569.S0 [.r15] &&
    w569.S0.reg .rax == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.reg .r15) (.reg .r14))) &&
    w569.S0.reg .rbx == some (.bin .add .W64 (.reg .r15) (.reg .r14)) &&
    w569.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w569.S0.reg .rsp == some (.ptr 0 16) &&
    w569.S0.reg .r12 == some (.ptr 0 128) && w569.S0.reg .r13 == some (.ptr 0 352) &&
    w569.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    loadSym w569.S0.mem 0 48 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w569.S0.mem 1 0 8 == .load 0 128 8 && loadSym w569.S0.mem 1 8 8 == .load 0 136 8 &&
    loadSym w569.S0.mem 1 16 8 == .load 0 144 8 && writesWithin w569.S0 [(0, 48, 56), (1, 0, 24)] &&
    w569.S0.regions == [1168, 24, 64]) = true := by
  decide +kernel

theorem w564_ww : (writesWithin w564.S0 [] && writesWithin w568.S0 []) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitPDMTWalks
