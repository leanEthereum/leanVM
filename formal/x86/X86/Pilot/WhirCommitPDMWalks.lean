module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.WhirCommitWalks
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walk of the tree's loop head

`y538`: from directive 538 (the frame, the last level's length word as region 1 at RAX - 8, `out` as region 2), the
last level with one node ends the loop: `ProverData` written to `out`, the pushes popped, the return (leaf 0);
else `from_elem` of the next level (leaf 1).
-/

namespace X86.Pilot.WhirCommitPDMWalks

open X86 X86.Sym X86.Code.F.Whir_commit_words

@[expose] public section

/-- At the loop head. -/
def Y538 : SState := (((init [1168, 8, 64] [(.r12, .ptr 0 128), (.r13, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0
  4).withAlias (.reg .rax) 1 8).withAlias (.load 0 296 8) 2 0

/-- The pushes' words in region 0. -/
def popsW : List (Reg64 × Nat) := [(.rbx, 1096), (.r12, 1104), (.r13, 1112), (.r14, 1120), (.r15, 1128), (.rbp, 1136)]

sym_walk y538 := run code jumps [538] 538 Y538

theorem y538_ok : (popsOk y538.S0 0 popsW && y538.S0.reg .rsp == some (.ptr 0 1152) &&
    loadSym y538.S0.mem 2 56 8 == .load 0 288 8 && loadSym y538.S0.mem 2 48 8 == .load 0 208 8 &&
    loadSym y538.S0.mem 2 16 8 == .load 0 104 8 && loadSym y538.S0.mem 2 8 8 == .load 0 56 8 &&
    loadSym y538.S0.mem 2 0 8 == .bin .shl .W64 (.load 0 112 8) (.lit 12) &&
    loadSym y538.S0.mem 2 32 8 == .load 0 40 8 && loadSym y538.S0.mem 2 24 8 == .load 0 32 8 &&
    loadSym y538.S0.mem 2 40 8 == .load 0 48 8 && writesWithin y538.S0 [(2, 0, 64)] &&
    y538.S0.regions == [1168, 8, 64]) = true := by
  decide +kernel

/-- Leaf 1: `from_elem(&mut G[112], &G[336], len / 2)`, the element 32 zero bytes. -/
theorem y538_ok1 : (y538.S1.reg .rbx == some (.reg .rbx) && y538.S1.reg .rbp == some (.reg .rbp) &&
    y538.S1.reg .r14 == some (.reg .r14) && y538.S1.reg .r15 == some (.reg .r15) &&
    y538.S1.reg .rdx == some (.bin .shr .W64 (.load 1 0 8) (.lit 1)) && y538.S1.reg .rsi == some (.ptr 0 352) &&
    y538.S1.reg .rdi == some (.ptr 0 128) && y538.S1.reg .rsp == some (.ptr 0 8) &&
    y538.S1.reg .r12 == some (.ptr 0 128) && y538.S1.reg .r13 == some (.ptr 0 352) &&
    loadSym y538.S1.mem 0 8 8 == .retAddr && writesWithin y538.S1 [(0, 8, 16), (0, 352, 384)] &&
    y538.S1.regions == [1168, 8, 64]) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitPDMWalks
