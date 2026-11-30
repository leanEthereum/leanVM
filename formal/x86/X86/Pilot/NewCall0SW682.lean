module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `New_call`'s walks through a `cmov`'d pointer: the path's children (682) and the siblings (1092)

At 693 (1102) the children are loaded through RAX and RCX, each selected by `cmovae` (`cmove`) on a bit of the leaf
index: `w682c` (`w1092c`) runs to the loads with 693 (1102) a cut, each selected pointer an `ite`; `w693a`, `w693b`
(`w1102a`, `w1102b`) run from the loads to `malloc`, one per value of the bit, the sibling an alias region.
-/

namespace X86.Pilot.NewCall0SW682

open X86.Sym X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0WBase

@[expose] public section

/-- The path's selector at 693: bit `z - 1` of the leaf index (at 24) clear. -/
def c682 : SBool :=
  .not (.cmp .bit .W64 (.load 0 40 8) (.un (.zext .W8) .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r14)
    (.lit 18446744073709551615)))))

/-- The tree's selector at 1102: bit `z - 1` of the leaf index (R13) clear. -/
def c1092 : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.bin .shl .W64 (.reg .r14) (.un .trunc .W32 (.bin .add .W64 (.reg .r12)
    (.lit 18446744073709551615)))) (.reg .r13)) (.lit 0)

/-- Walk `w682c` from directive 682 to the loads at 693. -/
def S682c : SState :=
  (init [3392] [(.r13, .ptr 0 912), (.r15, .ptr 0 272), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4

/-- Walk `w693a` from the loads at 693, the bit clear: the node at 256 left, the sibling (R12) right. -/
def S693a : SState := ((init [3392, 16] [(.rax, .ptr 0 272), (.rcx, .reg .r12), (.r13, .ptr 0 912), (.r15, .ptr 0 272),
    (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1 0

/-- Walk `w693b` from the loads at 693, the bit set: the sibling (R12) left, the node at 256 right. -/
def S693b : SState := ((init [3392, 16] [(.rax, .reg .r12), (.rcx, .ptr 0 272), (.r13, .ptr 0 912), (.r15, .ptr 0 272),
    (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1 0

/-- Walk `w1092c` from directive 1092 to the loads at 1102. -/
def S1092c : SState := (init [3392] [(.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4

/-- Walk `w1102a` from the loads at 1102, the bit clear: the node at 256 left, the sibling (R15) right. -/
def S1102a : SState := ((init [3392, 16] [(.rax, .ptr 0 272), (.rcx, .reg .r15), (.rbx, .ptr 0 2256),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0

/-- Walk `w1102b` from the loads at 1102, the bit set: the sibling (R15) left, the node at 256 right. -/
def S1102b : SState := ((init [3392, 16] [(.rax, .reg .r15), (.rcx, .ptr 0 272), (.rbx, .ptr 0 2256),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0

end

end X86.Pilot.NewCall0SW682
