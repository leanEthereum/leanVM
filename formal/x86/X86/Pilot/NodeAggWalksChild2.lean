module

public import X86.Pilot.NodeAggWalksChild
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the children's loop, 595 to 691

`wC595`: room for the statement (else `grow_one`, back at 600). `wC600`: the statement (928's 32 bytes) pushed at
`ptr + 32 len` (region 1), the length to 208; room for a claim (else `grow_one`, back at 615). `wC616`: the empty
claim `{0, 8, 0, 0, 0}` at `ptr + 80 i` (region 1), `2 i + 1` to 272; room for another (else `grow_one`, back at
631). `wC631`: the carried claim (384's 40 bytes) at `ptr + 80 i + 40` (region 1 of 80 at `ptr + 80 i`), `2 i + 2`
to 272, the block to 72; with sums, `spec_extend_with(280, len, 0)` (back at 647). `wC647`: `reserve(280, len)`
(back at 653). `wC653`: with sums, `memcpy` of them past the length (back at 663). `wC663`: the length to 296 and
168; with a block, `free` (back at 671). `wC671`: the cursors; the next child (564) or past the last (691).
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- `cutsC` again (a walk's cuts must be defined in its module). -/
def cutsD : List Nat := [28, 564, 574, 579, 587, 595, 600, 616, 631, 647, 653, 663, 671, 691]

/-- The frame alone. -/
def D0 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

/-- The statements' slot `len` (32 bytes at `ptr + 32 len`, RBX being `len`). -/
def C600 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 232 8) (.bin .shl .W64 (.reg .rbx) (.lit 5))) 1 0

/-- The deferred claims' slot `2 i` (40 bytes at `ptr + 80 i`, RAX the block, RBP `80 i`). -/
def C616 : SState := ((init [1424, 40] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .rbp)) 1 0

/-- The deferred claims' slots `2 i` and `2 i + 1` (80 bytes at `ptr + 80 i`). -/
def C631 : SState := ((init [1424, 80] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 296 8) (.reg .rbp)) 1 0

sym_walk wC595 := run code jumps cutsD 595 D0
sym_walk wC600 := run code jumps cutsD 600 C600
sym_walk wC616 := run code jumps cutsD 616 C616
sym_walk wC631 := run code jumps cutsD 631 C631
sym_walk wC647 := run code jumps cutsD 647 D0
sym_walk wC653 := run code jumps cutsD 653 D0
sym_walk wC663 := run code jumps cutsD 663 D0
sym_walk wC671 := run code jumps cutsD 671 D0

theorem wC595_ok : (keeps wC595.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] &&
    wC595.S0.reg .rbx == some (.load 0 240 8) && wC595.S0.reg .rsp == some (.ptr 0 32) &&
    writesWithin wC595.S0 [] && wC595.S0.regions == [1424]) = true := by
  decide +kernel

theorem wC600_ok : (keeps wC600.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wC600.S0.reg .rax == some (.load 0 104 8) && wC600.S0.reg .rbx == some (.load 0 96 8) &&
    wC600.S0.reg .rcx == some (.bin .shl .W64 (.reg .rbx) (.lit 5)) && wC600.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym wC600.S0.mem 0 240 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym wC600.S0.mem 1 0 8 == .load 0 960 8 && loadSym wC600.S0.mem 1 8 8 == .load 0 968 8 &&
    loadSym wC600.S0.mem 1 16 8 == .load 0 976 8 && loadSym wC600.S0.mem 1 24 8 == .load 0 984 8 &&
    writesWithin wC600.S0 [(0, 240, 248), (1, 0, 32)] && wC600.S0.regions == [1424, 32]) = true := by
  decide +kernel

theorem wC616_ok : (keeps wC616.S0 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wC616.S0.reg .rbx == some (.ptr 0 312) && wC616.S0.reg .rcx == some (.lit 0) &&
    wC616.S0.reg .rsp == some (.ptr 0 32) && wC616.S0.reg .r14 == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    loadSym wC616.S0.mem 0 304 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym wC616.S0.mem 1 0 8 == .lit 0 && loadSym wC616.S0.mem 1 8 8 == .lit 8 &&
    loadSym wC616.S0.mem 1 16 8 == .lit 0 && loadSym wC616.S0.mem 1 24 8 == .lit 0 &&
    loadSym wC616.S0.mem 1 32 8 == .lit 0 &&
    writesWithin wC616.S0 [(0, 304, 312), (1, 0, 40)] && wC616.S0.regions == [1424, 40]) = true := by
  decide +kernel

/-- The carried claim's words in region 1 and the frame (both of 631's leaves). -/
def w631W (S : SState) : Bool :=
  loadSym S.mem 0 304 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym S.mem 0 104 8 == .load 0 296 8 &&
    loadSym S.mem 1 40 8 == .load 0 416 8 && loadSym S.mem 1 48 8 == .load 0 424 8 &&
    loadSym S.mem 1 56 8 == .load 0 432 8 && loadSym S.mem 1 64 8 == .load 0 440 8 &&
    loadSym S.mem 1 72 8 == .load 0 448 8 && S.reg .rax == some (.load 0 448 8) &&
    S.reg .rcx == some (.load 0 296 8) && S.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    S.regions == [1424, 80]

theorem wC631_ok : (keeps wC631.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wC631.S0.reg .rsp == some (.ptr 0 32) && w631W wC631.S0 &&
    writesWithin wC631.S0 [(0, 104, 112), (0, 304, 312), (1, 40, 80)] &&
    keeps wC631.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wC631.S1.reg .rsp == some (.ptr 0 24) && wC631.S1.reg .rdx == some (.lit 0) &&
    wC631.S1.reg .rsi == some (.reg .r13) && wC631.S1.reg .rdi == some (.reg .rbx) &&
    loadSym wC631.S1.mem 0 24 8 == .retAddr && w631W wC631.S1 &&
    writesWithin wC631.S1 [(0, 24, 32), (0, 104, 112), (0, 304, 312), (1, 40, 80)]) = true := by
  decide +kernel

theorem wC647_ok : (keeps wC647.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wC647.S0.reg .rsi == some (.reg .r13) && wC647.S0.reg .rdi == some (.reg .rbx) &&
    wC647.S0.reg .rsp == some (.ptr 0 24) && wC647.S0.reg .r15 == some (.load 0 368 8) &&
    loadSym wC647.S0.mem 0 24 8 == .retAddr &&
    writesWithin wC647.S0 [(0, 24, 32)] && wC647.S0.regions == [1424]) = true := by
  decide +kernel

theorem wC653_ok : (keeps wC653.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] &&
    wC653.S0.reg .rbx == some (.load 0 328 8) && wC653.S0.reg .rsp == some (.ptr 0 32) &&
    writesWithin wC653.S0 [] && wC653.S0.regions == [1424] &&
    keeps wC653.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wC653.S1.reg .rbx == some (.load 0 328 8) && wC653.S1.reg .rdx == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    wC653.S1.reg .rsi == some (.load 0 56 8) &&
    wC653.S1.reg .rdi == some (.bin .add .W64 (.load 0 320 8) (.bin .shl .W64 (.load 0 328 8) (.lit 4))) &&
    wC653.S1.reg .rsp == some (.ptr 0 24) && loadSym wC653.S1.mem 0 24 8 == .retAddr &&
    writesWithin wC653.S1 [(0, 24, 32)] && wC653.S1.regions == [1424]) = true := by
  decide +kernel

theorem wC663_ok : (keeps wC663.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] &&
    wC663.S0.reg .rbx == some (.bin .add .W64 (.reg .r13) (.reg .rbx)) && wC663.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym wC663.S0.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) &&
    loadSym wC663.S0.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) &&
    writesWithin wC663.S0 [(0, 200, 208), (0, 328, 336)] && wC663.S0.regions == [1424] &&
    keeps wC663.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wC663.S1.reg .rbx == some (.bin .add .W64 (.reg .r13) (.reg .rbx)) &&
    wC663.S1.reg .rdi == some (.load 0 56 8) && wC663.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym wC663.S1.mem 0 24 8 == .retAddr &&
    loadSym wC663.S1.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) &&
    loadSym wC663.S1.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) &&
    writesWithin wC663.S1 [(0, 24, 32), (0, 200, 208), (0, 328, 336)] && wC663.S1.regions == [1424]) = true := by
  decide +kernel

theorem wC671_ok : (keeps wC671.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wC671.S0.reg .rsi == some (.load 0 128 8) &&
    wC671.S0.reg .rbp == some (.bin .add .W64 (.lit 80) (.reg .rbp)) && wC671.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym wC671.S0.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8) &&
    loadSym wC671.S0.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) &&
    loadSym wC671.S0.mem 0 40 8 == .bin .add .W64 (.lit 48) (.load 0 40 8) &&
    writesWithin wC671.S0 [(0, 40, 48), (0, 72, 80), (0, 88, 96)] && wC671.S0.regions == [1424] &&
    keeps wC671.S1 [.rax, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wC671.S1.reg .rbx == some (.load 0 64 8) && wC671.S1.reg .rcx == some (.load 0 120 8) &&
    wC671.S1.reg .rsi == some (.load 0 128 8) &&
    wC671.S1.reg .rbp == some (.bin .add .W64 (.lit 80) (.reg .rbp)) && wC671.S1.reg .rsp == some (.ptr 0 32) &&
    wC671.S1.reg .r14 == some (.load 0 80 8) &&
    loadSym wC671.S1.mem 0 96 8 == .bin .add .W64 (.lit 2) (.load 0 96 8) &&
    loadSym wC671.S1.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8) &&
    loadSym wC671.S1.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) &&
    loadSym wC671.S1.mem 0 40 8 == .bin .add .W64 (.lit 48) (.load 0 40 8) &&
    writesWithin wC671.S1 [(0, 40, 48), (0, 72, 80), (0, 88, 96), (0, 96, 104)] &&
    wC671.S1.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
