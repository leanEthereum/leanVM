module

public import X86.Pilot.NodeAggWalksPlan
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the second plan (398 to 474)

`wQ398` (R14 the slot at 384): the leanXMSS region's words to the frame, the second `Region::plan`'s call, or the
error at 492. `wQ432`: the error at 496, the cover array at 704 (both regions) and three leaves at 474, or the empty
coverage's error at 724. Their states at 474 are alike (`st474`; the 724 leaf shares `S2`).
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- The second plan's cuts: those of `cutsP` and the children's loop (564). -/
def cutsQ : List Nat := [28, 398, 432, 474, 492, 496, 564, 691, 724]

def Q398 : SState := (init [1424] [(.rsp, .ptr 0 32), (.r14, .ptr 0 416)]).withAlign 0 4

sym_walk wQ398 := run code jumps cutsQ 398 Q398
sym_walk wQ432 := run code jumps cutsQ 432 Q398

theorem wQ398_ok : (keeps wQ398.S1 [.rbx, .r10, .r11, .r12, .r15] &&
    wQ398.S1.reg .rax == some (.load 0 504 8) &&
    wQ398.S1.reg .rcx == some (.load 0 104 8) &&
    wQ398.S1.reg .rdx == some (.load 0 136 8) &&
    wQ398.S1.reg .rsi == some (.lit 1) &&
    wQ398.S1.reg .rdi == some (.ptr 0 416) &&
    wQ398.S1.reg .rbp == some (.load 0 416 8) &&
    wQ398.S1.reg .rsp == some (.ptr 0 24) &&
    wQ398.S1.reg .r8 == some (.reg .r15) &&
    wQ398.S1.reg .r9 == some (.reg .rbx) &&
    wQ398.S1.reg .r13 == some (.load 0 432 8) &&
    wQ398.S1.reg .r14 == some (.ptr 0 416) &&
    loadSym wQ398.S1.mem 0 24 8 == .retAddr &&
    loadSym wQ398.S1.mem 0 72 8 == .load 0 496 8 &&
    loadSym wQ398.S1.mem 0 96 8 == .load 0 440 8 &&
    loadSym wQ398.S1.mem 0 144 8 == .load 0 464 8 &&
    loadSym wQ398.S1.mem 0 200 8 == .load 0 472 8 &&
    loadSym wQ398.S1.mem 0 248 8 == .load 0 424 8 &&
    loadSym wQ398.S1.mem 0 256 8 == .load 0 448 8 &&
    loadSym wQ398.S1.mem 0 264 8 == .load 0 488 8 &&
    loadSym wQ398.S1.mem 0 592 8 == .reg .rbp &&
    loadSym wQ398.S1.mem 0 648 8 == .load 0 504 8 &&
    loadSym wQ398.S1.mem 0 656 8 == .load 0 480 8 &&
    loadSym wQ398.S1.mem 0 664 8 == .load 0 456 8 &&
    writesWithin wQ398.S1 [(0, 24, 32), (0, 72, 80), (0, 96, 104), (0, 144, 152), (0, 200, 208),
      (0, 248, 272), (0, 592, 600), (0, 648, 672)] &&
    wQ398.S1.regions == [1424]) = true := by
  decide +kernel

/-- A leaf of `wQ432` at 474 (or 724): both regions copied to 704 and 800, 648 and 656 set. -/
def st474 (S : SState) : Bool :=
  keeps S [.rbp, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
  S.reg .rax == some (.ptr 0 880) &&
  S.reg .rbx == some (.load 0 432 8) &&
  S.reg .rcx == some (.ptr 0 784) &&
  S.reg .rdx == some (.load 0 424 8) &&
  S.reg .rsi == some (.load 0 648 8) &&
  S.reg .rsp == some (.ptr 0 32) &&
  S.reg .r14 == some (.load 0 440 8) &&
  loadSym S.mem 0 680 8 == .ptr 0 784 &&
  loadSym S.mem 0 688 8 == .ptr 0 880 &&
  loadSym S.mem 0 736 8 == .reg .rbp &&
  loadSym S.mem 0 744 8 == .load 0 248 8 &&
  loadSym S.mem 0 752 8 == .reg .r13 &&
  loadSym S.mem 0 760 8 == .load 0 96 8 &&
  loadSym S.mem 0 768 8 == .load 0 256 8 &&
  loadSym S.mem 0 776 8 == .load 0 664 8 &&
  loadSym S.mem 0 784 8 == .load 0 144 8 &&
  loadSym S.mem 0 792 8 == .load 0 200 8 &&
  loadSym S.mem 0 800 8 == .load 0 656 8 &&
  loadSym S.mem 0 808 8 == .load 0 264 8 &&
  loadSym S.mem 0 816 8 == .load 0 72 8 &&
  loadSym S.mem 0 824 8 == .load 0 648 8 &&
  loadSym S.mem 0 832 8 == .load 0 416 8 &&
  loadSym S.mem 0 840 8 == .load 0 424 8 &&
  loadSym S.mem 0 848 8 == .load 0 432 8 &&
  loadSym S.mem 0 856 8 == .load 0 440 8 &&
  loadSym S.mem 0 864 8 == .load 0 448 8 &&
  loadSym S.mem 0 872 8 == .load 0 456 8 &&
  loadSym S.mem 0 880 8 == .load 0 464 8 &&
  loadSym S.mem 0 888 8 == .load 0 472 8 &&
  loadSym S.mem 0 896 8 == .load 0 480 8 &&
  loadSym S.mem 0 904 8 == .load 0 488 8 &&
  loadSym S.mem 0 912 8 == .load 0 496 8 &&
  loadSym S.mem 0 920 8 == .load 0 504 8 &&
  writesWithin S [(0, 680, 696), (0, 736, 928)] &&
  S.regions == [1424]

theorem wQ432_ok : (st474 wQ432.S1 && st474 wQ432.S2 && st474 wQ432.S3) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
